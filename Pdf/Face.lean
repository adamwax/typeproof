import Pdf.CMap
import Pdf.Spelling
import Pdf.StandardFonts
import Pdf.TrueType

/-! Fonts as the reader uses them: from character codes to widths, text, and outlines. -/

namespace Pdf

/-- How a font draws one character. -/
inductive Shape where
  /-- An outline in a space where the font size is 1. -/
  | outline (path : Path)
  /-- Drawing operators, as Type 3 fonts have. -/
  | program (content : ByteArray)
  /-- The file has the font's name but not its outlines. -/
  | missing
deriving Inhabited

/-- Where a character is in text that runs down, in fractions of the font size. -/
structure Drop where
  /-- How far down it moves the pen. -/
  height : Float
  /-- How far to the right of the character's own origin the pen is when it starts, and how far above. -/
  left : Float
  top : Float

/-- What a font says of one character code. -/
structure Character where
  /-- How wide it is, as a fraction of the font size. That is how far it moves the pen, unless the text runs down. -/
  width : Float := 0
  text : String := ""
  shape : Shape := .missing
  drop? : Option Drop := none
deriving Inhabited

/-- What a font says of every character code, each answer being worked out when first asked for and then kept. They
are held in blocks of 256, so that a font with codes of two bytes only makes room for those near ones in use. -/
structure Characters where
  read : Nat → Character
  known : Array (Thunk (Array (Thunk Character)))
deriving Inhabited

namespace Characters

/-- Answers by `read`, and keeps what it says of codes below `count`. -/
def ofFn (count : Nat) (read : Nat → Character) : Characters where
  read
  known := .ofFn (n := (count + 255) / 256) fun block =>
    .mk fun _ => .ofFn (n := 256) fun code => .mk fun _ => read (256 * block + code)

def get (characters : Characters) (code : Nat) : Character :=
  match characters.known[code / 256]? with
  | some block => (block.get[code % 256]?.map Thunk.get).getD default
  | none => characters.read code

end Characters

structure Face where
  /-- Names the font on every page of the file. -/
  id : Nat
  /-- Splits a string into character codes, each with its length in bytes. -/
  split : ByteArray → Array (Nat × Nat)
  characters : Characters
  /-- Whether text runs down. Every character has a `drop?` then. -/
  isVertical : Bool := false
  /-- Maps the space that Type 3 programs draw in to one where the font size is 1. -/
  matrix : Matrix := {}
  /-- What the programs of a Type 3 font refer to. -/
  resources : Dict := {}
  system : SystemFont := { name := "" }

instance : Inhabited Face where
  default := { id := 0, split := fun _ => #[], characters := default }

/-- An embedded font program: its glyphs by name, and the names of its own encoding. -/
structure NamedOutlines where
  encoding : Encoding
  outline : String → Option Path

namespace Face

def ofCompact (font : Cff) : NamedOutlines :=
  let glyphs : Std.HashMap String Nat :=
    font.names.size.fold (init := {}) fun glyph _ glyphs => glyphs.insertIfNew font.names[glyph] glyph
  { encoding := font.encoding.map fun glyph => font.names.getD glyph ""
    outline := fun name => glyphs[name]?.map fun glyph => (font.outline glyph).transform (font.matrix glyph) }

/-- The names a font dictionary gives codes, starting from those of the font program. -/
def readEncoding (file : File) (font : Dict) (own : Option Encoding) (isSymbolic : Bool) : Encoding :=
  match file.get font "Encoding" with
  | .name name => (Encoding.named? name).getD (own.getD .standard)
  | .dict dict =>
    let base := match (file.get dict "BaseEncoding").toName?.bind Encoding.named? with
      | some base => base
      | none => own.getD (if isSymbolic then .replicate 256 "" else .standard)
    let (encoding, _) := (file.getItems dict "Differences").foldl (init := (base, 0))
      fun (encoding, code) item =>
        match item with
        | .name name => (encoding.setIfInBounds code name, code + 1)
        | item => (encoding, (item.toNat?).getD code)
    encoding
  | _ => own.getD .standard

def singleBytes (text : ByteArray) : Array (Nat × Nat) :=
  text.data.map fun byte => (byte.toNat, 1)

/-- The name of a font without the six letters and the plus sign that say that it is a subset. -/
def untagged (name : String) : String :=
  if name.length > 7 && (name.toList.getD 6 ' ') == '+' then (name.drop 7).toString else name

def systemFont (file : File) (font descriptor : Dict) : SystemFont :=
  let name := untagged ((file.get font "BaseFont").toName?.getD "")
  let flags := (file.get descriptor "Flags").toNat?.getD 0
  let lower := name.toLower
  let mentions (words : List String) : Bool := words.any fun word => (lower.splitOn word).length > 1
  { name
    isMonospaced := flags &&& 1 != 0 || mentions ["courier", "mono", "typewriter"]
    isSerif := flags &&& 2 != 0 || mentions ["times", "serif", "roman", "garamond", "georgia", "palatino"]
    isItalic := flags &&& 64 != 0 || mentions ["italic", "oblique"]
    isBold := flags &&& 0x40000 != 0 || mentions ["bold", "black", "heavy"] }

/-- The glyph of a TrueType font for a code. Fonts with an encoding are searched by character, and those
without by the code itself. -/
def trueTypeGlyph (font : TrueType) (names : Array String) (encoding : Option Encoding) (code : Nat) : Nat :=
  let unicode := font.characterMap? 3 1
  let symbol := font.characterMap? 3 0
  let roman := font.characterMap? 1 0
  let firstFound (tries : List (Option Nat)) : Nat := (tries.findSome? (·.filter (· != 0))).getD 0
  let byCode := [
    symbol.map (font.lookup · code), symbol.map (font.lookup · (0xf000 + code)),
    roman.map (font.lookup · code), unicode.map (font.lookup · code)]
  match encoding with
  | none => firstFound byCode
  | some encoding =>
    let name := encoding.getD code ""
    let character := (GlyphNames.toText? name).bind fun text =>
      match text.toList with
      | [character] => some character.toNat
      | _ => none
    let macCode := Encoding.macRoman.findIdx? (· == name)
    firstFound ([
      character.bind fun character => unicode.map (font.lookup · character),
      macCode.bind fun code => roman.map (font.lookup · code),
      names.findIdx? (· == name)] ++ byCode)

/-- Reads a font whose codes are single bytes. `type1` reads the outlines of a Type 1 program. -/
def simple (type1 : ByteArray → Option NamedOutlines) (file : File) (id : Nat) (font : Dict) : Face :=
  let descriptor := file.getDict font "FontDescriptor"
  let isSymbolic := (file.get descriptor "Flags").toNat?.getD 0 &&& 4 != 0
  let program (key : String) : Option ByteArray :=
    match file.get descriptor key with
    | .stream dict raw => some (file.decode dict raw).data
    | _ => none
  let trueType := (program "FontFile2").bind fun data => (TrueType.ofBytes data).toOption
  let compact := (program "FontFile3").bind fun data =>
    (Cff.ofBytes data).toOption.or ((TrueType.ofBytes data).toOption.bind (·.compact))
  let outlines := (compact.map ofCompact).or ((program "FontFile").bind type1)
  let system := systemFont file font descriptor
  let own := match outlines, trueType with
    | some outlines, _ => some outlines.encoding
    | none, some _ => none
    | none, none => StandardFonts.ownEncoding? system
  let encoding := readEncoding file font own isSymbolic
  let names := trueType.elim #[] (·.names)
  let explicit := if isSymbolic && !font.contains "Encoding" then none else some encoding
  let shape (code : Nat) : Shape :=
    match outlines, trueType with
    | some outlines, _ => .outline ((outlines.outline (encoding.getD code "")).getD #[])
    | none, some trueType => .outline (trueType.outline (trueTypeGlyph trueType names explicit code))
    | none, none => ((StandardFonts.shape? system (encoding.getD code "")).map .outline).getD .missing
  let first := (file.get font "FirstChar").toNat?.getD 0
  let widths := file.getFloats font "Widths"
  let missingWidth := (file.get descriptor "MissingWidth").toFloat?.getD 0
  let width (code : Nat) : Float :=
    if widths.isEmpty then (StandardFonts.width system (encoding.getD code "")).toFloat
    else if first ≤ code then widths.getD (code - first) missingWidth
    else missingWidth
  let toUnicode := match file.get font "ToUnicode" with
    | .stream dict raw => CMap.parse (file.decode dict raw).data
    | _ => {}
  { id
    split := singleBytes
    characters := .ofFn 256 fun code => {
      width := width code / 1000
      text :=
        let name := encoding.getD code ""
        Spelling.ofGlyph ((toUnicode.texts[code]?).getD (((GlyphNames.toText? name system.name).or (Spelling.named? name)).getD ""))
      shape := shape code }
    system }

/-- Reads what a font has to say of its CIDs: `count` numbers for each, of which this returns those at `place`. There is a first CID and
a list for all from there on, or a range that has the same numbers. -/
def readNumbers (items : Array Object) (file : File) (count : Nat := 1) (place : Nat := 0) : Std.HashMap Nat Float :=
  go 0 {} items.size
where
  go (index : Nat) (widths : Std.HashMap Nat Float) : (budget : Nat) → Std.HashMap Nat Float
    | 0 => widths
    | budget + 1 =>
      match (items.getD index .null).toNat?, items.getD (index + 1) .null with
      | some first, .array list =>
        go (index + 2) ((list.size / count).fold (init := widths) fun offset _ widths =>
          widths.insert (first + offset) ((file.resolve (list.getD (offset * count + place) .null)).toFloat?.getD 0)) budget
      | some first, last =>
        match last.toNat?, (items.getD (index + 2 + place) .null).toFloat? with
        | some last, some width =>
          go (index + 2 + count) ((min 65536 (last + 1 - first)).fold (init := widths) fun offset _ widths =>
            widths.insert (first + offset) width) budget
        | _, _ => widths
      | none, _ => widths

/-- Reads a font whose codes stand for CIDs. -/
def composite (file : File) (id : Nat) (font : Dict) : Face :=
  let descendant := ((file.getItems font "DescendantFonts").getD 0 .null).toDict
  let descriptor := file.getDict descendant "FontDescriptor"
  let map := match file.get font "Encoding" with
    | .stream dict raw => CMap.parse (file.decode dict raw).data
    | _ => {}
  let program (key : String) : Option ByteArray :=
    match file.get descriptor key with
    | .stream dict raw => some (file.decode dict raw).data
    | _ => none
  let trueType := ((program "FontFile2").or (program "FontFile3")).bind fun data =>
    (TrueType.ofBytes data).toOption
  let compact := ((program "FontFile3").bind fun data => (Cff.ofBytes data).toOption).or
    (trueType.bind (·.compact))
  let glyphs := match file.get descendant "CIDToGIDMap" with
    | .stream dict raw => some (file.decode dict raw).data
    | _ => none
  let cids := compact.elim #[] (·.cids)
  let glyphOfCid : Std.HashMap Nat Nat :=
    cids.size.fold (init := {}) fun glyph _ glyphs => glyphs.insertIfNew cids[glyph] glyph
  let shape (cid : Nat) : Shape :=
    let glyph := if cids.isEmpty then glyphs.elim cid (word16 · (2 * cid)) else glyphOfCid.getD cid 0
    match compact, trueType with
    | some compact, _ => .outline ((compact.outline glyph).transform (compact.matrix glyph))
    | none, some trueType => .outline (trueType.outline glyph)
    | none, none => .missing
  let widths := readNumbers (file.getItems descendant "W") file
  let defaultWidth := (file.get descendant "DW").toFloat?.getD 1000
  let isVertical := match file.get font "Encoding" with
    | .stream dict _ => (file.get dict "WMode").toNat? == some 1
    | .name name => name == "V" || name.endsWith "-V"
    | _ => false
  let drop? : Nat → Option Drop :=
    if !isVertical then fun _ => none
    else
      let numbers := file.getItems descendant "W2"
      let (heights, lefts, tops) := (readNumbers numbers file 3 0, readNumbers numbers file 3 1, readNumbers numbers file 3 2)
      let usual := file.getFloats descendant "DW2"
      fun cid => some {
        height := -heights.getD cid (usual.getD 1 (-1000)) / 1000, top := tops.getD cid (usual.getD 0 880) / 1000
        left := lefts.getD cid (widths.getD cid defaultWidth / 2) / 1000 }
  let toUnicode := match file.get font "ToUnicode" with
    | .stream dict raw => CMap.parse (file.decode dict raw).data
    | _ => {}
  { id
    split := map.split
    isVertical
    characters := .ofFn 65536 fun code =>
      let cid := map.cid code
      { width := widths.getD cid defaultWidth / 1000, text := Spelling.ofGlyph (toUnicode.texts.getD code ""), shape := shape cid
        drop? := drop? cid }
    system := systemFont file font descriptor }

/-- Reads a font whose glyphs are drawn by content streams. -/
def procedural (file : File) (id : Nat) (font : Dict) : Face :=
  let encoding := readEncoding file font none true
  let programs := file.getDict font "CharProcs"
  let matrix := (Matrix.ofFloats? (file.getFloats font "FontMatrix")).getD (.scale 0.001 0.001)
  let first := (file.get font "FirstChar").toNat?.getD 0
  let widths := file.getFloats font "Widths"
  let toUnicode := match file.get font "ToUnicode" with
    | .stream dict raw => CMap.parse (file.decode dict raw).data
    | _ => {}
  -- TeX's fonts that are made of pixels call the glyph for the code 49 `/a49`. Most have letters and digits where ASCII does.
  let textOf (code : Nat) : String :=
    let name := encoding.getD code ""
    let ascii := if name == s!"a{code}" && 32 < code && code < 127 then String.singleton (.ofNat code) else ""
    (GlyphNames.toText? name).getD ascii
  { id, matrix
    split := singleBytes
    characters := .ofFn 256 fun code => {
      width := if first ≤ code then widths.getD (code - first) 0 * matrix.a else 0
      text := Spelling.ofGlyph ((toUnicode.texts[code]?).getD (textOf code))
      shape := .program (file.streamData (programs.get (encoding.getD code ""))) }
    resources := file.getDict font "Resources" }

def read (type1 : ByteArray → Option NamedOutlines) (file : File) (id : Nat) (font : Dict) : Face :=
  match file.get font "Subtype" with
  | .name "Type0" => composite file id font
  | .name "Type3" => procedural file id font
  | _ => simple type1 file id font

end Face

end Pdf
