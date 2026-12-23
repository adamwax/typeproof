import Font.Gf
import Font.Load
import Pdf.Builder
import Pdf.Encoding
import Pdf.Geometry
import Pdf.TrueTypeNames
import Pdf.WriteTrueType

/-! Putting the fonts of a TeX document into a PDF. -/

open Font.PostScript

namespace Pdf

/-- A font that TeX has set text in. -/
inductive FontSource where
  | found (font : Font.Loaded)
  /-- There are no outlines, but pictures of its characters for the one size that it is used in. -/
  | bitmaps (font : Font.BitmapFont)
  /-- There is nothing to draw it with, for this reason, so viewers show its text in a font of theirs. -/
  | missing (metrics : Font.Metrics) (reason : String)

instance : Inhabited FontSource := ⟨.missing default ""⟩

def FontSource.metrics : FontSource → Font.Metrics
  | .found font => font.metrics
  | .bitmaps font => font.metrics
  | .missing metrics _ => metrics

namespace Write

/-- Turns a dimension from a TFM file into thousandths of the font's size. -/
def thousandths (value : Int) (places : Nat) : Decimal := .ofRatio (value * 1000) (2 ^ 20) places

/-- How far each code moves the pen, in thousandths of the font's size. The outlines have widths of their own, but
where the two differ, going by TeX's saves correcting the pen after every letter. -/
def widths (metrics : Font.Metrics) : Array Decimal :=
  metrics.characters.map fun character => character.elim 0 fun character => thousandths character.width 2

/-- The heights that a font descriptor has. As in pdfTeX, they are those of the letters that they are named after. A `y` that ends above
the baseline has no depth. -/
def heights (metrics : Font.Metrics) : Dict :=
  let letter (letter : Char) : Font.CharMetrics := (metrics.characters.getD letter.toNat none).getD default
  let height (value : Int) : Object := .real (thousandths value 0)
  ⟨#[("Ascent", height (letter 'h').height), ("CapHeight", height (letter 'H').height),
    ("Descent", height (-max 0 (letter 'y').depth)), ("XHeight", height (metrics.parameters.getD 4 0))]⟩

/-- What the font descriptor says of a font's look. Its stems have a usual width if the font does not say how wide they are. -/
def look (font : Font.Loaded) : Dict :=
  let { entry, program, metrics, .. } := font
  let describe (isFixedPitch : Bool) (angle stem : Decimal) (box : Array Int) (others : Array (String × Object)) : Dict :=
    let flags := (if isFixedPitch then 1 else 0) ||| 4 ||| (if angle.mantissa == 0 then 0 else 64)
    Dict.merge ⟨others ++ #[("Flags", Object.int (entry.flags.getD flags)), ("FontBBox", .array (box.map .int)), ("ItalicAngle", .real angle),
      ("StemV", .real stem)]⟩ (heights metrics)
  match program with
  | .type1 font =>
    let box := font.boundingBox.map (·.toFloat)
    let m := font.matrix.map (1000 * ·.toFloat)
    let box := ({ left := box[0], low := box[1], right := box[2], high := box[3] } : Rectangle).transform
      { a := m[0], b := m[1], c := m[2], d := m[3], e := m[4], f := m[5] }
    describe font.isFixedPitch font.italicAngle (font.stemWidth.elim 80 (· * font.matrix[0] * 1000))
      (#[box.left, box.low, box.right, box.high].map (·.round.toInt64.toInt)) #[]
  | .trueType font =>
    let { box, ascent, descent, italicAngle, isFixedPitch } := font.look
    describe isFixedPitch italicAngle 80 box.toArray #[("Ascent", ascent), ("Descent", descent)]

/-- Six letters that differ between subsets of one font. -/
def subsetTag (glyphs : Array String) : String :=
  let digest := (hash glyphs).toNat
  Nat.fold 6 (init := "") fun index _ tag => tag.push (.ofNat ('A'.toNat + digest / 26 ^ index % 26))

/-- The text that a glyph stands for, in hexadecimal. `explained` has what macros said of glyph names, which can be for a
single font. As in pdfTeX, nothing else tells but names that spell the text out, and what macros say of a ligature's whole
name does not count. -/
def textOf (explained : Std.HashMap String String) (font glyph : String) : String :=
  "".intercalate <| (GlyphNames.parts glyph).map fun part =>
    match explained[s!"tfm:{font}/{part}"]?.or explained[part]? with
    | some codes => match (codes.splitOn " ").filter (!·.isEmpty) with
      | [code] => (GlyphNames.hexadecimal? code).elim "" fun code =>
        if code < 0x10000 then Serialize.hexWord code else Serialize.utf16 (.singleton (.ofNat code))
      | codes => "".intercalate codes
    | none => ((GlyphNames.spelledText? part).map Serialize.utf16).getD ""

/-- A CMap that says which text each code of a font stands for. All of this is in hexadecimal: the highest code that there can be, and
the code and the text in each of the rows. -/
def textMap (font last : String) (rows : Array (String × String)) : ByteArray := Id.run do
  let first := "".pushn '0' last.length
  let mut out := s!"/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo << /Registry (TeX) /Ordering ({font}) /Supplement 0 >> def\n/CMapName /TeX-{font} def\n/CMapType 2 def\n1 begincodespacerange\n<{first}> <{last}>\nendcodespacerange\n"
  for group in [0:(rows.size + 99) / 100] do
    let rows := rows.extract (group * 100) ((group + 1) * 100)
    out := rows.foldl (fun out (code, text) => s!"{out}<{code}> <{text}>\n") s!"{out}{rows.size} beginbfchar\n" ++ "endbfchar\n"
  return (out ++ "endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n").toUTF8

/-- What the codes of a TeX font stand for. As in pdfTeX, a name with underscores that says nothing stands for no text, as for many
icons, and other such names are left to the program that reads the PDF. -/
def toUnicode (font : Font.Loaded) (codes : Array Nat) (explained : Std.HashMap String String) : ByteArray :=
  textMap font.entry.name "FF" <| codes.filterMap fun code =>
    let glyph := font.encoding.getD code ""
    let text := textOf explained font.entry.name glyph
    if text.isEmpty && (GlyphNames.parts glyph).length < 2 then none else some (((Serialize.hexWord code).drop 2).toString, text)

/-- The widths of the codes that are used, given those of all codes. -/
def widthEntries (codes : Array Nat) (widths : Array Decimal) : Array (String × Object) :=
  let first := codes[0]?.getD 0
  let last := codes.back?.getD 0
  let widths := (Array.range (last + 1 - first)).map fun offset =>
    if codes.contains (first + offset) then Object.real (widths.getD (first + offset) 0) else 0
  #[("FirstChar", first), ("LastChar", last), ("Widths", .array widths)]

/-- What a font with outlines has to say: its name, its look, and the widths of the codes that are used. -/
def fontEntries (kind name : String) (descriptor : Nat) (metrics : Font.Metrics) (codes : Array Nat) : Dict :=
  ⟨#[("Type", .name "Font"), ("Subtype", .name kind), ("BaseFont", .name name), ("FontDescriptor", .ref descriptor 0)] ++
    widthEntries codes (widths metrics)⟩

/-- The glyph that a code of a font selects. -/
def glyphOf (font : Font.Loaded) (code : Nat) : String :=
  let name := font.encoding.getD code ""
  if name.isEmpty then ".notdef" else name

/-- What tells outlines apart. Fonts that differ only in what their codes stand for share theirs, except that TrueType fonts
have a character map for a single encoding. -/
def outlinesKey (font : Font.Loaded) : String :=
  let file := font.entry.fontFile.getD ""
  match font.program with
  | .type1 program => s!"{file} {program.name}"
  | .trueType program => if program.compact.isSome then file else s!"{file} {font.entry.name}"

/-- Puts the outlines of a Type 1 font into the PDF. If `glyphs?` has the names of its glyphs, it is a subset, and gets a tag before
its name. Returns the name, and what the font descriptor says of the outlines. -/
def addType1 (font : Font.Type1) (glyphs? : Option (Array String)) : BuildM (String × Dict) := do
  let name := glyphs?.elim font.name fun glyphs => s!"{subsetTag glyphs}+{font.name}"
  let { data, clearLength } := { font with name }.write
  let lengths : Dict := ⟨#[("Length1", clearLength), ("Length2", (data.size - clearLength : Nat)), ("Length3", 0)]⟩
  let file ← add (Builder.deflated (Serialize.items lengths .empty) data)
  let names := glyphs?.elim #[] fun glyphs =>
    #[("CharSet", Object.string (glyphs.foldl (init := .empty) fun out glyph => Serialize.name glyph out))]
  return (name, ⟨#[("Type", .name "FontDescriptor"), ("FontName", .name name), ("FontFile", .ref file 0)] ++ names⟩)

/-- Outlines that are in the PDF. -/
structure Outlines where
  /-- `TrueType` if codes find their glyphs by a character map in the font, and `Type1` if they do by name. -/
  kind : String := "Type1"
  /-- What the outlines go by, with a tag if they are not all of the font's. -/
  name : String
  /-- The object that describes them. -/
  descriptor : Nat
deriving Inhabited

/-- Puts the outlines of a font into the PDF, and those of `others` that share them. There are only the glyphs that the codes
stand for and `more` of a Type 1 font, unless the font map asks for all, or the font is one that cannot do without the others. As in
pdfTeX, the first font describes them. -/
def addOutlines (first : Font.Loaded × Array Nat) (others : Array (Font.Loaded × Array Nat)) (more : Array String) : BuildM Outlines := do
  let (font, codes) := first
  let { entry, program, .. } := font
  let describe (kind name : String) (known : Dict) : BuildM Outlines :=
    return { kind, name, descriptor := ← addObject (.dict (known.merge (look font))) }
  let addFile (kind name key : String) (entries : Array (String × Object)) (data : ByteArray) : BuildM Outlines := do
    let file ← add (Builder.deflated (Serialize.items ⟨entries⟩ .empty) data)
    describe kind name ⟨#[("Type", .name "FontDescriptor"), ("FontName", .name name), (key, .ref file 0)]⟩
  match program with
  | .type1 program =>
    let fonts := #[first] ++ others
    let glyphs := fonts.flatMap (fun (font, codes) => codes.map (glyphOf font)) ++ more
    let glyphs := (glyphs.foldl (init := (#[], ({} : Std.HashSet String))) fun (glyphs, seen) glyph =>
      if seen.contains glyph then (glyphs, seen) else (glyphs.push glyph, seen.insert glyph)).1
    let subset := if fonts.any (·.1.entry.isComplete) then none else (program.subset glyphs).toOption
    let (name, known) ← addType1 (subset.getD program) (subset.map fun _ => glyphs)
    describe "Type1" name known
  | .trueType program =>
    let name := entry.postScriptName.getD entry.name
    if let some compact := program.compact then
      return ← addFile "Type1" name "FontFile3" #[("Subtype", .name "Type1C")] compact.data
    let name := program.postScriptName?.getD name
    let chosen := codes.zip (program.glyphsNamed (codes.map (glyphOf font)))
    let subset := if entry.encodingFile.isNone && entry.characters.isNone then none else (program.subset chosen).toOption
    let data := subset.getD program.complete
    let name := if subset.isNone then name else s!"{subsetTag (chosen.map toString)}+{name}"
    addFile "TrueType" name "FontFile2" #[("Length1", (data.size : Nat))] data

/-- Puts the outlines of all fonts into the PDF, and returns them by their keys. For some of the keys there are names of `more` glyphs. -/
def addAllOutlines (fonts : Array (Font.Loaded × Array Nat)) (more : Std.HashMap String (Array String)) :
    BuildM (Std.HashMap String Outlines) := do
  let fonts := fonts.map fun font => (outlinesKey font.1, font)
  let mut found := {}
  for (key, font) in fonts, index in [0:fonts.size] do
    if !found.contains key then
      let others := (fonts.extract (index + 1)).filterMap fun (other, font) => if other == key then some font else none
      found := found.insert key (← addOutlines font others (more.getD key #[]))
  return found

/-- The names of glyphs for a font's codes, as PDF lists them. -/
def differences (named : Array (Nat × String)) : Object := Id.run do
  let mut items : Array Object := #[]
  let mut next := 256
  for (code, name) in named do
    if code != next then items := items.push code
    items := items.push (.name name)
    next := code + 1
  return .dict ⟨#[("Type", .name "Encoding"), ("Differences", .array items)]⟩

/-- What the dictionary of a font has whose `outlines` are in the PDF, for the text that `codes` stand for. There is a `ToUnicode`
map in it if there is something in `explained?` to make it from. -/
def embedFont (font : Font.Loaded) (outlines : Outlines) (codes : Array Nat) (explained? : Option (Std.HashMap String String)) :
    BuildM Dict := do
  let { kind, name, descriptor } := outlines
  let mut entries := fontEntries kind name descriptor font.metrics codes
  if font.entry.encodingFile.isSome && kind == "Type1" then
    entries := entries.insert "Encoding" (differences (codes.map fun code => (code, glyphOf font code)))
  if let some explained := explained? then
    let map ← add (Builder.deflated .empty (toUnicode font codes explained))
    entries := entries.insert "ToUnicode" (.ref map 0)
  return entries

/-- Describes a font whose outlines are missing, and returns what its dictionary has. -/
def describeFont (name : String) (metrics : Font.Metrics) (codes : Array Nat) : BuildM Dict := do
  let angle := Float.atan ((metrics.parameters.getD 0 0).toFloat / 2 ^ 20) * 180 / 3.141592653589793
  let known : Dict := ⟨#[("Type", .name "FontDescriptor"), ("FontName", .name name), ("Flags", 4),
    ("FontBBox", .array #[0, .int (-250), 1000, 750]), ("ItalicAngle", .int (-angle.round.toInt64.toInt)), ("StemV", 80)]⟩
  let descriptor ← addObject (.dict (known.merge (heights metrics)))
  return fontEntries "Type1" name descriptor metrics codes

end Write

end Pdf
