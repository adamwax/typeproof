import Ps.Operators.Paint

/-! Font dictionaries: those that a program defines, and those of the fonts that it may take for granted. -/

namespace Ps

open Pdf (Matrix)

/-! ## The printer's fonts -/

def addProgram (key : ProgramKey) (outlines : Outlines) : M Nat := modifyGet fun s =>
  let number := s.page.resources.programs.size
  (number, s.withPage fun page => { page with resources := { page.resources with
    programs := page.resources.programs.push { outlines }, programOf := page.resources.programOf.insert key number } })

def newNames (names : Array String) : M (Array Value) :=
  names.mapM fun name => return .name (← intern (if name.isEmpty then ".notdef" else name)) false

/-- Makes the dictionary of a font that belongs to the document. -/
def documentFont (name : String) (program : Font.Type1) : M Nat := do
  let outlines ← newDict program.glyphs.size
  for (glyph, _) in program.glyphs do storeEntry outlines glyph (.string {} false)
  storeEntry outlines ".notdef" (.string {} false)
  /- Text is shown with the matrix that the dictionary has. -/
  discard <| addProgram (.outlines outlines) (.type1 { program with matrix := ({} : Font.Type1).matrix })
  let numbers (values : Array Pdf.Decimal) : M Value := newArray (values.map fun value => .ofFloat value.toFloat)
  let font ← newDict 20
  for (key, value) in [("FontType", Value.int 1), ("PaintType", .int 0), ("FontName", .name (← intern name) false),
      ("FontInfo", .dict (← newDict)), ("Encoding", ← newArray (← newNames program.encoding)), ("CharStrings", .dict outlines),
      ("Private", .dict (← newDict)), ("FontMatrix", ← numbers program.matrix.toArray), ("FontBBox", ← numbers program.boundingBox.toArray)] do
    storeEntry font key value
  return font

/-- Makes the dictionary of a font that a program expects to be there. -/
def standardFont (name : String) : M Nat := do
  let { outlines, fonts, .. } := (← get).around.supplies
  if let some program := fonts[name]? then return ← documentFont name program
  let font := PrinterFont.nearest name
  let some program := outlines[font.name]? | throw (.wants (.outlines font))
  let system := Machine.systemDict
  let { standard, .. } := font
  let encoding ← match standard with
    | "Symbol" | "ZapfDingbats" =>
      let key := s!"{standard}Encoding"
      match ← entry? system key with
      | some encoding => pure encoding
      | none =>
        let encoding ← newArray (← newNames (if standard == "Symbol" then Pdf.Encoding.symbol else Pdf.Encoding.zapfDingbats))
        storeEntry system key encoding
        pure encoding
    | _ => pure ((← entry? system "StandardEncoding").getD .null)
  let glyphs : Array String := match program with
    | some { glyphs, .. } => glyphs.map fun (name, _) => name
    | none => (PrinterFont.standardGlyphs standard).toArray.map fun (name, _) => name
  let outlines ← newDict glyphs.size
  for glyph in glyphs.push ".notdef" do storeEntry outlines glyph (.string {} false)
  discard <| addProgram (.outlines outlines) (program.elim (.standard standard) .type1)
  let box := match program with
    | some { boundingBox, .. } => boundingBox.toArray.map fun edge => Value.ofFloat edge.toFloat
    | none => (PrinterFont.standardBox standard).map .int
  let details ← newDict
  for key in ["FullName", "FamilyName", "Weight"] do storeEntry details key (← newString name.toUTF8)
  storeEntry details "ItalicAngle" (.int 0)
  storeEntry details "isFixedPitch" (.bool (standard.startsWith "Courier"))
  storeEntry details "UnderlinePosition" (.int (-100))
  storeEntry details "UnderlineThickness" (.int 50)
  let stretch := if program.isSome then 1 else font.stretch
  let font ← newDict 20
  for (key, value) in [("FontType", Value.int 1), ("PaintType", .int 0), ("FontName", .name (← intern name) false),
      ("FontInfo", .dict details), ("Encoding", encoding), ("CharStrings", .dict outlines), ("Private", .dict (← newDict)),
      ("FontMatrix", ← newArray (matrixValues { a := 0.001 * stretch, d := 0.001 })), ("FontBBox", ← newArray box true)] do
    storeEntry font key value
  return font
/-! ## Resources -/

/-- The dictionary that has one with the instances for each category of resources, in global memory or in the other. -/
def categories (isGlobal : Bool) : M Nat := do
  let some (.dict block) ← entry? Machine.systemDict (if isGlobal then " global" else " local") | fail "undefined"
  return block

def instances? (category : Nat) (isGlobal : Bool) : M (Option Nat) := do
  match ← find? (← categories isGlobal) category with
  | some (.dict block) => return some block
  | _ => return none

/-- Finds what a category has under a key. What is in global memory comes last. -/
def instance? (category key : Nat) : M (Option Value) := do
  for isGlobal in [false, true] do
    if let some block ← instances? category isGlobal then
      if let some value ← find? block key then return some value
  return none

/-- The dictionary where new instances of a category go, which is made if there is none. -/
def newInstances (category : Nat) : M Nat := do
  let isGlobal := (← get).memory.isGlobal
  match ← instances? category isGlobal with
  | some block => return block
  | none =>
    let block ← newDict
    store (← categories isGlobal) category (.dict block)
    return block

def undefineInstance (category key : Nat) : M Unit := do
  for isGlobal in [false, true] do
    if let some block ← instances? category isGlobal then
      updateDict block fun dict => { dict with entries := dict.entries.erase key }

def categoryKey (name : String) : M Nat := return (← intern name) * 8

/-! ## Defining and finding fonts -/

/-- Gives a font its number and files it under a key. -/
def defineFont (key font : Nat) : M Unit := do
  storeEntry font "FID" (.fontId (← newSerial))
  store (← newInstances (← categoryKey "Font")) key (.dict font)

/-- The same for a CIDFont, whose glyphs have numbers in the place of names. The type that it has as a font follows from its
own. -/
def defineCidFont (key font : Nat) : M Unit := do
  let some (.int type) ← entry? font "CIDFontType" | fail "invalidfont"
  storeEntry font "FontType" (.int (9 + type))
  storeEntry font "FID" (.fontId (← newSerial))
  store (← newInstances (← categoryKey "CIDFont")) key (.dict font)

/-- Makes a font of several others, among which a character map finds the glyphs for its text. -/
def composeFont (key : Nat) (map : Nat) (parts : Array Value) : M Nat := do
  let font ← newDict 10
  for (name, value) in [("FontType", Value.int 0), ("FMapType", .int 9), ("FontName", .ofKey key), ("FontMatrix", ← newArray (matrixValues {})),
      ("WMode", (← entry? map "WMode").getD (.int 0)), ("CMap", .dict map), ("FDepVector", ← newArray parts),
      ("Encoding", ← newArray ((Array.range parts.size).map fun index => .int (index : Nat)))] do
    storeEntry font name value
  defineFont key font
  return font

/-- Finds what a font's name asks for that consists of those of a CIDFont and a character map, with one or two hyphens
between them. -/
def composedFont? (key : Nat) (name : String) : M (Option Nat) := do
  let words := name.splitOn "-"
  for count in [1:words.length] do
    let last := words.drop count
    let last := if last.head? == some "" then last.drop 1 else last
    let find? (category : String) (words : List String) : M (Option Value) := do
      instance? (← categoryKey category) (← categoryKey ("-".intercalate words))
    if let (some font, some (.dict map)) := (← find? "CIDFont" (words.take count), ← find? "CMap" last) then
      return some (← composeFont key map #[font])
  return none

def findFont (key : Nat) : M Nat := do
  if let some (.dict font) ← instance? (← categoryKey "Font") key then return font
  let name ← match Value.ofKey key with
    | .name name _ => textOf name
    | _ => pure ""
  if let some font ← composedFont? key name then return font
  let font ← standardFont name
  defineFont key font
  return font

/-- A copy of a font with another matrix. Composite fonts within one change along with it, because the size of a glyph follows
from the matrix of its own font and that of the font right above. -/
partial def makeFont (font : Nat) (change : Matrix) (depth : Nat := 0) : M Nat := do
  if depth > 5 then fail "invalidfont"
  let some (.array span _) ← entry? font "FontMatrix" | fail "invalidfont"
  let matrix ← matrixOf span
  let { entries, capacity } := (← get).dict font
  let copy ← newDict capacity entries
  storeEntry copy "FontMatrix" (← newArray (matrixValues (matrix * change)))
  if let some (.array parts _) ← entry? font "FDepVector" then
    let parts ← (← items parts).mapM fun part => do
      let .dict block := part | return part
      let some (.int 0) ← entry? block "FontType" | return part
      return .dict (← makeFont block change (depth + 1))
    storeEntry copy "FDepVector" (← newArray parts)
  return copy

/-- The change that a number or a matrix stands for. -/
def scaleOf (value : Value) : M Matrix := do
  match value with
  | .array span _ => matrixOf span
  | value =>
    let some size := value.toFloat? | fail "typecheck"
    return .scale size size

def setFont (font : Nat) : M Unit := updateGraphics fun g => { g with font := some font }

def findResource (category key : Nat) : M Unit := do
  if category == (← categoryKey "Font") then push (.dict (← findFont key))
  else
    let some value ← instance? category key | fail "undefinedresource"
    push value

/-- Whether text fits a template, in which `*` stands for any text and `?` for any character. -/
partial def fits (template text : ByteArray) : Bool :=
  go 0 0 none
where
  /-- `star` says where to go on after the last `*` if it stands for one more character than before. -/
  go (place index : Nat) (star : Option (Nat × Nat)) : Bool :=
    if place < template.size && template.get! place == 42 then go (place + 1) index (some (place + 1, index + 1))
    else if index == text.size && place == template.size then true
    else if place < template.size && index < text.size && (template.get! place == 63 || template.get! place == text.get! index) then
      go (place + 1) (index + 1) star
    else match star with
      | some (place, index) => if index ≤ text.size then go place index (some (place, index + 1)) else false
      | none => false

/-- Hands the names of all instances that fit a template to a procedure. -/
def forAllInstances (run : Run) : M Unit := do
  let category ← keyOf (← pop)
  let scratch ← popString
  let procedure ← popProcedure
  let template ← bytesOf (← popString)
  let mut keys := #[]
  for isGlobal in [false, true] do
    if let some block ← instances? category isGlobal then keys := keys ++ ((← get).dict block).entries.keysArray
  untilExit do for key in keys do
    spend 1
    if let .name name _ := Value.ofKey key then
      let text := (← get).memory.names.bytes name
      spend (text.size * template.size / 16)
      if fits template text then
        pushInto scratch text
        run procedure

def fonts : Array Operator := #[
  plain "definefont" do
    let font ← popDict
    defineFont (← keyOf (← pop)) font
    push (.dict font),
  plain "undefinefont" do undefineInstance (← categoryKey "Font") (← keyOf (← pop)),
  plain "findfont" do push (.dict (← findFont (← keyOf (← pop)))),
  plain "scalefont" do
    let size ← popFloat
    push (.dict (← makeFont (← popDict) (.scale size size))),
  plain "makefont" do
    let change ← matrixOf (← popArray)
    push (.dict (← makeFont (← popDict) change)),
  plain "setfont" do setFont (← popDict),
  plain "selectfont" do
    let change ← scaleOf (← pop)
    setFont (← makeFont (← findFont (← keyOf (← pop))) change),
  plain "currentfont" do push (.dict (← currentFont)),
  plain "rootfont" do push (.dict (← currentFont)),
  plain "findencoding" do findResource (← categoryKey "Encoding") (← keyOf (← pop)),
  plain "composefont" do
    let parts ← items (← popArray)
    let map ← match ← pop with
      | .dict map => pure map
      | name =>
        let some (.dict map) ← instance? (← categoryKey "CMap") (← keyOf name) | fail "undefinedresource"
        pure map
    let key ← keyOf (← pop)
    let parts ← parts.mapM fun part => do
      if let .dict _ := part then return part
      let name ← keyOf part
      match ← instance? (← categoryKey "CIDFont") name with
      | some font => return font
      | none => return .dict (← findFont name)
    push (.dict (← composeFont key map parts)),
  plain "defineresource" do
    let category ← keyOf (← pop)
    let value ← pop
    let key ← keyOf (← pop)
    let isFont := category == (← categoryKey "Font")
    if isFont || category == (← categoryKey "CIDFont") then
      let .dict font := value | fail "typecheck"
      if isFont then defineFont key font else defineCidFont key font
    else store (← newInstances category) key value
    push value,
  plain "undefineresource" do
    let category ← keyOf (← pop)
    undefineInstance category (← keyOf (← pop)),
  plain "findresource" do
    let category ← keyOf (← pop)
    findResource category (← keyOf (← pop)),
  plain "resourcestatus" do
    let category ← keyOf (← pop)
    let key ← keyOf (← pop)
    let isKnown ← if (← instance? category key).isSome then pure true
      else if category != (← categoryKey "Font") then pure false
      else match Value.ofKey key with
        | .name name _ => pure (PrinterFont.byName.contains (← textOf name))
        | _ => pure false
    if isKnown then
      pushInt 0
      pushInt 0
    pushBool isKnown,
  calling "resourceforall" forAllInstances]
where
  currentFont : M Nat := do
    match (← graphics).font with
    | some font => return font
    | none => findFont ((← intern "Helvetica") * 8)

end Ps
