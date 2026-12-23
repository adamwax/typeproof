import Ps.Letters
import Ps.Operators.File

/-! The operators of the procedure set `CIDInit`, by which programs make character maps and read CIDFonts. -/

namespace Ps

def updateMap (change : CodeMap → CodeMap) : M Unit := modify fun s => s.withAround fun around =>
  { around with codeMap := change around.codeMap }

/-- Takes rows of values from the stack, along with the mark below them. -/
def popRows (width : Nat) : M (Array (Array Value)) := do
  let count ← countToMark
  if count % width != 0 then fail "rangecheck"
  let values ← top count
  drop (count + 1)
  spend (count / 4)
  return (Array.range (count / width)).map fun row => values.extract (row * width) ((row + 1) * width)

/-- Takes the rows that say what codes select: the code or the first and the last of several, and a CID, a glyph's name, or a
character. An array has one such thing for each of the codes. -/
def popRanges (isSingle : Bool) : M (Array CodeRange) := do
  let font := (← get).around.codeFont
  let mut ranges := #[]
  for row in ← popRows (if isSingle then 2 else 3) do
    let first ← codeOf (row.getD 0 .null)
    let last ← if isSingle then pure first else codeOf (row.getD 1 .null)
    if first.size != last.size then fail "rangecheck"
    let range : CodeRange := { size := first.size, first := Pdf.CMap.number first, last := Pdf.CMap.number last, font, target := default }
    match row.back?.getD .null with
    | .array span _ =>
      for item in ← items span, code in [range.first:range.last + 1] do
        ranges := ranges.push { range with first := code, last := code, target := ← targetOf item }
    | value => ranges := ranges.push { range with target := ← targetOf value }
  allocate (64 * ranges.size)
  return ranges
where
  codeOf (value : Value) : M ByteArray := do
    let .string span _ := value | fail "typecheck"
    if span.length > 4 then fail "rangecheck"
    bytesOf span
  targetOf (value : Value) : M Target := do
    match value with
    | .int number => if number < 0 then fail "rangecheck" else return .number number.toNat
    | .name name _ => return .name name
    | .string span _ => return .number (Pdf.CMap.number (← bytesOf span))
    | _ => fail "typecheck"

/-- Ends the definition of a CIDFont whose other data follow in the file, in binary or in hexadecimal digits before a
`>`. -/
def readGlyphData (run : Run) : M Unit := do
  let count ← popNat
  let isHexadecimal := (← bytesOf (← popString)) == "Hex".toUTF8
  let number ← currentFile
  let data ← if isHexadecimal then readHex run number count else readBytes run number count
  spend (count / 32)
  if isHexadecimal then
    let { data, position, .. } ← fileAt number
    let stop := Pdf.Syntax.skipWhile isSpace data position
    if Pdf.Syntax.byteAt data stop == 62 then updateFile number fun file => { file with position := stop + 1 }
  let font ← innermost
  storeEntry font "GlyphData" (← newString data)
  let some name ← entry? font "CIDFontName" | fail "undefined"
  defineCidFont (← keyOf name) font
  endDict
  endDict

def cidInit : Array Operator := #[
  plain "begincmap" (startMap {}),
  plain "usecmap" do
    let some (.dict map) ← instance? (← categoryKey "CMap") (← keyOf (← pop)) | fail "undefinedresource"
    startMap (← codeMapOf map),
  plain "endcmap" do
    let { codeMaps, codeMap, .. } := (← get).around
    storeEntry (← innermost) "CodeMap" (.int codeMaps.size)
    modify fun s => s.withAround fun around => { around with codeMaps := around.codeMaps.push codeMap }
    startMap {},
  plain "usefont" do
    let codeFont ← popNat
    modify fun s => s.withAround fun around => { around with codeFont },
  /- The matrices of a font that a map changes are few and far between. -/
  plain "beginusematrix" (discard popInt),
  plain "endusematrix" (discard popArray),
  plain "endcodespacerange" do
    for row in ← popRows 2 do
      let #[.string low _, .string high _] := row | fail "typecheck"
      if low.length != high.length || low.length == 0 || low.length > 4 then fail "rangecheck"
      let region := (← bytesOf low, ← bytesOf high)
      updateMap fun map => { map with regions := map.regions.push region },
  plain "endcidrange" (addRanges false),
  plain "endcidchar" (addRanges true),
  plain "endbfrange" (addRanges false),
  plain "endbfchar" (addRanges true),
  plain "endnotdefrange" (addStandIns false),
  plain "endnotdefchar" (addStandIns true),
  calling "StartData" readGlyphData]
  ++ #["codespacerange", "cidrange", "cidchar", "bfrange", "bfchar", "notdefrange", "notdefchar"].map fun kind => plain s!"begin{kind}" do
    discard popInt
    push .mark
where
  startMap (codeMap : CodeMap) : M Unit := modify fun s => s.withAround fun around => { around with codeMap, codeFont := 0 }
  addRanges (isSingle : Bool) : M Unit := do
    let ranges ← popRanges isSingle
    updateMap fun map => { map with ranges := map.ranges ++ ranges }
  addStandIns (isSingle : Bool) : M Unit := do
    let ranges ← popRanges isSingle
    updateMap fun map => { map with standIns := map.standIns ++ ranges }

end Ps
