import Pdf.CMap
import Ps.Fonts

/-! The outlines of a program's fonts, and what it takes to show text with them. -/

namespace Ps

open Pdf (Matrix)
open Font.Type1 (Cipher.decrypt Cipher.charstringKey)

/-- What a font is called, or something else if that is nothing. -/
def fontName (font : Nat) : M String := do
  let .name name _ := ((← entry? font "FontName").or (← entry? font "CIDFontName")).getD .null | return "Unknown"
  let name ← textOf name
  return if name.isEmpty then "Unknown" else name

/-! ## Type 1 -/

def privateOf (font : Nat) : M Nat := do
  let some (.dict hidden) ← entry? font "Private" | fail "invalidfont"
  return hidden

/-- Undoes the encryption of a charstring. `hidden` is the `Private` dictionary of its font. -/
def plainCharstring (hidden : Nat) (bytes : ByteArray) : M ByteArray := do
  let padding ← match ← entry? hidden "lenIV" with
    | some (.int value) => pure value
    | _ => pure 4
  return if padding < 0 then bytes else (Cipher.decrypt Cipher.charstringKey bytes).extract padding.toNat bytes.size

/-- Part of what lies in a string, or in several that go on from each other. -/
def readPart (data : Value) (start length : Nat) : M ByteArray := do
  let part (span : Span) (start length : Nat) : M ByteArray :=
    let start := min start span.length
    bytesOf { block := span.block, start := span.start + start, length := min length (span.length - start) }
  match data with
  | .string span _ => part span start length
  | .array span _ =>
    let mut out := ByteArray.empty
    let mut start := start
    spend (span.length / 8 + 1)
    for piece in ← items span do
      let .string piece _ := piece | fail "invalidfont"
      if out.size < length then out := out ++ (← part piece start (length - out.size))
      start := start - piece.length
    return out
  | _ => return .empty

/-- The subroutines of a font. A CIDFont can have them among its other data. -/
def readSubrs (hidden : Nat) (data : Value) : M (Array ByteArray) := do
  if let some (.array span _) ← entry? hidden "Subrs" then
    return ← (← items span).mapM fun subr => do
      let .string span _ := subr | return .empty
      plainCharstring hidden (← bytesOf span)
  let count := min 65536 (← natParameter (some hidden) "SubrCount" 0)
  let size ← natParameter (some hidden) "SDBytes" 0
  let places ← readPart data (← natParameter (some hidden) "SubrMapOffset" 0) ((count + 1) * size)
  let place (index : Nat) : Nat := Pdf.CMap.number (places.extract (index * size) ((index + 1) * size))
  (Array.range (min count (places.size / max 1 size))).mapM fun index => do
    plainCharstring hidden (← readPart data (place index) (place (index + 1) - place index))

/-- A Type 1 font made of what a program has of one. Its matrix is one of thousandths, whatever the font's own is. -/
def makeType1 (name : String) (hidden : Nat) (box : Array Float) (subrs : Array ByteArray) (glyphs : Array (String × ByteArray)) :
    M Font.Type1 := do
  let numbers (key : String) : M (Array Float) := floatsIn hidden key #[]
  let decimal (value : Float) : Pdf.Decimal := .ofFloat value 5
  let mut hints := ""
  for key in ["BlueValues", "OtherBlues", "FamilyBlues", "FamilyOtherBlues", "StdHW", "StdVW", "StemSnapH", "StemSnapV"] do
    let values ← numbers key
    if !values.isEmpty || key == "BlueValues" then
      hints := s!"{hints}/{key} [{" ".intercalate (values.toList.map fun value => Font.PostScript.showNumber (decimal value))}] def\n"
  for key in ["BlueScale", "BlueShift", "BlueFuzz", "LanguageGroup", "ExpansionFactor"] do
    if let some value := (← entry? hidden key).bind Value.toFloat? then
      hints := s!"{hints}/{key} {Font.PostScript.showNumber (decimal value)} def\n"
  if let some (.bool true) ← entry? hidden "ForceBold" then hints := hints ++ "/ForceBold true def\n"
  let edge (index : Nat) : Pdf.Decimal := .ofFloat (box.getD index 0) 0
  return {
    name
    boundingBox := #v[edge 0, edge 1, edge 2, edge 3]
    stemWidth := (← numbers "StdVW")[0]?.map decimal
    subrs, glyphs
    clearText := #[.text "%!PS-AdobeFont-1.0\n10 dict begin\n/FontName ".toUTF8, .name,
      .text " def\n/PaintType 0 def\n/FontType 1 def\n/FontMatrix ".toUTF8, .matrix, .text " readonly def\n/Encoding ".toUTF8,
      .encoding, .text s!" def\n/FontBBox \{{" ".intercalate ((List.range 4).map fun index => Font.PostScript.showNumber (edge index))}} readonly def\ncurrentdict end\ncurrentfile eexec\n".toUTF8]
    privateText := #[
      .text s!"dup /Private 20 dict dup begin\n/RD \{string currentfile exch readstring pop} executeonly def\n/ND \{noaccess def} executeonly def\n/NP \{noaccess put} executeonly def\n/MinFeature \{16 16} def\n/password 5839 def\n{hints}/Subrs ".toUTF8,
      .subrs "RD" "NP", .text "\nND\n2 index /CharStrings ".toUTF8, .glyphs "RD" "ND",
      .text "\nend\nend\nreadonly put\nnoaccess put\ndup /FontName get exch definefont pop\nmark currentfile closefile\n".toUTF8] }

/-- Reads a Type 1 font from its dictionary and the one of its outlines. -/
def readType1 (font outlines : Nat) : M Font.Type1 := do
  let hidden ← privateOf font
  let { entries, .. } := (← get).dict outlines
  spend (entries.size * 4)
  let mut glyphs := #[]
  for (key, value) in entries do
    if let .name name _ := Value.ofKey key then
      let .string span _ := value | glyphs := glyphs.push (← textOf name, .empty)
      glyphs := glyphs.push (← textOf name, ← plainCharstring hidden (← bytesOf span))
  makeType1 (← fontName font) hidden (← floatsIn font "FontBBox" #[]) (← readSubrs hidden .null) glyphs

/-! ## CIDFonts of charstrings -/

/-- What the `GlyphDirectory` of a font has for a glyph. -/
def filed? (directory : Value) (number : Nat) : M (Option ByteArray) := do
  let found ← match directory with
    | .dict block => find? block (Value.intKey number)
    | .array span _ => if number < span.length then some <$> item span number else pure none
    | _ => pure none
  let some (.string span _) := found | return none
  return some (← bytesOf span)

/-- The part of a CIDFont that a glyph belongs to, and the glyph's charstring as the font has it. -/
def cidCharstring? (font cid : Nat) : M (Option (Nat × ByteArray)) := do
  let natural (name : String) : M Nat := natParameter (some font) name 0
  let partSize ← natural "FDBytes"
  let split (found : ByteArray) : Option (Nat × ByteArray) :=
    if found.size ≤ partSize then none else some (Pdf.CMap.number (found.extract 0 partSize), found.extract partSize found.size)
  if let some directory ← entry? font "GlyphDirectory" then return (← filed? directory cid).bind split
  let some data ← entry? font "GlyphData" | return none
  if cid ≥ (← natural "CIDCount") then return none
  let size := partSize + (← natural "GDBytes")
  let places ← readPart data ((← natural "CIDMapOffset") + cid * size) (2 * size)
  let start := Pdf.CMap.number (places.extract partSize size)
  let stop := Pdf.CMap.number (places.extract (size + partSize) (2 * size))
  return split (places.extract 0 partSize ++ (← readPart data start (stop - start)))

/-- The dictionary of one of the fonts that a CIDFont of charstrings consists of. -/
def partOf (font part : Nat) : M Nat := do
  let some (.array span _) ← entry? font "FDArray" | fail "invalidfont"
  if part ≥ span.length then fail "invalidfont"
  let .dict block ← item span part | fail "invalidfont"
  return block

/-- Reads one of the fonts that a CIDFont consists of, but none of its glyphs yet. -/
def readCidPart (font part : Nat) : M Font.Type1 := do
  let hidden ← privateOf (← partOf font part)
  let name ← fontName font
  makeType1 (if part == 0 then name else s!"{name}-{part}") hidden (← floatsIn font "FontBBox" #[])
    (← readSubrs hidden ((← entry? font "GlyphData").getD .null)) #[]

/-! ## TrueType -/

/-- Reads a TrueType font from the strings that a program has put it into. An odd byte at the end of one does not count. -/
def readTrueType (font : Nat) : M Outlines := do
  let some (.array span _) ← entry? font "sfnts" | fail "invalidfont"
  let mut data := ByteArray.empty
  for piece in ← items span do
    let .string span _ := piece | fail "invalidfont"
    allocate span.length
    spend (span.length / 16)
    data := data ++ (← bytesOf span).extract 0 (span.length - span.length % 2)
  let hasAll (outlines : Pdf.TrueType) (tables : List String) : Bool := tables.all fun tag => (outlines.table? tag).isSome
  let outlines ←
    if (← entry? font "GlyphDirectory").isNone then
      match Pdf.TrueType.ofBytes data with
      | .ok outlines => pure outlines
      | .error _ => fail "invalidfont"
    else
      let outlines := Pdf.TrueType.tablesOf data
      if (← natParameter (some font) "MetricsCount" 0) < 2 then pure outlines
      else if hasAll outlines ["hhea", "maxp"] then pure (withOwnWidths outlines)
      else fail "invalidfont"
  if !hasAll outlines ["head", "hhea", "hmtx", "maxp"] then fail "invalidfont"
  return .trueType (← fontName font) outlines
where
  /-- Makes room for the widths that glyphs bring along. -/
  withOwnWidths (outlines : Pdf.TrueType) : Pdf.TrueType :=
    let { data, tables, .. } := outlines
    let (header, headerStop) := (outlines.table? "hhea").getD (0, 0)
    let count := Pdf.word16 data (((outlines.table? "maxp").getD (0, 0)).1 + 4)
    let start := data.size
    let data := data ++ data.extract header (min headerStop (header + 34)) ++ Pdf.Builder.bigEndian count 2 .empty
    let tables := tables.filter fun (tag, _) => tag != "hhea" && tag != "hmtx"
    { outlines with
      data := data ++ Pdf.zeros (4 * count)
      tables := tables ++ #[("hhea", start, data.size), ("hmtx", data.size, data.size + 4 * count)] }

/-- Adds glyphs that a font keeps apart from its tables, along with those that they are put together from. -/
partial def addGlyphs (font : Nat) (directory : Value) (outlines : Pdf.TrueType) : List Nat → M Pdf.TrueType
  | [] => return outlines
  | index :: rest => do
    let isThere := (outlines.glyphs.getD index (0, 0)).2 > 0
    let some glyph ← if isThere || index > 0xffff then pure none else filed? directory index
      | return ← addGlyphs font directory outlines rest
    allocate glyph.size
    let measures := 2 * (← natParameter (some font) "MetricsCount" 0)
    let start := outlines.data.size + min measures glyph.size
    let data := outlines.data ++ glyph
    let widths := ((outlines.table? "hmtx").getD (0, 0)).1 + 4 * index
    let data := if measures ≥ 4 && glyph.size ≥ 4 && widths + 4 ≤ start then glyph.copySlice 0 data widths 4 else data
    let glyphs := outlines.glyphs ++ .replicate (index + 1 - outlines.glyphs.size) (0, 0)
    let outlines := { outlines with data, glyphs := glyphs.set! index (start, data.size) }
    addGlyphs font directory outlines ((outlines.partPlaces index).toList.map (Pdf.word16 outlines.data) ++ rest)

/-- The number of the glyph that a CIDFont of TrueType outlines has for a CID. -/
def glyphOfCid (font cid : Nat) : M Nat := do
  match ← entry? font "CIDMap" with
  | none | some .null => return cid
  | some (.int offset) => return (cid + offset).toNat
  | some (.dict block) =>
    let some (.int index) ← find? block (Value.intKey cid) | return 0
    return index.toNat
  | some map =>
    let size ← natParameter (some font) "GDBytes" 2
    return Pdf.CMap.number (← readPart map (cid * size) size)

/-! ## Faces -/

/-- What it takes to show text in a font. -/
structure Face where
  /-- The font's dictionary. -/
  font : Nat
  /-- Maps the font's own units onto those of the program's coordinates. -/
  matrix : Matrix
  /-- The part that a composite font has in that, if the font belongs to one. -/
  above : Matrix := {}
  encoding : Span := {}
  program : Nat
  /-- The dictionary of outlines, or that of the widths that take the place of the font's own. -/
  outlines : Nat := 0
  metrics : Option Nat := none
  /-- The procedure that draws a glyph, and whether it goes by the glyph's name rather than by its number. -/
  procedure : Option Value := none
  isByName : Bool := false
  /-- Whether the font has CIDs in the place of names. -/
  isCid : Bool := false
deriving Inhabited

def fontMatrix (font : Nat) : M Matrix := do
  let some (.array span _) ← entry? font "FontMatrix" | fail "invalidfont"
  matrixOf span

/-- The number that is in the most use for a glyph's size, so that glyphs drawn by a program come out about a thousand
units high. -/
def drawnScale (size : Float) : Float :=
  if size > 0 && size.isFinite then (10 : Float).pow (100 * size).log10.round else 1

/-- Finds the outlines of a font if they have been read before, and else reads them. -/
def programFor (key : ProgramKey) (read : M Outlines) : M Nat := do
  match (← get).page.resources.programOf[key]? with
  | some program => return program
  | none => addProgram key (← read)

def numberOfFont (font : Nat) : M Nat := do
  let some (.fontId number) ← entry? font "FID" | fail "invalidfont"
  return number

/-- Prepares a font whose glyphs a procedure draws. -/
def openDrawn (face : Face) (procedure : Option Value) : M Face := do
  let some procedure := procedure | fail "invalidfont"
  let program ← programFor (.font (← numberOfFont face.font) 0) do
    return .drawn (drawnScale ((face.matrix * (← graphics).matrix).scaleFactor / (← get).page.canvas.unit))
  return { face with program, procedure := some procedure }

/-- Prepares a font for showing text. `above` is the matrix of the composite font that it belongs to. -/
def openFace (font : Nat) (above : Matrix := {}) : M Face := do
  let some (.int type) ← entry? font "FontType" | fail "invalidfont"
  let encoding ← match ← entry? font "Encoding" with
    | some (.array span _) => pure span
    | _ => pure {}
  let face : Face := { font, matrix := (← fontMatrix font) * above, above, encoding, program := 0 }
  if type == 3 then
    let procedure ← entry? font "BuildGlyph"
    return { (← openDrawn face (procedure.or (← entry? font "BuildChar"))) with isByName := procedure.isSome }
  let some (.dict outlines) ← entry? font "CharStrings" | fail "invalidfont"
  let metrics ← match ← entry? font "Metrics" with
    | some (.dict block) => pure (some block)
    | _ => pure none
  let program ← programFor (.outlines outlines) (if type == 42 then readTrueType font else .type1 <$> readType1 font outlines)
  return { face with program, outlines, metrics }

/-- Prepares a CIDFont for showing one of its glyphs, and returns the CID of the one to show, which is the first if there is
no such glyph. -/
def openCid (font cid : Nat) (above : Matrix) : M (Face × Nat) := do
  let some (.int type) ← entry? font "CIDFontType" | fail "invalidfont"
  let matrix ← match ← entry? font "FontMatrix" with
    | some (.array span _) => pure ((← matrixOf span) * above)
    | _ => pure above
  let metrics ← match ← entry? font "Metrics" with
    | some (.dict block) => pure (some block)
    | _ => pure none
  let face : Face := { font, matrix, above, program := 0, metrics, isCid := true }
  let number ← numberOfFont font
  match type with
  | 0 =>
    let found ← cidCharstring? font cid
    let cid := if found.isSome then cid else 0
    let found ← if found.isSome then pure found else cidCharstring? font 0
    let part := found.elim 0 (·.1)
    let program ← programFor (.font number part) (.type1 <$> readCidPart font part)
    return ({ face with matrix := (← fontMatrix (← partOf font part)) * matrix, program }, cid)
  | 1 => return (← openDrawn face (← entry? font "BuildGlyph"), cid)
  | 2 => return ({ face with program := ← programFor (.font number 0) (readTrueType font) }, cid)
  | _ => fail "invalidfont"

/-! ## Glyphs -/

def updateProgram (number : Nat) (change : Program → Program) : M Unit := modify fun s => s.withPage fun page =>
  { page with resources := { page.resources with programs := page.resources.programs.modify number change } }

/-- Notes a glyph that a font has not shown before. -/
def noteGlyph (face : Face) (glyph : Nat) (use : GlyphUse) : M GlyphUse := do
  let use := { use with order := ((← get).page.resources.programs.getD face.program default).glyphs.size }
  updateProgram face.program fun program => { program with glyphs := program.glyphs.insert glyph use }
  return use

def notDefined : M Name := intern ".notdef"

/-- Looks up a glyph of a TrueType font by its number. Some programs add glyphs to a font as they need them. -/
def trueTypeGlyph (face : Face) (outlines : Pdf.TrueType) (index : Nat) : M GlyphUse := do
  let (start, stop) := outlines.glyphs.getD index (0, 0)
  let outlines ←
    if start < stop then pure outlines
    else
      let outlines ← match ← entry? face.font "GlyphDirectory" with
        | some directory => pure (.trueType (← fontName face.font) (← addGlyphs face.font directory outlines [index]))
        | none => readTrueType face.font
      updateProgram face.program fun program => { program with outlines }
      let .trueType _ outlines := outlines | fail "invalidfont"
      pure outlines
  return { width := outlines.advance index, object := index }

/-- Looks a glyph up in a font that has outlines. One that it lacks counts as `.notdef`. -/
partial def outlinedGlyph (face : Face) (glyph : Nat) : M GlyphUse := do
  let program := (← get).page.resources.programs.getD face.program default
  if let some use := program.glyphs[glyph]? then return use
  let text := glyphText (← get).memory.names glyph
  let use : GlyphUse ← match program.outlines, numberOf? glyph with
    | .standard standard, _ =>
      match (PrinterFont.standardGlyphs standard)[text]? with
      | some width => pure { width := width.toFloat }
      | none => pure { width := if standard.startsWith "Courier" then 600 else 250, isKnown := false }
    | .type1 font, number =>
      match font.outline? text with
      | some (.ok outline) => pure { width := outline.width }
      | some (.error _) => fail "invalidfont"
      | none =>
        let more? ← match number with
          | some cid => withCid? font text cid
          | none =>
            if (← find? face.outlines (glyph * 8)).isNone then pure none
            else pure (some (← readType1 face.font face.outlines))
        match more? with
        | some font =>
          if (font.charstring? text).isNone then fail "invalidfont"
          updateProgram face.program fun program => { program with outlines := .type1 font }
          return ← outlinedGlyph face glyph
        | none =>
          if number.isSome || text == ".notdef" then pure { isKnown := false }
          else pure { (← outlinedGlyph face (← notDefined)) with isKnown := false }
    | .trueType _ outlines, some cid => trueTypeGlyph face outlines (← glyphOfCid face.font cid)
    | .trueType _ outlines, none =>
      match ← find? face.outlines (glyph * 8) with
      | some (.int index) => trueTypeGlyph face outlines index.toNat
      | _ => if text == ".notdef" then pure { width := outlines.advance 0 } else outlinedGlyph face (← notDefined)
    | .drawn _, _ => fail "invalidfont"
  noteGlyph face glyph use
where
  /-- Adds a glyph of a CIDFont to the font that has its outlines. -/
  withCid? (font : Font.Type1) (text : String) (cid : Nat) : M (Option Font.Type1) := do
    let some (part, charstring) ← cidCharstring? face.font cid | return none
    let charstring ← plainCharstring (← privateOf (← partOf face.font part)) charstring
    return some { font with glyphs := font.glyphs.push (text, charstring) }

end Ps
