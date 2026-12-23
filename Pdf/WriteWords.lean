import Font.OpenType.Subset
import Pdf.Content
import Pdf.Spelling
import Pdf.Whole
import Pdf.WriteFont

/-! Putting the OpenType fonts that words are set in into a PDF. Each glyph has its number in the whole font as its code there, in two
bytes. -/

namespace Pdf.Write

open Builder (bigEndian)
open Font.OpenType (Face GlyphId tag)

/-- Lists some numbers of each glyph as a CIDFont does. Those of glyphs that follow each other are in one array. -/
def byGlyph (rows : Array (Nat × Array Object)) : Object :=
  let runs := rows.foldl (init := #[]) fun (runs : Array (Nat × Nat × Array Object)) (glyph, numbers) =>
    match runs.back? with
    | some (first, last, others) =>
      if last + 1 == glyph then runs.pop.push (first, glyph, others ++ numbers) else runs.push (glyph, glyph, numbers)
    | none => runs.push (glyph, glyph, numbers)
  .array (runs.flatMap fun (first, _, numbers) => #[.int first, .array numbers])

/-- What most glyphs have, so that a font has to list only the others. If nothing is more frequent, it is `standard`, which needs no
mention. -/
def usual {α : Type} [BEq α] [Hashable α] (standard : α) (values : Array α) : α :=
  let counts : Std.HashMap α Nat := values.foldl (init := {}) fun counts value => counts.alter value fun count? => some (count?.getD 0 + 1)
  let most (best : α × Nat) (value : α) (count : Nat) : α × Nat := if best.2 < count then (value, count) else best
  (counts.fold (init := (standard, counts.getD standard 0)) most).1

/-- Turns a font's units into thousandths of its size, rounded as in TeX Live. -/
def pdfUnits (face : Face) (length : Int) : Int := (Decimal.ofRatio (1000 * length) face.unitsPerEm 0).mantissa

/-- How far a glyph moves the pen in text that runs down, and how high above its own baseline it starts there. Compact fonts that don't
say the latter have the values that all fonts have by default. -/
def drop (face : Face) (glyph : GlyphId) : Int × Int :=
  let { data, vertical, .. } := face
  let advance := pdfUnits face (face.downAdvance glyph).toInt
  let table? (name : String) : Option Nat := (face.table? (tag name)).map (·.1)
  if face.compact.get.isSome then
    match table? "VORG" with
    | none => (1000, 880)
    | some origins =>
      let place (i : Nat) : Nat := origins + 8 + 4 * i
      let own? := Font.OpenType.search? (word16 data (origins + 6)) fun i =>
        let listed := word16 data (place i)
        Font.OpenType.locate glyph.toNat listed listed
      (advance, pdfUnits face (signed16 data (own?.elim (origins + 4) (place · + 2))))
  else if vertical.count == 0 then
    (advance, pdfUnits face (signed16 data ((table? "OS/2").elim ((table? "hhea").getD data.size + 4) (· + 68))))
  else (advance, pdfUnits face (((face.box? glyph).getD {}).top.toInt + vertical.bearing data glyph.toNat))

/-- The ranges of characters that a font has glyphs for, in order. -/
def characterRanges (face : Face) : Array (Nat × Nat) :=
  let { data, characters := start, .. } := face
  let some_ (count : Nat) (range : Nat → Nat × Nat) : Array (Nat × Nat) := (Array.range (min count data.size)).map range
  let ranges := match word16 data start with
    | 0 => #[(0, 255)]
    | 4 =>
      let count := word16 data (start + 6) / 2
      some_ count fun i => (word16 data (start + 16 + 2 * (count + i)), word16 data (start + 14 + 2 * i))
    | 6 => #[(word16 data (start + 6), word16 data (start + 6) + word16 data (start + 8))]
    | 10 => #[(word32 data (start + 12), word32 data (start + 12) + word32 data (start + 16))]
    | _ => some_ (word32 data (start + 12)) fun i => (word32 data (start + 16 + 12 * i), word32 data (start + 20 + 12 * i))
  (ranges.foldl (init := (#[], 0)) fun (ranges, next) (first, last) =>
    let (first, last) := (max next first, min last 0x10ffff)
    if first ≤ last then (ranges.push (first, last), last + 1) else (ranges, next)).1

/-- How a character says what its glyph stands for. -/
inductive Kind where
  | usual
  /-- It is a form of other characters, which Unicode has only for older encodings. -/
  | form
  /-- It means what a font wants it to. -/
  | private_
deriving BEq

def Kind.of (code : Nat) : Kind :=
  let isIn (ranges : List (Nat × Nat)) : Bool := ranges.any fun (first, last) => first ≤ code && code ≤ last
  if isIn [(0xe000, 0xf8ff), (0xf0000, 0x10ffff)] then .private_
  else if isIn [(0x2e80, 0x2fdf), (0xf900, 0xfdff), (0xfe70, 0xfeff)] then .form
  else .usual

/-- The character that a font has each of some glyphs for. Of several, it is the first one of the most telling kind. Glyph 0 is for all
characters that a font lacks. -/
def charactersOf (face : Face) (glyphs : Array Nat) : Std.HashMap Nat (Kind × String) := Id.run do
  let wanted : Std.HashSet Nat := .ofArray glyphs
  let rank (kind : Kind) : Nat := kind.ctorIdx
  let mut found := {}
  for (first, last) in characterRanges face do
    for code in [first:last + 1] do
      let glyph := (face.glyph code.toUInt32).toNat
      if glyph != 0 && wanted.contains glyph then
        let kind := Kind.of code
        if (found[glyph]? : Option (Kind × String)).all fun (other, _) => rank kind < rank other then
          found := found.insert glyph (kind, .singleton (.ofNat code))
  return found

/-- The character for a ligature of lam and alef. Unicode has two for each of them. -/
def lamAlef? (text : String) : Option String :=
  (["\u0644\u0622", "\u0644\u0623", "\u0644\u0625", "\u0644\u0627"].idxOf? text).map fun index => .singleton (.ofNat (0xfef5 + 2 * index))

/-- The text that each glyph stands for, and what programs are told about that. If a document has chosen a glyph only by its number,
such as a large sign for a sum, the font tells. -/
def textsOf (face : Face) (program : TrueType) (glyphs : Array Nat) (uses : WordText.Uses) : Std.HashMap Nat String × (Nat → String) :=
  let isLigature (text : String) : Bool := text.length > 1 && Spelling.isRightToLeft text
  let unclear := glyphs.filter fun glyph => ((uses.alone.getD glyph {}).most?).all isLigature
  let characters := if unclear.isEmpty then {} else charactersOf face unclear
  let usual := characters.filterMap fun _ (kind, text) => if kind == .usual then some text else none
  let texts := uses.texts usual fun glyph => (face.advance glyph.toUInt32).toInt
  let others := unclear.filter (!texts.contains ·)
  let names := if others.isEmpty then #[] else program.compact.elim program.names (·.names)
  let texts := others.foldl (init := texts) fun texts glyph =>
    ((names[glyph]?.bind (GlyphNames.toText? ·)).or (characters[glyph]?.map (·.2))).elim texts (texts.insert glyph)
  (texts, fun glyph => match texts[glyph]? with
    | none => "\ufffd"
    /- A space without a width, which is better than what programs take for the text of a glyph that has none. -/
    | some "" => "\u200b"
    /- Programs turn the letters of a word around, and those of one glyph with them. One character stays what it is. -/
    | some text =>
      if isLigature text then
        (((characters[glyph]?.map (·.2)).filter Spelling.isRightToLeft).or (lamAlef? text)).getD text
      else text)

/-- Puts a font with the glyphs that are shown into the PDF, for text that runs to the right or down. Returns what it takes to write
words in it, apart from its size and look. -/
def addWordFont (font : Tex.WordFont) (uses : WordText.Uses) (resource : String) : ExceptT String BuildM Content.WordFace := do
  let { isVertical, .. } := font.options
  let face ← Face.ofBytes font.data font.number
  let program := face.toTrueType
  let glyphs := uses.alone.keysArray.qsort (· < ·)
  let name := program.postScriptName?.getD "Font"
  let { data, isCompact, numbers } ← face.subset (glyphs.map (·.toUInt32)) name
  let name := s!"{subsetTag (glyphs.map toString)}+{name}"
  let file ← add <| if isCompact then Builder.deflated (Serialize.text " /Subtype /CIDFontType0C" .empty) data
    else Builder.deflated (Serialize.text s!" /Length1 {data.size}" .empty) data
  let { box, ascent, descent, italicAngle, isFixedPitch } := program.look
  /- The table for Windows comes first in TeX Live's PDFs, where programs take the height of lines from this. -/
  let (ascent, descent) := match face.table? (tag "OS/2") with
    | some (table, _) => (pdfUnits face (signed16 font.data (table + 68)), pdfUnits face (signed16 font.data (table + 70)))
    | none => (ascent, descent)
  let flags : Nat := (if isFixedPitch then 1 else 0) ||| 4 ||| (if italicAngle.mantissa == 0 then 0 else 64)
  let descriptor ← addObject (.dict ⟨#[("Type", .name "FontDescriptor"), ("FontName", .name name), ("Flags", flags),
    ("FontBBox", .array (box.toArray.map .int)), ("ItalicAngle", .real italicAngle), ("Ascent", ascent), ("Descent", descent),
    ("CapHeight", ascent), ("StemV", 80), (if isCompact then "FontFile3" else "FontFile2", .ref file 0)]⟩)
  let (texts, told) := textsOf face program glyphs uses
  let map ← add <| Builder.deflated .empty <| textMap name "FFFF" <| glyphs.map fun glyph =>
    (Serialize.hexWord glyph, Serialize.utf16 (told glyph))
  let widths := glyphs.map fun glyph => (glyph, pdfUnits face (face.advance glyph.toUInt32).toInt)
  let drops := if isVertical then glyphs.map fun glyph => (glyph, drop face glyph.toUInt32) else #[]
  let mut entries : Dict := ⟨#[("Type", .name "Font"), ("Subtype", .name (if isCompact then "CIDFontType0" else "CIDFontType2")),
    ("BaseFont", .name name), ("FontDescriptor", .ref descriptor 0),
    ("CIDSystemInfo", .dict ⟨#[("Registry", .string "Adobe".toUTF8), ("Ordering", .string "Identity".toUTF8), ("Supplement", 0)]⟩)]⟩
  let usualWidth : Int := usual 1000 (widths.map (·.2))
  if usualWidth != 1000 then entries := entries.insert "DW" (.int usualWidth)
  let others := widths.filter (·.2 != usualWidth)
  if !others.isEmpty then entries := entries.insert "W" (byGlyph (others.map fun (glyph, width) => (glyph, #[.int width])))
  if isVertical then
    let (usualHeight, usualTop) := usual (1000, 880) (drops.map (·.2))
    if (usualHeight, usualTop) != (1000, 880) then entries := entries.insert "DW2" (.array #[.int usualTop, .int (-usualHeight)])
    let others := (widths.zip drops).filter (·.2.2 != (usualHeight, usualTop))
    if !others.isEmpty then
      entries := entries.insert "W2" <| byGlyph <| others.map fun ((glyph, width), (_, height, top)) =>
        (glyph, #[.int (-height), .int ((width + 1) / 2), .int top])
  if !isCompact then
    let size := 2 * (glyphs.back?.getD 0 + 1)
    let map := numbers.foldl (init := zeros size) fun map (old, new) => (bigEndian new 2 .empty).copySlice 0 map (2 * old) 2
    entries := entries.insert "CIDToGIDMap" (.ref (← add (Builder.deflated .empty map)) 0)
  let descendant ← addObject (.dict entries)
  let encoding := if isVertical then "Identity-V" else "Identity-H"
  let object ← addObject (.dict ⟨#[("Type", .name "Font"), ("Subtype", .name "Type0"),
    ("BaseFont", .name (if isCompact then s!"{name}-{encoding}" else name)), ("Encoding", .name encoding),
    ("DescendantFonts", .array #[.ref descendant 0]), ("ToUnicode", .ref map 0)]⟩)
  return {
    name := resource, object, texts, isVertical
    widths := .ofArray (if isVertical then drops.map fun (glyph, down, _) => (glyph, .ofInt down) else widths.map fun (glyph, width) => (glyph, .ofInt width)) }

/-- How words of a font look, given one that has the same outlines. `states` has the object for each opacity from 0 to 255. -/
def styled (font : Tex.WordFont) (face : Content.WordFace) (states : Std.HashMap Nat Nat) : Content.WordFace :=
  let { extend, slant, embolden, color, isVertical, .. } := font.options
  let rounded (value : Float) (scale : Float) : Int := (value * scale).round.toInt64.toInt
  let write (values : Array Decimal) (operator : String) (out : ByteArray) : ByteArray :=
    Serialize.text s!"{operator} " (values.foldl (init := out) fun out value => (Serialize.decimal value out).push 32)
  let opacity? := color.map fun color => color.toNat % 256
  let state? := opacity?.bind fun opacity => states[opacity]?.map fun object => (s!"G{opacity}", object)
  let look := color.elim .empty fun color =>
    let parts := #[24, 16, 8].map fun shift => Decimal.ofRatio (color.toNat >>> shift % 256) 255 4
    write parts "rg" (write parts "RG" .empty)
  let look := state?.elim look fun (name, _) => Serialize.text s!"/{name} gs " look
  /- As in TeX Live, the width of the line is in TeX's points, but counted as PDF's. -/
  let line := rounded (.ofInt font.size * embolden.toFloat) (1 / 6553.6)
  let look := if embolden == 0 then look else write #[{ mantissa := line, places := 3 }] "w" (Serialize.text "2 Tr " look)
  let (extended, slanted) := (rounded extend.toFloat 10000, rounded slant.toFloat 10000)
  { face with
    size := .ofRatio (font.size * 25) 1644544 4
    matrix := if isVertical then #[slanted, 10000, -extended, 0] else #[extended, 0, slanted, 10000]
    extend := extend.toFloat, look, state? }

/-- Puts the fonts of words into the PDF, with the glyphs that `pages` show. The names of these fonts count on from `first`. There is
nothing for a font that no page shows, nor for one that a PDF cannot have. -/
def addWordFonts (fonts : Array Tex.WordFont) (pages : Array Tex.Page) (first : Nat) (whole : Whole) :
    Embed.ImportM (Array (Option Content.WordFace)) := do
  if fonts.isEmpty then return #[]
  /- For each font, the first one with the same outlines. -/
  let shared := fonts.map fun font => (fonts.findIdx? fun other =>
    other.file == font.file && other.number == font.number && other.options.isVertical == font.options.isVertical).getD 0
  let uses := pages.foldl (init := Array.replicate fonts.size ({} : WordText.Uses)) fun uses page =>
    page.marks.foldl (init := uses) fun uses mark =>
      if let .word font _ _ word := mark then uses.modify (shared.getD font 0) (·.add word) else uses
  let mut faces : Array (Option Content.WordFace) := #[]
  let mut states : Std.HashMap Nat Nat := {}
  for font in fonts, first' in shared, uses in uses do
    let mut face? := faces.getD first' none
    if !uses.alone.isEmpty then
      let name := s!"F{first + faces.size}"
      let taken? ← whole.takeWordFont? font uses.alone.keysArray
      match ← taken?.elim (addWordFont font uses name).run fun face => pure (.ok { face with name }) with
      | .ok face => face? := some face
      | .error reason =>
        let name := (System.FilePath.mk font.file).fileName.getD font.file
        complain s!"a PDF cannot have the font {name} ({reason})"
    if let some color := font.options.color then
      let opacity := color.toNat % 256
      if face?.isSome && !states.contains opacity then
        let value := Object.real (.ofRatio opacity 255 4)
        states := states.insert opacity (← addObject (.dict ⟨#[("Type", .name "ExtGState"), ("CA", value), ("ca", value)]⟩))
    faces := faces.push (face?.map (styled font · states))
  return faces

end Pdf.Write
