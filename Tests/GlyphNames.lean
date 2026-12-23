import Pdf.TrueTypeNames
import Tests.PdfSupport
import Tex.WordGap

/-! Which glyphs names mean, and how wide a space is at least. -/

namespace Tests

open Pdf

/-! ## Fonts made here -/

/-- Lists of numbers of two bytes each. -/
def halves (numbers : List (List Int)) : ByteArray :=
  numbers.flatten.foldl (init := .empty) fun bytes number =>
    let number := (number % 65536).toNat
    (bytes.push (number / 256).toUInt8).push number.toUInt8

/-- A number of four bytes, as two of two. -/
def whole (number : Int) : List Int := [number / 65536, number % 65536]

/-- A font that has nothing but some tables. -/
def fontOf (tables : List (String × ByteArray)) : TrueType :=
  let start := 12 + 16 * tables.length
  let (directory, body) := tables.foldl (init := (.empty, .empty)) fun (directory, body) (tag, table) =>
    (directory ++ tag.toUTF8 ++ halves [whole 0, whole (start + body.size), whole table.size], body ++ table)
  .tablesOf (halves [[1, 0, tables.length, 0, 0, 0]] ++ directory ++ body)

def maxp (count : Nat) : String × ByteArray := ("maxp", halves [[1, 0, count]])

/-- Names of glyphs. The first is `.notdef`, and the font has the others itself. -/
def post (names : List String) : String × ByteArray :=
  let numbers := (List.range names.length).map fun i => ((258 + i : Nat) : Int)
  ("post", halves [[2, 0], .replicate 14 0, [names.length + 1, 0], numbers]
    ++ names.foldl (init := .empty) fun bytes name => bytes.push name.utf8ByteSize.toUInt8 ++ name.toUTF8)

/-- Character maps, each with its platform, its encoding, and the glyphs of the characters from 65 on. -/
def cmap (maps : List (Nat × Nat × List Int)) : String × ByteArray :=
  let (records, body) := maps.foldl (init := ([], .empty)) fun (records, body) (platform, encoding, glyphs) =>
    (records ++ ([[platform, encoding], whole (4 + 8 * maps.length + body.size)] : List (List Int)),
      body ++ halves [[6, 10 + 2 * glyphs.length, 0, 65, glyphs.length], glyphs])
  ("cmap", halves ([0, maps.length] :: records) ++ body)

/-! ## Tests -/

/-- Glyphs that names in an encoding file mean. -/
def testGlyphNames : TestM Unit := do
  let names := post ["A", "uni0042", "index9", "dup", "dup", "", "seven"]
  let windows := (3, 1, [5, 6, 7])
  let other := [6, 5, 4]
  let check (title : String) (font : TrueType) (expected : List (String × Nat)) : TestM Unit := do
    let found := font.glyphsNamed (expected.map (·.1)).toArray
    check s!"glyphs by their names, {title}" (found.toList == expected.map (·.2)) s!"{expected.map (·.1)} are {found}"
  let spelled := [("uni0041", 5), ("uni41", 5), ("uni0043", 7), ("uni0044", 0), ("index6", 6), ("index7", 7), ("index8", 0), ("index99999", 0)]
  let wrong := ["", ".notdef", "Zeta", "uni", "index", "uni0041x", "uni0041.alt", "index6x", "Index6"].map (·, 0)
  check "with names in the font" (fontOf [maxp 8, names, cmap [windows]])
    ([("A", 1), ("uni0042", 2), ("index9", 3), ("dup", 4), ("seven", 7)] ++ spelled ++ wrong)
  check "without names in the font" (fontOf [maxp 8, cmap [windows]]) ([("A", 0), ("uni0042", 6), ("index9", 0)] ++ spelled ++ wrong)
  check "with two maps" (fontOf [maxp 8, cmap [(0, 3, other), windows]]) spelled
  check "with a map for Unicode alone" (fontOf [maxp 8, cmap [(0, 3, other)]]) [("uni0041", 6), ("uni0043", 4)]
  check "with maps for other systems" (fontOf [maxp 8, cmap [(0, 4, other), (1, 0, other), (3, 0, other)]]) [("uni0041", 0), ("index3", 3)]
  check "with names of glyphs that are not there" (fontOf [maxp 4, names]) [("index9", 3), ("dup", 0), ("seven", 0)]
  let accented := (3, 1, .replicate (0xe9 - 65) 0 ++ [3])
  check "in small letters" (fontOf [maxp 8, cmap [accented]]) [("uni00E9", 3), ("uni00e9", 3)]

/-- A thin space counts as a space, but not the widest gap beside a slanted letter. Lengths are in scaled points, for fonts of
10 pt. -/
def testGaps : TestM Unit := do
  for (title, space, gap, thin) in [("cmr10", 218453, 96573, 109229), ("cmti10", 234471, 68358, 111655), ("ptmr8r", 163840, 36040, 109228)] do
    let limit := (Tex.shortGap? space).getD 0
    check s!"a gap in {title}" (gap < limit && limit < thin) s!"{limit} is not between {gap} and {thin}"
  check "a font for symbols has no spaces" (Tex.shortGap? 0).isNone

end Tests

open Tests in
def main : IO UInt32 := runTests do
  testGlyphNames
  testGaps
