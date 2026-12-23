import Pdf.Builder
import Pdf.TrueType

/-! TrueType fonts with only the glyphs that a document uses. -/

namespace Pdf.TrueType

open Builder (bigEndian)

/-- Where the numbers of its parts are in a glyph that is put together from others, counted from the start of the data. -/
partial def partPlaces (font : TrueType) (glyph : Nat) : Array Nat :=
  let (start, stop) := font.glyphs.getD glyph (0, 0)
  if stop ≤ start + 10 || signed16 font.data start ≥ 0 then #[] else go (start + 10) stop #[]
where
  go (position stop : Nat) (found : Array Nat) : Array Nat :=
    if position + 4 > stop then found
    else
      let flags := word16 font.data position
      let has (bit : Nat) : Bool := flags &&& bit != 0
      let offsets := if has 1 then 4 else 2
      let scales := if has 8 then 2 else if has 64 then 4 else if has 128 then 8 else 0
      let found := found.push (position + 2)
      if has 32 then go (position + 4 + offsets + scales) stop found else found

/-- The glyphs that some others need, themselves included, with the one for unknown characters first. The table gives the
place of each. -/
partial def closure (font : TrueType) (glyphs : Array Nat) : Array Nat × Std.HashMap Nat Nat :=
  go 0 (glyphs.foldl add (#[0], {(0, 0)}))
where
  add (found : Array Nat × Std.HashMap Nat Nat) (glyph : Nat) : Array Nat × Std.HashMap Nat Nat :=
    let (kept, places) := found
    if places.contains glyph then found else (kept.push glyph, places.insert glyph kept.size)
  go (index : Nat) (found : Array Nat × Std.HashMap Nat Nat) : Array Nat × Std.HashMap Nat Nat :=
    match found.1[index]? with
    | none => found
    | some glyph => go (index + 1) ((font.partPlaces glyph).foldl (init := found) fun found place => add found (word16 font.data place))

/-- The sum of the numbers of four bytes that some data consist of. -/
def checksum (data : ByteArray) : UInt32 :=
  ((data.size + 3) / 4).fold (init := 0) fun index _ sum => sum + (word32 data (4 * index)).toUInt32

/-- Adds zeros up to a multiple of four bytes. -/
def padded (data : ByteArray) : ByteArray := data ++ zeros ((4 - data.size % 4) % 4)

/-- Puts a font file together from its tables, which have to be in the order of their tags. -/
def assemble (tables : Array (String × ByteArray)) : ByteArray := Id.run do
  let count := tables.size
  let power := count.log2
  let mut header := #[count, 16 * 2 ^ power, power, 16 * (count - 2 ^ power)].foldl (init := bigEndian 0x00010000 4 .empty)
    fun out value => bigEndian value 2 out
  let mut body := ByteArray.empty
  let mut head := 0
  for (tag, data) in tables do
    let offset := 12 + 16 * count + body.size
    let data := if tag == "head" then overwrite data 8 (zeros 4) else data
    if tag == "head" then head := offset
    header := bigEndian data.size 4 (bigEndian offset 4 (bigEndian (checksum data).toNat 4 (Serialize.text tag header)))
    body := body ++ padded data
  let file := header ++ body
  /- The font's own header has a number that makes the sum of the whole file a certain one. -/
  return overwrite file (head + 8) (bigEndian (0xB1B0AFBA - checksum file).toNat 4 .empty)
where
  overwrite (file : ByteArray) (position : Nat) (bytes : ByteArray) : ByteArray := bytes.copySlice 0 file position bytes.size

/-- The character maps by which viewers find the glyphs of a font that is only a set of signs: one for the codes, and one
for the codes in Unicode's private area. -/
def characterMaps (codes : Array (Nat × Nat)) : ByteArray :=
  let first := (codes[0]?.map (·.1)).getD 0
  let last := (codes.back?.map (·.1)).getD 0
  let count := last + 1 - first
  let glyphs := (codes.foldl (init := Array.replicate count 0) fun glyphs (code, glyph) => glyphs.set! (code - first) glyph).foldl
    (init := .empty) fun out glyph => bigEndian glyph 2 out
  let words (values : List Nat) (out : ByteArray) : ByteArray := values.foldl (init := out) fun out value => bigEndian value 2 out
  let plain := words [6, 10 + 2 * count, 0, first, count] .empty ++ glyphs
  let private_ := words [4, 32 + 2 * count, 0, 4, 4, 1, 0, 0xf000 + last, 0xffff, 0, 0xf000 + first, 0xffff, 0, 1, 4, 0] .empty ++ glyphs
  let header := bigEndian 20 4 (words [0, 2, 1, 0] .empty)
  bigEndian (20 + plain.size) 4 (words [3, 0] header) ++ plain ++ private_

/-- The tables of a font that has only some glyphs, and the new number of each. Nothing in it but the outlines, how wide they
are, and what fits them to pixels. -/
def reduce (font : TrueType) (glyphs : Array Nat) : Except String (Array (String × ByteArray) × Std.HashMap Nat Nat) := do
  let { data, .. } := font
  let table (tag : String) : Except String ByteArray := do
    let some (start, stop) := font.table? tag | throw s!"a TrueType font without the table {tag}"
    return data.extract start stop
  let (kept, places) := font.closure glyphs
  if kept.size > 0xffff then throw "a TrueType font of too many glyphs"
  let mut outlines := ByteArray.empty
  let mut offsets := #[0]
  for glyph in kept do
    let (start, stop) := font.glyphs.getD glyph (0, 0)
    let mut outline := data.extract start stop
    for place in font.partPlaces glyph do
      let number := bigEndian (places.getD (word16 data place) 0) 2 .empty
      outline := number.copySlice 0 outline (place - start) 2
    outlines := outlines ++ padded outline
    offsets := offsets.push outlines.size
  let isLong := outlines.size ≥ 0x20000
  let index := offsets.foldl (init := .empty) fun out offset => if isLong then bigEndian offset 4 out else bigEndian (offset / 2) 2 out
  let head ← table "head"
  let hhea ← table "hhea"
  let maxp ← table "maxp"
  let hmtx ← table "hmtx"
  let measured := max 1 (word16 hhea 34)
  let metrics := kept.foldl (init := .empty) fun out glyph =>
    let bearing := if glyph < measured then 4 * glyph + 2 else 4 * measured + 2 * (glyph - measured)
    bigEndian (word16 hmtx bearing) 2 (bigEndian (word16 hmtx (4 * min glyph (measured - 1))) 2 out)
  let put (target : ByteArray) (position value size : Nat) : ByteArray := (bigEndian value size .empty).copySlice 0 target position size
  let kept := bigEndian kept.size 2 .empty
  let tables : Array (String × Option ByteArray) := #[
    ("cvt ", (table "cvt ").toOption), ("fpgm", (table "fpgm").toOption), ("glyf", some outlines),
    ("head", some (put head 50 (if isLong then 1 else 0) 2)), ("hhea", some (kept.copySlice 0 hhea 34 2)),
    ("hmtx", some metrics), ("loca", some index), ("maxp", some (kept.copySlice 0 maxp 4 2)), ("prep", (table "prep").toOption)]
  return (tables.filterMap fun (tag, content) => content.map (tag, ·), places)

/-- Writes a font that has only the glyphs for some codes, which have to be in order. -/
def subset (font : TrueType) (codes : Array (Nat × Nat)) : Except String ByteArray := do
  let (tables, places) ← font.reduce (codes.map (·.2))
  return assemble (#[("cmap", characterMaps (codes.map fun (code, glyph) => (code, places.getD glyph 0)))] ++ tables)

/-- Writes a font with all that it has. A file can hold several fonts, of which this is the first. -/
def complete (font : TrueType) : ByteArray :=
  assemble (font.tables.map fun (tag, start, stop) => (tag, font.data.extract start stop))

/-- What a font calls itself for PostScript. It can have that name for the Macintosh, or for Windows with two bytes for each
letter. Both records, and which characters count, are in Microsoft's "Recommendations for OpenType fonts". -/
def postScriptName? (font : TrueType) : Option String := do
  let (table, _) ← font.table? "name"
  let { data, .. } := font
  let records := (List.range (word16 data (table + 2))).map (table + 6 + 12 * ·)
  let find (platform : Nat) (encodings : List Nat) : Option Nat := records.find? fun record =>
    word16 data record == platform && encodings.contains (word16 data (record + 2)) && word16 data (record + 6) == 6
  let record ← (find 1 [0]).or (find 3 [0, 1])
  let start := table + word16 data (table + 4) + word16 data (record + 10)
  let name := (Syntax.latin1 (data.extract start (start + word16 data (record + 8)))).toList.filter (Syntax.isRegular ·.toNat.toUInt8)
  if name.isEmpty then none else some (.ofList name)

/-- What a font says of its look, in thousandths of its size. -/
structure Look where
  /-- The left, lower, right, and upper edge of all glyphs laid over each other. -/
  box : Vector Int 4
  ascent : Int
  descent : Int
  /-- In degrees from the vertical, negative for fonts that lean to the right. -/
  italicAngle : Decimal
  isFixedPitch : Bool

def look (font : TrueType) : Look :=
  let start (tag : String) : Nat := (font.table? tag).elim font.data.size (·.1)
  let length (position : Nat) : Int := (1000 * signed16 font.data position).tdiv font.unitsPerEm
  let post := start "post"
  { box := .ofFn fun edge => length (start "head" + 36 + 2 * edge.val)
    ascent := length (start "hhea" + 4), descent := length (start "hhea" + 6)
    italicAngle := .ofRatio (signed16 font.data (post + 4) * 65536 + word16 font.data (post + 6)) 65536 2
    isFixedPitch := word32 font.data (post + 12) != 0 }

end Pdf.TrueType
