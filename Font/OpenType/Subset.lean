import Font.OpenType.Face
import Pdf.WriteTrueType

/-!
# Parts of fonts

A PDF brings its fonts along, but only with the glyphs that it shows.
-/

namespace Font.OpenType

open Pdf (word16 signed16 Cff Path)
open Pdf.Syntax (byteAt)
open Pdf.Builder (bigEndian)

/-- A font that has only some glyphs of another one. -/
structure Subset where
  /-- What goes into the PDF: a compact font for `FontFile3` with the subtype `CIDFontType0C`, or a TrueType font for
  `FontFile2`. -/
  data : ByteArray
  isCompact : Bool
  /-- Each glyph's number in the whole font, and the one that it has here. If the codes in the PDF are to be the former, it needs
  these as its `CIDToGIDMap`. A compact font doesn't, since it knows the old numbers as its CIDs. -/
  numbers : Array (Nat × Nat)

/-! ## Compact fonts -/

namespace Compact

/-- A glyph's program while it's written without subroutines. -/
private structure Flat where
  out : ByteArray := .empty
  /-- Where each number on the stack is in `out`, and its value. -/
  operands : Array (Nat × Int) := #[]
  stems : Nat := 0
  isDone : Bool := false
  /-- Whether there is something in it that must be drawn to know what it does. -/
  isOdd : Bool := false
  budget : Nat := 100000

/-- Copies the part of a glyph's program from `position` to `stop`, and what the subroutines have that it calls. -/
private partial def flatten (font : Cff) (glyph position stop depth : Nat) (flat : Flat) : Flat :=
  if position ≥ stop || flat.isDone || flat.isOdd then flat
  else if flat.budget == 0 then { flat with isOdd := true }
  else
    let { data, .. } := font
    let byte := (byteAt data position).toNat
    let next := (byteAt data (position + 1)).toNat
    let copy (size : Nat) (change : Flat → Flat) : Flat :=
      flatten font glyph (position + size) stop depth
        (change { flat with out := flat.out ++ data.extract position (position + size), budget := flat.budget - 1 })
    let push (size : Nat) (value : Int) : Flat :=
      copy size ({ · with operands := flat.operands.push (flat.out.size, value) })
    let clear (size : Nat) (stems : Nat := flat.stems) : Flat := copy size ({ · with operands := #[], stems })
    let stems := flat.stems + flat.operands.size / 2
    match byte with
    | 28 => push 3 (signed16 data (position + 1))
    | 1 | 3 | 18 | 23 => clear 1 stems
    | 19 | 20 => clear (1 + (stems + 7) / 8) stems
    | 10 | 29 =>
      let routines := if byte == 29 then font.globalRoutines
        else font.localRoutines.getD (font.selection.getD glyph 0) #[]
      match depth, flat.operands.back? with
      | depth + 1, some (start, number) =>
        match routines[(number + Cff.bias routines.size).toNat]? with
        | some (first, last) =>
          let inner := flatten font glyph first last depth
            { flat with out := flat.out.extract 0 start, operands := flat.operands.pop, budget := flat.budget - 1 }
          flatten font glyph (position + 1) stop (depth + 1) inner
        | none => { flat with isOdd := true }
      | _, _ => { flat with isOdd := true }
    | 11 => flat
    | 14 =>
      if flat.operands.size ≥ 4 then { flat with isOdd := true }
      else copy 1 ({ · with operands := #[], isDone := true })
    | 12 => if 34 ≤ next && next ≤ 37 then clear 2 else { flat with isOdd := true }
    | _ =>
      if byte < 32 then clear 1
      else if byte < 247 then push 1 (byte - 139)
      else if byte < 251 then push 2 ((byte - 247) * 256 + next + 108)
      else if byte < 255 then push 2 (-((byte - 251) * 256 + next + 108 : Int))
      else push 5 (signed16 data (position + 1))

/-- Writes a number of 65536ths for a glyph's program. -/
private def number (value : Int) (out : ByteArray) : ByteArray :=
  let bits (value : Int) (size : Nat) : Nat := (value.emod (2 ^ (8 * size))).toNat
  if value.emod 65536 != 0 then bigEndian (bits value 4) 4 (out.push 255)
  else
    let whole := value / 65536
    if -107 ≤ whole && whole ≤ 107 then out.push (bits (whole + 139) 1).toUInt8 else bigEndian (bits whole 2) 2 (out.push 28)

/-- A program that draws a path. `width` is that of the glyph, less the usual one of its font. -/
private def ofPath (path : Path) (width : Float) : ByteArray :=
  let fixed (value : Float) : Int := (value * 65536).round.toInt64.toInt
  let step (out : ByteArray) (x y : Int) (points : List (Float × Float)) (operator : UInt8) : ByteArray × Int × Int :=
    let (out, x, y) := points.foldl (init := (out, x, y)) fun (out, x, y) (toX, toY) =>
      (number (fixed toY - y) (number (fixed toX - x) out), fixed toX, fixed toY)
    (out.push operator, x, y)
  let (out, _) := path.foldl (init := (number (fixed width) .empty, 0, 0)) fun (out, x, y) part =>
    match part with
    | .move toX toY => step out x y [(toX, toY)] 21
    | .line toX toY => step out x y [(toX, toY)] 5
    | .curve x₁ y₁ x₂ y₂ toX toY => step out x y [(x₁, y₁), (x₂, y₂), (toX, toY)] 8
    | .close => (out, x, y)
  out.push 14

/-- The entries of a dictionary: the number of each operator, as in `Cff.dict`, and the bytes of it and its operands. -/
private partial def entries (data : ByteArray) (start stop : Nat) : Array (Nat × ByteArray) :=
  go start start #[]
where
  /-- Where a number ends that has its decimal digits in half bytes. -/
  endOfReal (position : Nat) : Nat :=
    let byte := byteAt data position
    if position ≥ stop || byte >>> 4 == 15 || byte &&& 15 == 15 then position + 1 else endOfReal (position + 1)
  go (start position : Nat) (found : Array (Nat × ByteArray)) : Array (Nat × ByteArray) :=
    if position ≥ stop then found
    else
      let byte := (byteAt data position).toNat
      if byte < 22 then
        let (operator, next) := if byte == 12 then (1200 + (byteAt data (position + 1)).toNat, position + 2) else (byte, position + 1)
        go next next (found.push (operator, data.extract start next))
      else
        let next := match byte with
          | 28 => position + 3
          | 29 => position + 5
          | 30 => endOfReal (position + 1)
          | _ => if byte < 247 then position + 1 else position + 2
        go start next found

/-- The bytes that a dictionary has for one operator, or none. -/
private def entry (entries : Array (Nat × ByteArray)) (operator : Nat) : ByteArray :=
  (entries.find? (·.1 == operator)).elim .empty (·.2)

private def index (items : Array ByteArray) : ByteArray :=
  if items.isEmpty then bigEndian 0 2 .empty
  else
    let (offsets, stop) := items.foldl (init := (#[1], 1)) fun (offsets, position) item =>
      (offsets.push (position + item.size), position + item.size)
    let size := Pdf.Builder.bytesFor stop
    let header := offsets.foldl (init := (bigEndian items.size 2 .empty).push size.toUInt8) fun out offset => bigEndian offset size out
    items.foldl (· ++ ·) header

/-- Runs of numbers that follow each other, each with its first number and how many come after that. -/
private def runs (numbers : Array Nat) : Array (Nat × Nat) :=
  numbers.foldl (init := #[]) fun runs number =>
    match runs.back? with
    | some (first, more) => if first + more + 1 == number then runs.pop.push (first, more + 1) else runs.push (number, 0)
    | none => runs.push (number, 0)

/-- Writes a font with some glyphs, in the order of their numbers and with the first one, which stands for unknown characters.
The numbers are the CIDs of the new font. `advances` tells how wide glyphs are. -/
def subset (font : Cff) (glyphs : Array Nat) (name : String) (advances : Nat → Nat) : ByteArray :=
  let { data, charStrings, selection, .. } := font
  let (_, next) := Cff.index data (byteAt data 2).toNat
  let dictionary := (Cff.index data next).1[0]?.getD (0, 0)
  let top := entries data dictionary.1 dictionary.2
  let offset? (operator : Nat) : Option Nat := Cff.offset? (Cff.dict data dictionary.1 dictionary.2) operator
  let fonts := (offset? 1236).elim #[dictionary] fun position => (Cff.index data position).1
  /- Which of the fonts in it are needed, and the private part of each. -/
  let used := glyphs.foldl (init := #[]) fun used glyph =>
    let font := selection.getD glyph 0
    if used.contains font then used else used.push font
  let privates := used.map fun number =>
    let (start, stop) := fonts.getD number (0, 0)
    match Cff.find? (Cff.dict data start stop) 18 with
    | some #[size, start] => (start.toUInt64.toNat, start.toUInt64.toNat + size.toUInt64.toNat)
    | _ => (0, 0)
  let programs := glyphs.map fun glyph =>
    let (start, stop) := charStrings.getD glyph (0, 0)
    let flat := flatten font glyph start stop 12 {}
    if !flat.isOdd then if flat.isDone then flat.out else flat.out.push 14
    else
      let (start, stop) := privates.getD ((used.idxOf? (selection.getD glyph 0)).getD 0) (0, 0)
      let usual := ((Cff.find? (Cff.dict data start stop) 21).bind (·.back?)).getD 0
      ofPath (font.outline glyph) ((advances glyph).toFloat - usual)
  let integer (value : Nat) (out : ByteArray) : ByteArray := bigEndian value 4 (out.push 29)
  let charset := (runs (glyphs.extract 1 glyphs.size)).foldl (init := (ByteArray.empty.push 2)) fun out (first, more) =>
    bigEndian more 2 (bigEndian first 2 out)
  let selected := glyphs.map fun glyph => (used.idxOf? (selection.getD glyph 0)).getD 0
  let changes := (Array.range selected.size).filter fun i => i == 0 || selected[i]! != selected[i - 1]!
  let choice := bigEndian glyphs.size 2 <| changes.foldl (init := bigEndian changes.size 2 (ByteArray.empty.push 3)) fun out i =>
    (bigEndian i 2 out).push (selected[i]!).toUInt8
  let shapes := index programs
  let privateParts := privates.map fun (start, stop) =>
    (entries data start stop).foldl (init := .empty) fun out (operator, bytes) => if operator == 19 then out else out ++ bytes
  let isKeyed := (offset? 1236).isSome
  let fontIndex (start : Nat) : ByteArray :=
    let (parts, _) := (used.zip privateParts).foldl (init := (#[], start)) fun (parts, position) (number, bytes) =>
      let (first, last) := fonts.getD number (0, 0)
      let matrix := if isKeyed then entry (entries data first last) 1207 else .empty
      (parts.push ((integer position (integer bytes.size matrix)).push 18), position + bytes.size)
    index parts
  let topIndex (charsetAt choiceAt shapesAt fontsAt : Nat) : ByteArray :=
    let put (value : Nat) (operator : List UInt8) (out : ByteArray) : ByteArray := operator.foldl (·.push ·) (integer value out)
    /- The font's own strings are the first after the 391 that all fonts know. -/
    let keyed := (((integer 0 (integer 392 (integer 391 .empty))).push 12).push 30)
    index #[keyed ++ entry top 1207 ++ entry top 5
      |> put (glyphs.back?.getD 0 + 1) [12, 34] |> put charsetAt [15] |> put choiceAt [12, 37] |> put shapesAt [17]
      |> put fontsAt [12, 36]]
  let start := (ByteArray.mk #[1, 0, 4, 4]) ++ index #[name.toUTF8]
  let shared := index #["Adobe".toUTF8, "Identity".toUTF8] ++ index #[]
  let charsetAt := start.size + (topIndex 0 0 0 0).size + shared.size
  let choiceAt := charsetAt + charset.size
  let shapesAt := choiceAt + choice.size
  let fontsAt := shapesAt + shapes.size
  let privatesAt := fontsAt + (fontIndex 0).size
  privateParts.foldl (· ++ ·)
    (start ++ topIndex charsetAt choiceAt shapesAt fontsAt ++ shared ++ charset ++ choice ++ shapes ++ fontIndex privatesAt)

end Compact

namespace Face

/-- The font as the PDF writer knows it. -/
def toTrueType (face : Face) : Pdf.TrueType :=
  let { data, unitsPerEm, glyphCount, .. } := face
  let tables := face.tables.map fun (tag, start, stop) => (tag.text, start, stop)
  { data, tables, unitsPerEm, compact := face.compact.get, glyphs := .ofFn (n := glyphCount) fun i => face.outlineSpan i }

/-- Makes a font that has only some glyphs. `name` is what the new font calls itself. -/
def subset (face : Face) (glyphs : Array GlyphId) (name : String) : Except String Subset := do
  let glyphs := ((glyphs.map (·.toNat)).push 0 |>.filter (· < max 1 face.glyphCount)).qsort (· < ·)
  let glyphs := glyphs.foldl (init := #[]) fun kept glyph => if kept.back? == some glyph then kept else kept.push glyph
  match face.compact.get with
  | some font =>
    let data := Compact.subset font glyphs name fun glyph => (face.advance glyph.toUInt32).toInt.toNat
    return { data, isCompact := true, numbers := glyphs.mapIdx fun i glyph => (glyph, i) }
  | none =>
    let (tables, places) ← face.toTrueType.reduce glyphs
    return { data := Pdf.TrueType.assemble tables, isCompact := false, numbers := glyphs.map fun glyph => (glyph, places.getD glyph 0) }

end Face

end Font.OpenType
