import Ps.Name

/-! Character maps, by which a font that is put together from others takes a string apart and finds its glyphs. -/

namespace Ps

/-- What some codes select in the font that they lead to. -/
inductive Target where
  /-- A number for the first of them, and the next ones for those that follow. They are CIDs, or characters of a font that has
  an encoding. -/
  | number (first : Nat)
  /-- The name of a glyph. -/
  | name (name : Name)
deriving Inhabited

/-- Codes of the same size that follow each other. -/
structure CodeRange where
  /-- How many bytes each has. -/
  size : Nat
  first : Nat
  last : Nat
  /-- Which of the fonts they lead to. -/
  font : Nat
  target : Target
deriving Inhabited

structure CodeMap where
  /-- The first and the last code of each region that strings take their codes from. Every byte of a code lies between those
  two have at its place. -/
  regions : Array (ByteArray × ByteArray) := #[]
  ranges : Array CodeRange := #[]
  /-- What stands in for codes without a character, which is the same for all in a range. -/
  standIns : Array CodeRange := #[]
deriving Inhabited

namespace CodeMap

/-- How many bytes the code at a place of a string has. One from no region is as long as those that begin like it. -/
def sizeAt (map : CodeMap) (text : ByteArray) (position : Nat) : Nat :=
  let (_, size) := map.regions.foldl (init := (0, 1)) fun (known, size) (low, high) =>
    let isAlike (place : Nat) : Bool :=
      let byte := Pdf.Syntax.byteAt text (position + place)
      position + place < text.size && Pdf.Syntax.byteAt low place ≤ byte && byte ≤ Pdf.Syntax.byteAt high place
    let alike := ((List.range low.size).takeWhile isAlike).length
    let likeness := 1 + (if alike == low.size then 4 else alike)
    if likeness > known || (likeness == known && low.size < size) then (likeness, low.size) else (known, size)
  size

/-- The font that a code leads to, and what it selects there if it has a character. Later ranges go before earlier ones. -/
def select (map : CodeMap) (size code : Nat) : Nat × Option Target :=
  let holds (range : CodeRange) : Bool := range.size == size && range.first ≤ code && code ≤ range.last
  match map.ranges.findRev? holds with
  | some { font, target := .number number, first, .. } => (font, some (.number (number + (code - first))))
  | some { font, target, .. } => (font, some target)
  | none => (map.standIns.findRev? holds).elim (0, none) fun range => (range.font, some range.target)

end CodeMap

end Ps
