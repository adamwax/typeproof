import Collab.Colour

namespace Web

open Collab

/-- A colour for the interface, as `0xRRGGBB`. -/
abbrev Ink := Nat

/-- The colours of one theme. Text colours are read on `sheet`, and most of them on `chrome` too. -/
structure Palette where
  /-- Behind the panels, and around the pages of the PDF. -/
  desk : Ink
  /-- Bars and side panels. -/
  chrome : Ink
  /-- What is written on: the editor, fields, and menus. -/
  sheet : Ink
  /-- Under the pointer, and the chosen item of a list. -/
  touched : Ink
  line : Ink
  ink : Ink
  muted : Ink
  /-- The one bright colour: the caret, the compile button, and the current item. -/
  brass : Ink
  onBrass : Ink
  /-- Brass dark or light enough to read as text. -/
  brassText : Ink
  selection : Ink
  match_ : Ink
  /-- Behind words that somebody has commented on, and the line that goes with it. -/
  tint : Ink
  tintLine : Ink
  currentLine : Ink
  /-- Behind words that are gone since an earlier version, and behind whole lines of them. -/
  gone : Ink
  goneLine : Ink
  /-- The same for what was added. -/
  added : Ink
  addedLine : Ink
  error : Ink
  warning : Ink
  success : Ink
  command : Ink
  keyword : Ink
  math : Ink
  reference : Ink
  symbol : Ink
  comment : Ink
  verbatim : Ink

namespace Palette

def light : Palette where
  desk := 0xE4E7EB
  chrome := 0xF3F5F7
  sheet := 0xFFFFFF
  touched := 0xE6EAEF
  line := 0xD3D9E0
  ink := 0x1B2430
  muted := 0x566273
  brass := 0x965F00
  onBrass := 0xFFFFFF
  brassText := 0x855400
  selection := 0xF7E2B4
  match_ := 0xDCE8F8
  tint := 0xE9E2F8
  tintLine := 0x7A5BC0
  currentLine := 0xF5F7F9
  gone := 0xF9D3CE
  goneLine := 0xFDEFED
  added := 0xC4EAD1
  addedLine := 0xEAF7EF
  error := 0xB3261E
  warning := 0x8A5300
  success := 0x1E6B45
  command := 0x1F4E8F
  keyword := 0x7D2A5F
  math := 0x0B6462
  reference := 0x855400
  symbol := 0xA3420C
  comment := 0x647083
  verbatim := 0x4A5666

def dark : Palette where
  desk := 0x101318
  chrome := 0x1B2027
  sheet := 0x15191F
  touched := 0x2A313B
  line := 0x2F3742
  ink := 0xDDE3EA
  muted := 0x97A2B1
  brass := 0xE3AE45
  onBrass := 0x1A1408
  brassText := 0xE8B85A
  selection := 0x54431C
  match_ := 0x27405F
  tint := 0x2F2745
  tintLine := 0xA88CE8
  currentLine := 0x1B2027
  gone := 0x562729
  goneLine := 0x2B1B1E
  added := 0x1C4731
  addedLine := 0x16271F
  error := 0xFF8A80
  warning := 0xE8B85A
  success := 0x7CCB9F
  command := 0x8FB8F5
  keyword := 0xE6A6CC
  math := 0x79CFC6
  reference := 0xE8B85A
  symbol := 0xF3A277
  comment := 0x8893A3
  verbatim := 0xB5BFCB

/-- The custom properties that carry a theme to the stylesheet. -/
def properties (palette : Palette) : List (String × Ink) := [
  ("desk", palette.desk), ("chrome", palette.chrome), ("sheet", palette.sheet),
  ("touched", palette.touched), ("line", palette.line), ("ink", palette.ink),
  ("muted", palette.muted), ("brass", palette.brass), ("on-brass", palette.onBrass),
  ("brass-text", palette.brassText), ("selection", palette.selection), ("match", palette.match_),
  ("tint", palette.tint), ("tint-line", palette.tintLine),
  ("current-line", palette.currentLine), ("gone", palette.gone), ("gone-line", palette.goneLine),
  ("added", palette.added), ("added-line", palette.addedLine), ("error", palette.error),
  ("warning", palette.warning),
  ("success", palette.success), ("command", palette.command), ("keyword", palette.keyword),
  ("math", palette.math), ("reference", palette.reference), ("symbol", palette.symbol),
  ("comment", palette.comment), ("verbatim", palette.verbatim)]

def hexDigits (value digits : Nat) : String :=
  String.ofList ((List.range digits).reverse.map fun place => Nat.digitChar (value / 16 ^ place % 16))

def declarations (palette : Palette) : String :=
  String.join (palette.properties.map fun (name, ink) => s!"--{name}: #{hexDigits ink 6}; ")

/-- Colours that tell people apart. They read against white labels and both sheets. -/
def people : Vector Ink colourCount :=
  #v[0xC24141, 0x2A6FC9, 0x23805A, 0x8450C4, 0xB8468C, 0x127C8C, 0x64720F, 0xA9512A]

private def written (colour : Nat) : String := s!"#{hexDigits (people.toArray.getD colour 0) 6}"

/-- The custom property with the colour of a member of the project. Names can have dots, which CSS does not take as they are, but no
capital letters. -/
private def propertyOf (user : UserId) : String :=
  "--of-" ++ user.map fun c => if c == '.' then 'D' else c

/-- Says for everything in an element which colour somebody has in this project. -/
def give (user : UserId) (colour : Nat) : String × String := (propertyOf user, written colour)

/-- The colour of somebody, wherever they are named: the one that `give` says, or their first one if they are not in the project any
more. -/
def person (user : UserId) : String := s!"var({propertyOf user}, {written (firstColour user)})"

end Palette

end Web
