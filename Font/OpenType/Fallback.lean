import Font.OpenType.Buffer
import Font.OpenType.Face

/-! Placing glyphs for fonts whose table `GPOS` doesn't say where they go. -/

namespace Font.OpenType

namespace Buffer

/-- Gives spaces that the font doesn't have their usual widths. -/
def widenSpaces (face : Face) (buffer : Buffer) : Buffer :=
  let isHorizontal := buffer.direction.isHorizontal
  let em : Int32 := .ofNat face.unitsPerEm
  let advance (glyph : GlyphId) : Int32 := if isHorizontal then face.advance glyph else -face.downAdvance glyph
  /- A part of an `em`, or the width of the first of some characters that the font has. -/
  let part (count : Int32) : Int32 := (if isHorizontal then em + count / 2 else -(em + count / 2)) / count
  let like (chars : List UInt32) (width : Int32) : Int32 := ((chars.find? face.has).map (advance <| face.glyph ·)).getD width
  let change (char : UInt32) (width : Int32) : Int32 :=
    match char with
    | 0x2001 | 0x2003 | 0x3000 => part 1
    | 0x2000 | 0x2002 => part 2
    | 0x2004 => part 3
    | 0x2005 => part 4
    | 0x2009 => part 5
    | 0x2006 => part 6
    | 0x200A => part 16
    | 0x205F => (if isHorizontal then em * 4 else -em * 4) / 18
    | 0x2007 => like ((List.range 10).map (0x30 + ·.toUInt32)) width
    | 0x2008 => like [0x2E, 0x2C] width
    | 0x202F => width / 2
    | _ => width
  buffer.glyphs.size.fold (init := buffer) fun i _ buffer =>
    let glyph := buffer.at_ i
    if !glyph.has CharFlag.lostSpace || glyph.hasProps GlyphProps.ligated then buffer
    else buffer.modifyPosition i fun place =>
      if isHorizontal then { place with xAdvance := change glyph.char place.xAdvance }
      else { place with yAdvance := change glyph.char place.yAdvance }

end Buffer

/-- Gives a mark the class of the place where it looks right, from the classes that only put marks in order. -/
def Glyph.withPlace (glyph : Glyph) : Glyph :=
  if glyph.category != .mn then glyph else { glyph with combining := place }
where
  below : UInt8 := 220
  belowRight : UInt8 := 222
  aboveLeft : UInt8 := 228
  above : UInt8 := 230
  aboveRight : UInt8 := 232
  place : UInt8 :=
    match glyph.combining with
    | 0 =>
      match glyph.char with
      | 0x0E31 | 0x0E34 | 0x0E35 | 0x0E36 | 0x0E37 | 0x0E47 | 0x0E4C | 0x0E4D | 0x0E4E => aboveRight
      | 0x0EB1 | 0x0EB4 | 0x0EB5 | 0x0EB6 | 0x0EB7 | 0x0EBB | 0x0ECC | 0x0ECD => above
      | 0x0EBC => below
      | _ => 0
    | 3 => belowRight
    | 10 | 107 => aboveRight
    | 11 | 14 => aboveLeft
    | 13 => 214
    | 30 | 33 | 118 | 129 | 131 => below
    | combining =>
      if glyph.char == 0x0E3A then belowRight
      else if 15 ≤ combining && combining ≤ 25 then below
      else if 26 ≤ combining && combining ≤ 36 || combining == 122 || combining == 132 then above
      else combining

namespace Buffer

/-- Takes the width from marks. If `areMoved`, they stay where they would be drawn with it. -/
def dropWidths (areMoved : Bool) (isMark : Glyph → Bool) (start stop : Nat) (buffer : Buffer) : Buffer :=
  (stop - start).fold (init := buffer) fun i _ buffer =>
    if !isMark (buffer.at_ (start + i)) then buffer
    else buffer.modifyPosition (start + i) fun place =>
      let place := if areMoved then
          { place with xOffset := place.xOffset - place.xAdvance, yOffset := place.yOffset - place.yAdvance }
        else place
      { place with xAdvance := 0, yAdvance := 0 }

/-- Says how far a mark moves to be next to a box, and makes the box larger by the mark. -/
private def putNextTo (box : Box) (mark : Box) (combining : UInt8) (gap : Int32) (direction : Direction) :
    Int32 × Int32 × Box :=
  let middle := box.left + (box.width - mark.width) / 2 - mark.left
  let x := match combining with
    -- These marks stand over two letters.
    | 233 | 234 =>
      match direction with
      | .leftToRight => box.right - mark.width / 2 - mark.left
      | .rightToLeft => box.left - mark.width / 2 - mark.left
      | _ => middle
    | 200 | 218 | 228 => box.left - mark.left
    | 216 | 222 | 232 => box.right - mark.right
    | _ => middle
  let below (box : Box) : Int32 × Int32 × Box :=
    let y := box.bottom - mark.top
    -- It never moves up.
    let (y, box) := if (gap > 0) == (y > 0) then (0, { box with bottom := box.bottom - y }) else (y, box)
    (x, y, { box with bottom := box.bottom - mark.height })
  let above (box : Box) : Int32 × Int32 × Box :=
    let y := box.top - mark.bottom
    let correction := if (gap > 0) != (y > 0) then -y / 2 else 0
    (x, y + correction, { box with top := box.top + correction + mark.height })
  match combining with
  | 200 | 202 => below box
  | 218 | 220 | 222 | 233 => below { box with bottom := box.bottom - gap }
  | 214 | 216 => above box
  | 228 | 230 | 232 | 234 => above { box with top := box.top + gap }
  | _ => (x, 0, box)

/-- Puts the marks after a letter next to it, or if it's a ligature, to its parts. -/
private def placeAround (face : Face) (isLeftToRight areMoved : Bool) (base stop : Nat) (buffer : Buffer) : Buffer := Id.run do
  let glyph := buffer.at_ base
  let some box := face.box? glyph.id
    | return buffer.dropWidths areMoved (·.category == .mn) (base + 1) stop
  let place := buffer.positions[base]!
  -- The width is that of the glyph with the space around it, which works out better.
  let box := { box with left := 0, right := face.advance glyph.id, top := box.top + place.yOffset, bottom := box.bottom + place.yOffset }
  let isForward := !buffer.direction.isBackward
  let mut x := if isForward then -place.xAdvance else 0
  let mut y := if isForward then -place.yAdvance else 0
  let parts : Int32 := .ofNat glyph.partCount.toNat
  let mut buffer := buffer
  let mut part : Int32 := -1
  let mut around := box
  let mut combining : UInt8 := 255
  let mut whole := box
  for i in [base + 1:stop] do
    let mark := buffer.at_ i
    if mark.combining == 0 then
      let place := buffer.positions[i]!
      if isForward then
        x := x - place.xAdvance
        y := y - place.yAdvance
      else
        x := x + place.xAdvance
        y := y + place.yAdvance
      continue
    if parts > 1 then
      let own : Int32 := .ofNat mark.ligaturePart.toNat - 1
      let own := if glyph.ligatureId == 0 || glyph.ligatureId != mark.ligatureId || own ≥ parts then parts - 1 else own
      if own != part then
        part := own
        combining := 255
        let before := if isLeftToRight then own else parts - 1 - own
        let left := box.left + before * box.width / parts
        around := { box with left, right := left + box.width / parts }
    if mark.combining != combining then
      combining := mark.combining
      whole := around
    let place := buffer.positions[i]!
    let (shiftX, shiftY, larger) := match face.box? mark.id with
      | some own => putNextTo whole own combining (.ofNat face.unitsPerEm / 16) buffer.direction
      | none => (place.xOffset, place.yOffset, whole)
    whole := larger
    let moved := { place with xAdvance := 0, yAdvance := 0, xOffset := x + shiftX, yOffset := y + shiftY }
    buffer := buffer.modifyPosition i fun _ => moved
  return buffer

/-- Puts marks where they look right. -/
def placeMarks (face : Face) (isLeftToRight areMoved : Bool) (buffer : Buffer) : Buffer :=
  let isPassed (glyph : Glyph) : Bool := glyph.isUnicodeMark || glyph.has CharFlag.hidden || glyph.isIgnorable
  buffer.forGroups (fun _ glyph => isPassed glyph) fun start stop buffer =>
    match (List.range' start (stop - start)).find? fun i => !(buffer.at_ i).isUnicodeMark with
    | some base => if base + 1 < stop then buffer.placeAround face isLeftToRight areMoved base stop else buffer
    | none => buffer

end Buffer

end Font.OpenType
