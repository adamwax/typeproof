import Font.OpenType.Match

/-! Moving glyphs, as the table `GPOS` has it. -/

namespace Font.OpenType

open Pdf (word16 signed16)

/-- How a table lays out the values that move a glyph: one bit for each kind that it has. The upper bits stand for
values that depend on the resolution, which don't matter here. -/
abbrev ValueFormat := UInt8

namespace ValueFormat

private def has (format : ValueFormat) (bit : UInt8) : Bool := (format >>> bit) &&& 1 == 1

/-- How many values there are in a record. -/
def count (format : ValueFormat) : Nat :=
  (List.range 8).foldl (init := 0) fun count bit => if format.has bit.toUInt8 then count + 1 else count

/-- Moves a glyph as the record at `position` says. -/
def apply (format : ValueFormat) (data : ByteArray) (position : Nat) (isHorizontal : Bool) (place : Position) : Position :=
  let value (bit : UInt8) : Int32 :=
    if format.has bit then
      let before := (List.range bit.toNat).foldl (init := 0) fun count bit => if format.has bit.toUInt8 then count + 1 else count
      .ofInt (signed16 data (position + 2 * before))
    else 0
  let place := { place with xOffset := place.xOffset + value 0, yOffset := place.yOffset + value 1 }
  if isHorizontal then { place with xAdvance := place.xAdvance + value 2 }
  -- Down is positive in the table, but not for the pen.
  else { place with yAdvance := place.yAdvance - value 3 }

end ValueFormat

/-- A point of a glyph at which another one is attached. -/
private def anchor (data : ByteArray) (position : Nat) : Int32 × Int32 :=
  let format := word16 data position
  if 1 ≤ format && format ≤ 3 then (.ofInt (signed16 data (position + 2)), .ofInt (signed16 data (position + 4))) else (0, 0)

namespace Buffer

/-- Turns the links from one glyph to the next around, so that the last one hangs on the first. `parent` is the glyph
that the first is about to hang on. -/
private def turnChain (isHorizontal : Bool) (parent : Nat) (buffer : Buffer) (i : Nat) : (steps : Nat) → Buffer
  | 0 => buffer
  | steps + 1 =>
    let place := buffer.positions[i]!
    if place.chain == 0 || !place.isCursive then buffer
    else
      let buffer := buffer.modifyPosition i ({ · with chain := 0 })
      let next := (Int.ofNat i + place.chain.toInt).toNat
      if next == parent then buffer
      else
        (turnChain isHorizontal parent buffer next steps).modifyPosition next fun other =>
          let other := { other with chain := -place.chain, isCursive := true }
          if isHorizontal then { other with yOffset := -place.yOffset } else { other with xOffset := -place.xOffset }

/-- Whether a mark can be put on a glyph. If the font has replaced one glyph by several, that's only so for the first
of them, or for the first after a mark. -/
private def carriesMarks (buffer : Buffer) (i : Nat) : Bool :=
  let glyph := buffer.at_ i
  !glyph.hasProps GlyphProps.multiplied || glyph.ligaturePart == 0 || i == 0 ||
    let previous := buffer.at_ (i - 1)
    previous.isMark || !previous.hasProps GlyphProps.multiplied || glyph.ligatureId != previous.ligatureId
      || glyph.ligaturePart != previous.ligaturePart + 1

end Buffer

namespace Context

variable (context : Context)

/-- Finds the last glyph before the next one that's no mark, among those that can carry marks. -/
private def findBase (carriesMarks : Buffer → Nat → Bool) : Shaping (Option Nat) := do
  let buffer ← get
  let matcher := { context.input with props := LookupFlag.ignoreMarks }
  let (known, start) := if buffer.lastBaseUntil > buffer.next then (none, 0) else (buffer.lastBase, buffer.lastBaseUntil)
  let isBase (i : Nat) : Bool :=
    match matcher.meet context.definitions 0 (fun _ isPassable => !isPassable) (buffer.at_ i) with
    | .found => carriesMarks buffer i
    | _ => false
  let rec find : Nat → Option Nat
    | 0 => none
    | i + 1 => if start ≤ i then if isBase i then some i else find i else none
  let base := find buffer.next <|> known
  set { buffer with lastBase := base, lastBaseUntil := buffer.next }
  return base

/-- Puts the next glyph on another one. The table of marks says which kind the mark is, and the row of `anchors` where
the glyph has marks of that kind. -/
private def attach (marks mark anchors row kinds base : Nat) : Shaping Bool := do
  let data := context.table.data
  let record := marks + 2 + 4 * mark
  let (kind, own) := if mark < word16 data marks then (word16 data record, follow data marks (record + 2)) else (0, data.size)
  if row ≥ word16 data anchors || kind ≥ kinds then return false
  let field := anchors + 2 + 2 * (row * kinds + kind)
  if word16 data field == 0 then return false
  let (x, y) := anchor data (follow data anchors field)
  let (ownX, ownY) := anchor data own
  modify fun buffer =>
    (buffer.modifyPosition buffer.next ({ · with
      xOffset := x - ownX, yOffset := y - ownY, chain := .ofInt (base - buffer.next : Int), isCursive := false })).advance
  return true

/-- Joins the next glyph to the one before it. -/
private def join (subtable : Subtable) (index : Nat) : Shaping Bool := do
  let data := context.table.data
  let position := subtable.position
  let point (index side : Nat) : Nat :=
    if index < word16 data (position + 4) then follow data position (position + 6 + 4 * index + 2 * side) else data.size
  let entry := point index 0
  if entry ≥ data.size then return false
  let buffer ← get
  let some previous := context.input.back context.definitions buffer (fun _ isPassable => !isPassable) buffer.next
    | return false
  let some other := coverage? data subtable.coverage (buffer.at_ previous).id | return false
  let exit := point other 1
  if exit ≥ data.size then return false
  let (entryX, entryY) := anchor data entry
  let (exitX, exitY) := anchor data exit
  let current := buffer.next
  let direction := buffer.direction
  let atPrevious (change : Position → Position) : Shaping Unit := modify (·.modifyPosition previous change)
  let atCurrent (change : Position → Position) : Shaping Unit := modify (·.modifyPosition current change)
  match direction with
  | .leftToRight =>
    atPrevious fun place => { place with xAdvance := exitX + place.xOffset }
    atCurrent fun place =>
      let shift := entryX + place.xOffset
      { place with xAdvance := place.xAdvance - shift, xOffset := place.xOffset - shift }
  | .rightToLeft =>
    atPrevious fun place =>
      let shift := exitX + place.xOffset
      { place with xAdvance := place.xAdvance - shift, xOffset := place.xOffset - shift }
    atCurrent fun place => { place with xAdvance := entryX + place.xOffset }
  | .topToBottom =>
    atPrevious fun place => { place with yAdvance := exitY + place.yOffset }
    atCurrent fun place =>
      let shift := entryY + place.yOffset
      { place with yAdvance := place.yAdvance - shift, yOffset := place.yOffset - shift }
  | .bottomToTop =>
    atPrevious fun place =>
      let shift := exitY + place.yOffset
      { place with yAdvance := place.yAdvance - shift, yOffset := place.yOffset - shift }
    atCurrent fun place => { place with yAdvance := entryY }
  -- One glyph hangs on the other. The one that others hang on directly or indirectly keeps its height.
  let hangsPrevious := context.input.props &&& LookupFlag.rightToLeft != 0
  let (child, parent) := if hangsPrevious then (previous, current) else (current, previous)
  let (x, y) := if hangsPrevious then (entryX - exitX, entryY - exitY) else (exitX - entryX, exitY - entryY)
  let chain : Int32 := .ofInt (parent - child : Int)
  let isHorizontal := direction.isHorizontal
  modify fun buffer =>
    let buffer := (buffer.turnChain isHorizontal parent child buffer.positions.size).modifyPosition child fun place =>
      let place := { place with chain, isCursive := true }
      if isHorizontal then { place with yOffset := y } else { place with xOffset := x }
    let buffer := if buffer.positions[parent]!.chain != -chain then buffer else buffer.modifyPosition parent fun place =>
      let place := { place with chain := 0 }
      if isHorizontal then { place with yOffset := 0 } else { place with xOffset := 0 }
    buffer.advance
  return true

/-- Applies a part of a lookup to the next glyph, whose place in the list of glyphs that it's about is `index`. -/
def position (subtable : Subtable) (index : Nat) : Shaping Bool := do
  let { action, position, format, .. } := subtable
  let data := context.table.data
  let formatAt (position : Nat) : ValueFormat := (word16 data position).toUInt8
  let buffer ← get
  let isHorizontal := buffer.direction.isHorizontal
  match action with
  | .adjust =>
    let values := formatAt (position + 4)
    if format == 2 && index ≥ word16 data (position + 6) then return false
    let record := if format == 1 then position + 6 else position + 8 + 2 * values.count * index
    modify fun buffer => (buffer.modifyPosition buffer.next (values.apply data record isHorizontal)).advance
    return true
  | .pair =>
    let some other := context.input.forward context.definitions buffer (fun _ isPassable => !isPassable) (buffer.next + 1)
      | return false
    let values := (formatAt (position + 4), formatAt (position + 6))
    let counts := (values.1.count, values.2.count)
    let id := (buffer.at_ other).id
    let record? : Option Nat :=
      if format == 1 then
        let set := followNth data position (position + 8) index
        let record (i : Nat) : Nat := set + 2 + i * 2 * (1 + counts.1 + counts.2)
        (search? (word16 data set) fun i =>
          let listed := word16 data (record i)
          locate id.toNat listed listed).map (record · + 2)
      else
        let first := classOf data (follow data position (position + 8)) buffer.current.id
        let second := classOf data (follow data position (position + 10)) id
        let width := word16 data (position + 14)
        if first < word16 data (position + 12) && second < width then
          some (position + 16 + 2 * (counts.1 + counts.2) * (first * width + second))
        else none
    let some record := record? | return false
    modify fun buffer =>
      let buffer := buffer.modifyPosition buffer.next (values.1.apply data record isHorizontal)
      let buffer := buffer.modifyPosition other (values.2.apply data (record + 2 * counts.1) isHorizontal)
      buffer.moveTo (if counts.2 == 0 then other else other + 1)
    return true
  | .cursive => context.join subtable index
  | .markToBase =>
    let bases := follow data position (position + 4)
    let some base ← context.findBase fun buffer i => buffer.carriesMarks i || (coverage? data bases (buffer.at_ i).id).isSome
      | return false
    let some row := coverage? data bases (buffer.at_ base).id | return false
    context.attach (follow data position (position + 8)) index (follow data position (position + 10)) row
      (word16 data (position + 6)) base
  | .markToLigature =>
    let some base ← context.findBase fun _ _ => true | return false
    let ligature := buffer.at_ base
    let some place := coverage? data (follow data position (position + 4)) ligature.id | return false
    let parts := followNth data (follow data position (position + 10)) (follow data position (position + 10)) place
    let count := word16 data parts
    if count == 0 then return false
    let mark := buffer.current
    let isOnPart := ligature.ligatureId != 0 && ligature.ligatureId == mark.ligatureId && mark.ligaturePart != 0
    let part := if isOnPart then min count mark.ligaturePart.toNat - 1 else count - 1
    context.attach (follow data position (position + 8)) index parts part (word16 data (position + 6)) base
  | .markToMark =>
    let matcher := { context.input with props := context.input.props &&& ~~~LookupFlag.ignored }
    let some previous := matcher.back context.definitions buffer (fun _ isPassable => !isPassable) buffer.next
      | return false
    let (mark, other) := (buffer.current, buffer.at_ previous)
    let areTogether :=
      if mark.ligatureId == other.ligatureId then mark.ligatureId == 0 || mark.ligaturePart == other.ligaturePart
      -- One of the marks may itself be a ligature.
      else mark.ligatureId != 0 && mark.ligaturePart == 0 || other.ligatureId != 0 && other.ligaturePart == 0
    unless other.isMark && areTogether do return false
    let some row := coverage? data (follow data position (position + 4)) other.id | return false
    context.attach (follow data position (position + 8)) index (follow data position (position + 10)) row
      (word16 data (position + 6)) previous
  | _ => return false

end Context

namespace Buffer

/-- Adds up the offsets along the links from a glyph to the one that it's attached to. -/
private def settle (buffer : Buffer) (i : Nat) : (steps : Nat) → Buffer
  | 0 => buffer.modifyPosition i ({ · with chain := 0 })
  | steps + 1 =>
    let place := buffer.positions[i]!
    let buffer := buffer.modifyPosition i ({ · with chain := 0 })
    let base := Int.ofNat i + place.chain.toInt
    if place.chain == 0 || base < 0 || base ≥ buffer.positions.size then buffer
    else
      let base := base.toNat
      let buffer := buffer.settle base steps
      let other := buffer.positions[base]!
      if place.isCursive then
        buffer.modifyPosition i fun place =>
          if buffer.direction.isHorizontal then { place with yOffset := place.yOffset + other.yOffset }
          else { place with xOffset := place.xOffset + other.xOffset }
      else
        let isForward := !buffer.direction.isBackward
        let (first, last) := (min i base, max i base)
        let passed := if isForward then buffer.positions.extract first last else buffer.positions.extract (first + 1) (last + 1)
        let (x, y) := passed.foldl (init := (0, 0)) fun (x, y) place => (x + place.xAdvance, y + place.yAdvance)
        let (x, y) := if isForward == (base < i) then (-x, -y) else (x, y)
        buffer.modifyPosition i fun place => { place with
          xOffset := place.xOffset + other.xOffset + x, yOffset := place.yOffset + other.yOffset + y }

/-- Moves the glyphs that are attached to others along with these. -/
def settleAttachments (buffer : Buffer) : Buffer :=
  if buffer.positions.all (·.chain == 0) then buffer
  else
    let count := buffer.positions.size
    count.fold (init := buffer) fun i _ buffer =>
      buffer.settle (if buffer.direction.isBackward then count - 1 - i else i) 64

end Buffer

end Font.OpenType
