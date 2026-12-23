import Font.OpenType.Face
import Font.OpenType.Match
import Font.OpenType.StateTable

/-!
# Kerning

The table `kern` moves glyphs in fonts that have no `GPOS` for it. Apple's `kerx` does the same with more kinds of parts, and `trak`
puts space after every letter.
-/

namespace Font.OpenType

open Pdf (word16 word32 signed16)
open Pdf.Syntax (byteAt)

/-- A part of `kern` or `kerx`. -/
structure Kerning.Part where
  /-- Where it starts, and where its header ends. -/
  position : Nat
  body : Nat
  /-- Where the last value can be that it takes from the table. -/
  stop : Nat
  /-- Whether it's from `kerx`, where numbers have more bytes. -/
  isWide : Bool
  format : Nat
  /-- How many values it has for each case, of which the first is for the default shape of a variable font. If there's only one, this
  is 0. -/
  variants : Nat
  /-- Whether it's only for other shapes of a variable font. -/
  isForOthers : Bool
  isHorizontal : Bool
  /-- Whether it moves glyphs up and down in a line, or to the sides in a column. -/
  isAcross : Bool
  /-- Whether it goes from the last glyph to the first. -/
  isBackward : Bool
deriving Inhabited

/-- The table `kern` or `kerx`. -/
structure Kerning where
  data : ByteArray := .empty
  parts : Array Kerning.Part := #[]
deriving Inhabited

namespace Kerning

/-- Reads `kerx` if `isWide`, or else `kern`. -/
def read? (face : Face) (isWide : Bool) : Option Kerning := do
  let (start, stop) ← face.table? (tag (if isWide then "kerx" else "kern"))
  let data := face.data.extract start stop
  let version := word16 data 0
  guard (if isWide then 2 ≤ version else version ≤ 1 && word32 data 0 != 0)
  -- Apple's kind of the older table has longer headers than Microsoft's.
  let isApple := version != 0
  let header := if isWide then 12 else if isApple then 8 else 6
  let count := if isApple then word32 data 4 else word16 data 2
  let mut position := if isApple then 8 else 4
  let mut parts := #[]
  for i in [0:count] do
    if position + header > data.size then break
    let byte (i : Nat) : Nat := (byteAt data (position + i)).toNat
    let has (bit : Nat) : Bool := byte (if isApple then 4 else 5) &&& bit != 0
    let length := if isApple then word32 data position else word16 data (position + 2)
    parts := parts.push {
      position, body := position + header, isWide
      -- In some fonts, the last part is too long for the field that says so.
      stop := if i + 1 == count then data.size else min (position + length) data.size
      format := byte (if isWide then 7 else if isApple then 5 else 4)
      variants := if isWide then word32 data (position + 8) else 0
      isForOthers := isApple && !isWide && has 0x20
      isHorizontal := if isApple then !has 0x80 else has 1
      isAcross := has (if isApple then 0x40 else 4)
      isBackward := isWide && has 0x10 }
    if length < header then break
    position := position + length
  return { data, parts }

/-- Whether some part of the table is a machine. -/
def hasMachine (kerning : Kerning) : Bool := kerning.parts.any (·.format == 1)

/-- Whether some part of the table moves glyphs across the line. -/
def goesAcross (kerning : Kerning) : Bool := kerning.parts.any (·.isAcross)

namespace Part

variable (part : Part) (data : ByteArray) (face : Face)

/-- Reads one of the numbers after the header. -/
private def number (i : Nat) : Nat :=
  if part.isWide then word32 data (part.body + 4 * i) else word16 data (part.body + 2 * i)

/-- The number of so many bytes at `position`, or 0 if the part doesn't go on that far. -/
private def signed (position : Nat) (size : Nat := 2) : Int :=
  if position + size > part.stop then 0
  else if size == 2 then signed16 data position
  else
    let value := word32 data position
    if value < 0x80000000 then value else (value : Int) - 0x100000000

/-- A value, or if there are variants, the first of those. They are in a list at `variants`, and `value` says where. -/
private def value (variants : Nat) (value : Int) : Int32 :=
  .ofInt <| if part.variants == 0 then value
    else if value < 0 || variants + value.toNat + 2 * part.variants > part.stop then 0
    else signed16 data (variants + value.toNat)

/-- The position of a pair in a part that lists them. -/
private def pair (i : Nat) : Nat := part.body + (if part.isWide then 16 else 8) + 6 * i

/-- What a list has for a glyph. The `i`th number after the header says where the list is, and its values take `size` bytes. -/
private def listed? (i size : Nat) (glyph : GlyphId) : Option Nat :=
  let list := part.position + part.number data i
  if !part.isWide then (oldValueAt? data list size glyph).map (word16 data)
  else if word16 data list != 10 then (valueAt? data list size face.glyphCount glyph).map (if size == 4 then word32 data else word16 data)
  else
    -- This kind of list says itself how many bytes a value takes.
    let size := word16 data (list + 2)
    let first := word16 data (list + 4)
    let i := glyph.toNat - first
    if first ≤ glyph.toNat && i < word16 data (list + 6) then
      some <| (List.range size).foldl (init := 0) fun value k => value * 256 + (byteAt data (list + 8 + size * i + k)).toNat
    else none

/-- How many bytes a value takes in a part of format 6. -/
private def valueSize : Nat := if part.number data 0 &&& 1 != 0 then 4 else 2

/-- Whether there can be pairs that start with a glyph. -/
private def startsPair (glyph : GlyphId) : Bool :=
  match part.format with
  | 0 => (search? (part.number data 0) fun i =>
    let first := word16 data (part.pair i)
    locate glyph.toNat first first).isSome
  | 2 => (part.listed? data face 1 2 glyph).isSome
  | 3 => glyph.toNat < face.glyphCount
  | 6 => (part.listed? data face 2 (part.valueSize data) glyph).isSome
  | _ => false

/-- How much farther two glyphs that follow each other are to be apart. -/
private def between (left right : GlyphId) : Int32 :=
  let { position, body, isWide, format, .. } := part
  Option.getD (dflt := 0) <| match format with
  | 0 => do
    let i ← search? (part.number data 0) fun i =>
      let pair := word32 data (part.pair i)
      locate (left.toNat * 65536 + right.toNat) pair pair
    return part.value data position (signed16 data (part.pair i + 4))
  | 2 => do
    -- The first number says how long a row is, which the classes of the glyphs account for already.
    let place := (← part.listed? data face 1 2 left) + (← part.listed? data face 2 2 right)
    let values := part.number data 3
    guard (isWide || values ≤ place)
    return part.value data position (part.signed data (position + if isWide then values + 2 * place else place))
  | 3 => do
    let count := word16 data body
    let byte (i : Nat) : Nat := (byteAt data (body + i)).toNat
    let (values, leftClasses, rightClasses) := (byte 2, byte 3, byte 4)
    let classes := 6 + 2 * values
    let classOf (list : Nat) (glyph : GlyphId) : Nat := if glyph.toNat < count then byte (list + glyph.toNat) else 0
    let (first, second) := (classOf classes left, classOf (classes + count) right)
    guard (first < leftClasses && second < rightClasses)
    let i := byte (classes + 2 * count + first * rightClasses + second)
    return if i < values then .ofInt (signed16 data (body + 6 + 2 * i)) else 0
  | 6 => do
    let size := part.valueSize data
    let place := (← part.listed? data face 2 size left) + (← part.listed? data face 3 size right)
    return part.value data (position + part.number data 5) (part.signed data (position + part.number data 4 + size * place) size)
  | _ => none

/-- Moves the glyphs of pairs. -/
private def movePairs (mask : UInt32) (buffer : Buffer) : Buffer :=
  let matcher : Matcher := {
    props := LookupFlag.ignoreMarks, mask, passesNonJoiners := true, passesJoiners := true, passesHidden := true
    staysInSyllable := false }
  let isHorizontal := buffer.direction.isHorizontal
  let rec go (i : Nat) (buffer : Buffer) : (steps : Nat) → Buffer
    | 0 => buffer
    | steps + 1 =>
      if i ≥ buffer.glyphs.size then buffer
      else if (buffer.at_ i).mask &&& mask == 0 then go (i + 1) buffer steps
      else match matcher.forward face.definitions buffer (fun _ isPassable => !isPassable) (i + 1) with
        | none => go (i + 1) buffer steps
        | some j =>
          let whole := part.between data face (buffer.at_ i).id (buffer.at_ j).id
          -- Half of it goes to either side.
          let first := whole >>> 1
          let second := whole - first
          let buffer :=
            if whole == 0 then buffer
            else if part.isAcross then buffer.modifyPosition j fun place =>
              if isHorizontal then { place with yOffset := whole } else { place with xOffset := whole }
            else
              let buffer := buffer.modifyPosition i fun place =>
                if isHorizontal then { place with xAdvance := place.xAdvance + first }
                else { place with yAdvance := place.yAdvance + first }
              buffer.modifyPosition j fun place =>
                if isHorizontal then { place with xAdvance := place.xAdvance + second, xOffset := place.xOffset + second }
                else { place with yAdvance := place.yAdvance + second, yOffset := place.yOffset + second }
          go j buffer steps
  go 0 buffer buffer.glyphs.size

private def machine : StateTable := .ofTable data part.isWide part.body face.glyphCount (if part.isWide then 6 else 4)

/-- Whether an entry of the part's machine moves glyphs. -/
private def acts (entry : Nat) : Bool :=
  let table := part.machine data face
  if part.isWide then table.argument entry 0 != 0xFFFF else table.has entry 0x3FFF

/-- Whether the part has something to do with a text. -/
private def concerns (buffer : Buffer) : Bool :=
  if [1, 4].contains part.format then (part.machine data face).concerns (part.acts data face) (buffer.glyphs.map (·.id))
  else buffer.glyphs.any fun glyph => part.startsPair data face glyph.id

/-- Moves glyphs that the machine remembers, up to eight at once. -/
private def moveInContext (mask : UInt32) (buffer : Buffer) : Buffer :=
  let table := part.machine data face
  let isHorizontal := buffer.direction.isHorizontal
  let width := 2 * max part.variants 1
  let rec follow (action : Nat) (places : Array Nat) (buffer : Buffer) : (left : Nat) → Array Nat × Buffer
    | 0 => (#[], buffer)
    | left + 1 =>
      let place := places[left]!
      let next := action + width
      if place ≥ buffer.glyphs.size then follow next places buffer left
      else
        let value := signed16 data action
        let isLast := value % 2 != 0
        let value : Int32 := .ofInt (value - value % 2)
        let buffer := buffer.modifyPosition place fun position =>
          if part.isAcross then
            if value == -0x8000 then
              let position := { position with chain := 0, isCursive := false }
              if isHorizontal then { position with yOffset := 0 } else { position with xOffset := 0 }
            else if position.chain == 0 then position
            else if isHorizontal then { position with yOffset := position.yOffset + value }
            else { position with xOffset := position.xOffset + value }
          else if (buffer.at_ place).mask &&& mask == 0 then position
          else if isHorizontal then { position with xAdvance := position.xAdvance + value, xOffset := position.xOffset + value }
          else { position with yAdvance := position.yAdvance + value, yOffset := position.yOffset + value }
        if isLast then (places.extract 0 left, buffer) else follow next places buffer left
  buffer |> table.run true (#[] : Array Nat) fun entry => do
    let i := (← getThe Buffer).next
    if part.isWide && table.has entry 0x2000 then set (#[] : Array Nat)
    if table.has entry StateTable.remembers then modify fun places => if places.size < 8 then places.push i else #[]
    let places ← get
    unless part.acts data face entry && !places.isEmpty do return
    let action := if part.isWide then table.part 0 + table.argument entry 0 / 2 * 2
      else table.position + (table.flags entry &&& 0x3FFF)
    if action + width * places.size > part.stop then set (#[] : Array Nat)
    else
      let (places, buffer) := follow action places (← getThe Buffer) places.size
      set places
      set buffer

/-- Puts glyphs on another one that the machine remembers, so that a point of one lies on a point of the other. -/
private def attach (isReversed : Bool) : Buffer → Buffer :=
  let table := part.machine data face
  let flags := word32 data (table.position + 16)
  let actions := table.position + flags % 0x1000000
  let numberAt (data : ByteArray) (position : Nat) : Int32 := .ofInt (signed16 data position)
  /- The point of a glyph that a field at `position` names. It's a point of its outline, or one of a list in the table `ankr`. -/
  let point? (glyph : GlyphId) (position : Nat) : Option (Int32 × Int32) :=
    let i := word16 data position
    if flags >>> 30 == 0 then (face.outlinePoint? glyph i).map fun (x, y) => (x.toInt32, y.toInt32)
    else some <| ((face.table? (tag "ankr")).bind fun (start, _) => do
      let { data, glyphCount, .. } := face
      let list ← valueAt? data (start + word32 data (start + 4)) 2 glyphCount glyph
      let points := start + word32 data (start + 8) + word16 data list
      guard (i < word32 data points)
      return (numberAt data (points + 4 + 4 * i), numberAt data (points + 6 + 4 * i))).getD (0, 0)
  table.run true (none : Option Nat) fun entry => do
    let buffer ← getThe Buffer
    let i := buffer.next
    if let some base := (← get) then
      if part.acts data face entry && i < buffer.glyphs.size then
        let size := if flags >>> 30 == 2 then 8 else 4
        let action := actions + size * table.argument entry 0
        let points? : Option ((Int32 × Int32) × (Int32 × Int32)) := do
          guard (action + size ≤ part.stop)
          if size == 8 then
            let number (k : Nat) : Int32 := numberAt data (action + 2 * k)
            return ((number 0, number 1), (number 2, number 3))
          return (← point? (buffer.at_ base).id action, ← point? (buffer.at_ i).id (action + 2))
        let some ((x, y), (ownX, ownY)) := points? | return
        let distance : Int := base - i
        set (buffer.modifyPosition i ({ · with
          xOffset := x - ownX, yOffset := y - ownY, chain := .ofInt (if isReversed then -distance else distance), isCursive := false }))
    if table.has entry StateTable.remembers then set (some i)

end Part

/-- Moves the glyphs of a text. `mask` has the bits of those that the feature `kern` applies to. -/
def apply (kerning : Kerning) (face : Face) (mask : UInt32) (buffer : Buffer) : Buffer :=
  let { data, parts } := kerning
  let { direction, .. } := buffer
  (parts.foldl (init := (buffer, false)) fun (buffer, isChained) part =>
    if part.isForOthers || part.isHorizontal != direction.isHorizontal || !part.concerns data face buffer then (buffer, isChained)
    else
      let buffer := if part.isAcross && !isChained then chained buffer else buffer
      let isReversed := part.isBackward != direction.isBackward
      let move : Buffer → Buffer := match part.format with
        | 1 => if mask == 0 && !part.isAcross then id else part.moveInContext data face mask
        | 4 => part.attach data face isReversed
        | _ => if mask == 0 || part.isBackward then id else part.movePairs data face mask
      (if isReversed then (move buffer.reverse).reverse else move buffer, isChained || part.isAcross)).1
where
  /-- Lets each glyph follow the one before it up and down. -/
  chained (buffer : Buffer) : Buffer :=
    let chain : Int32 := if buffer.direction.isBackward then 1 else -1
    { buffer with positions := buffer.positions.map ({ · with chain, isCursive := true }) }

end Kerning

/-- Adds space after all letters. -/
def Buffer.track (space : Int32) (buffer : Buffer) : Buffer :=
  let isHorizontal := buffer.direction.isHorizontal
  buffer.forGroups (fun _ glyph => glyph.has CharFlag.continuation) fun start _ buffer => buffer.modifyPosition start fun place =>
    if isHorizontal then { place with xAdvance := place.xAdvance + space } else { place with yAdvance := place.yAdvance + space }

/-- The space that `trak` adds after a letter. Which one depends on the size of the font, but XeTeX doesn't tell it to HarfBuzz, and so
that takes it to be 12 points. -/
def Face.tracking (face : Face) (isHorizontal : Bool) : Int32 :=
  let { data, .. } := face
  match face.table? (tag "trak"), face.table? (tag "STAT") with
  | some (start, _), some (other, _) =>
    let offset := word16 data (start + if isHorizontal then 6 else 8)
    if word16 data start != 1 || word32 data other == 0 || offset == 0 then 0
    else
      let tracks := start + offset
      let fixed (position : Nat) : Float32 := (Float.ofInt (signed32 (word32 data position)) / 65536).toFloat32
      let count := word16 data tracks
      let sizes := word16 data (tracks + 2)
      let sizeAt (i : Nat) : Float32 := fixed (start + word32 data (tracks + 4) + 4 * i)
      let track (i : Nat) : Float32 := fixed (tracks + 8 + 8 * i)
      let valueOf (i : Nat) : Float32 :=
        let value (k : Nat) : Float32 := .ofInt (signed16 data (start + word16 data (tracks + 14 + 8 * i) + 2 * k))
        between sizes sizeAt value 12
      (between count track valueOf 0).round.toInt32
  | _, _ => 0
where
  signed32 (value : Nat) : Int := if value < 0x80000000 then value else (value : Int) - 0x100000000
  /-- The value at `place`, when values are known for some places in order. -/
  between (count : Nat) (place value : Nat → Float32) (wanted : Float32) : Float32 :=
    match (List.range count).find? (place · ≥ wanted) with
    | none => if count == 0 then 0 else value (count - 1)
    | some 0 => value 0
    | some (i + 1) =>
      if place (i + 1) == wanted then value (i + 1)
      else value i + (wanted - place i) / (place (i + 1) - place i) * (value (i + 1) - value i)

end Font.OpenType
