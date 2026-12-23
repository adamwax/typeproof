import Font.OpenType.Match

/-! Replacing glyphs, as the table `GSUB` has it. -/

namespace Font.OpenType

open Pdf (word16)

namespace Context

variable (context : Context)

/-- Gives the next glyph the properties that it has as `id`. `guess` is for fonts that don't sort their glyphs. -/
private def classify (id : GlyphId) (change : UInt16 → UInt16 := (·)) (guess : UInt16 := 0) : Shaping Unit :=
  modify fun buffer =>
    let buffer := buffer.modify buffer.next fun glyph =>
      let props := change (glyph.props ||| GlyphProps.substituted)
      let { definitions, .. } := context
      { glyph with
        props :=
          if definitions.hasClasses then props &&& GlyphProps.kept ||| definitions.props id
          else if guess != 0 then props &&& GlyphProps.kept ||| guess
          else props }
    { buffer with digest := buffer.digest.add id }

/-- Replaces the next glyph by another. -/
private def replace (id : GlyphId) : Shaping Unit := do
  context.classify id
  modify (·.replace id)

/-- Replaces the next glyph by several. -/
private def multiply (count : Nat) (part : Nat → GlyphId) : Shaping Unit := do
  let glyph := (← get).current
  let guess := if glyph.hasProps GlyphProps.ligature then GlyphProps.base else 0
  for i in [0:count] do
    if glyph.ligatureId == 0 then modify fun buffer => buffer.modify buffer.next (·.asPart 0 i.toUInt8)
    context.classify (part i) (· ||| GlyphProps.multiplied) guess
    modify fun buffer => buffer.push { buffer.current with id := part i }
  modify (·.skip)

/-- Replaces glyphs by a ligature. Marks between them stay, and stand at its parts from now on. If some of the glyphs
are ligatures themselves, the marks at their parts come to stand at the parts that these have become. -/
private def ligate (id : GlyphId) (found : Match) : Shaping Unit := do
  modify fun buffer => buffer.mergeClusters buffer.next found.stop
  let buffer ← get
  let first := buffer.current
  let areMarks := (found.positions.extract 1 found.positions.size).all fun i => (buffer.at_ i).isMark
  let isMark := areMarks && first.isMark
  -- A letter that takes up its marks stays one, so that more marks can be put on it.
  let isLigature := !(areMarks && (first.isMark || first.hasProps GlyphProps.base))
  let serial := if isLigature then nextSerial buffer.serial else 0
  let mut before := 0
  let mut last := first
  if isLigature then
    set { buffer with serial }
    modify fun buffer => buffer.modify buffer.next fun glyph =>
      let glyph := glyph.asLigature (serial &&& 7) found.parts
      if glyph.category == .mn then { glyph with category := .lo, combining := 0 } else glyph
  context.classify id (fun props => (props ||| GlyphProps.ligated) &&& ~~~GlyphProps.multiplied)
    (if isLigature then GlyphProps.ligature else 0)
  modify (·.replace id)
  /- The part of the new ligature that a mark stands at, by the part of the last glyph that it stood at. -/
  let move (before : Nat) (last glyph : Glyph) : Glyph :=
    let parts := last.partCount.toNat
    let part := if glyph.ligaturePart == 0 then parts else min glyph.ligaturePart.toNat parts
    glyph.asPart (serial &&& 7) (before + part).toUInt8
  for i in [1:found.positions.size] do
    let position := found.positions[i]!
    for _ in [(← get).next:position] do
      if isLigature then modify fun buffer => buffer.modify buffer.next (move before last)
      modify (·.advance)
    before := before + last.partCount.toNat
    last := (← get).current
    modify (·.skip)
  if !isMark && last.ligatureId != 0 then
    let buffer ← get
    for i in [buffer.next:buffer.glyphs.size] do
      let glyph := buffer.at_ i
      if glyph.ligatureId != last.ligatureId || glyph.ligaturePart == 0 then break
      modify (·.modify i (move before last))
where
  /-- Its lower three bits are the number of the ligature, which can't be 0. -/
  nextSerial (serial : UInt8) : UInt8 :=
    let serial := serial + 1
    if serial &&& 7 == 0 then serial + 1 else serial

/-- A random number from 0 to `count - 1`. -/
private def random (count : Nat) : Shaping Nat :=
  modifyGet fun buffer =>
    let random := buffer.random * 48271 % 2147483647
    (random.toNat % count, { buffer with random })

/-- Applies a part of a lookup to the next glyph, whose place in the list of glyphs that it's about is `index`. -/
def substitute (subtable : Subtable) (index : Nat) : Shaping Bool := do
  let { action, position, format, .. } := subtable
  let data := context.table.data
  let glyph := (← get).current
  let glyphAt (position : Nat) : GlyphId := (word16 data position).toUInt32
  match action with
  | .single =>
    if format == 1 then context.replace ((glyph.id + glyphAt (position + 4)) &&& 0xFFFF)
    else if index < word16 data (position + 4) then context.replace (glyphAt (position + 6 + 2 * index))
    else return false
    return true
  | .multiple =>
    let sequence := followNth data position (position + 4) index
    match word16 data sequence with
    | 0 => modify (·.delete)
    | 1 => context.replace (glyphAt (sequence + 2))
    | count =>
      let buffer ← get
      if buffer.length + count > buffer.limit then return false
      context.multiply count fun i => glyphAt (sequence + 2 + 2 * i)
    return true
  | .alternate =>
    let set := followNth data position (position + 4) index
    let count := word16 data set
    if count == 0 then return false
    let lowest := context.mask &&& (0 - context.mask)
    let mut choice := ((context.mask &&& glyph.mask) / lowest).toNat
    if choice == 255 && context.isRandom then choice := (← random count) + 1
    if choice == 0 || choice > count then return false
    context.replace (glyphAt (set + 2 * choice))
    return true
  | .ligature =>
    let set := followNth data position (position + 4) index
    let second? := context.second? (← get)
    for i in [0:word16 data set] do
      let ligature := follow data set (set + 2 + 2 * i)
      let count := word16 data (ligature + 2)
      if count == 0 then continue
      if count == 1 then
        context.replace (glyphAt ligature)
        return true
      if second?.any (· != glyphAt (ligature + 4)) then continue
      let some found := context.matchInput (← get) count fun i id => glyphAt (ligature + 4 + 2 * i) == id | continue
      context.ligate (glyphAt ligature) found
      return true
    return false
  | .reverse =>
    let row (position : Nat) : Row := { count := word16 data position, position := position + 2, meaning := .lists subtable.position }
    let before := row (position + 4)
    let after := row (before.position + 2 * before.count)
    let glyphs := after.position + 2 * after.count
    let buffer ← get
    if index < word16 data glyphs && context.matchBefore buffer before && context.matchAfter buffer after (buffer.next + 1) then
      let id := glyphAt (glyphs + 2 + 2 * index)
      context.classify id
      modify fun buffer => buffer.modify buffer.next ({ · with id })
      return true
    return false
  | _ => return false

end Context

/-- Whether a lookup would apply to a text of these glyphs. `isAlone` leaves out the rules that depend on what is around
it. -/
def Lookup.wouldApply (lookup : Lookup) (data : ByteArray) (glyphs : Array GlyphId) (isAlone : Bool) : Bool :=
  match glyphs[0]? with
  | none => false
  | some first => lookup.digest.mayHave first && lookup.subtables.any fun subtable =>
    let index := coverage? data subtable.coverage first
    match subtable.action with
    | .single | .multiple | .alternate | .reverse => glyphs.size == 1 && index.isSome
    | .ligature =>
      let set := (index.map (followNth data subtable.position (subtable.position + 4))).getD data.size
      (List.range (word16 data set)).any fun i =>
        let ligature := follow data set (set + 2 + 2 * i)
        word16 data (ligature + 2) == glyphs.size && (List.range (glyphs.size - 1)).all fun i =>
          (word16 data (ligature + 4 + 2 * i)).toUInt32 == glyphs[i + 1]!
    | _ => Id.run <| Rule.any data subtable first (index.getD 0xFFFF) fun rule =>
      rule.count == glyphs.size && !(isAlone && rule.before.count + rule.after.count != 0)
        && (List.range (glyphs.size - 1)).all fun i => rule.input.fits data i glyphs[i + 1]!

end Font.OpenType
