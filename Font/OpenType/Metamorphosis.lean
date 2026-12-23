import Font.OpenType.Face
import Font.OpenType.StateTable

/-!
# Metamorphosis

The table `morx` replaces glyphs in fonts for Apple's computers, and `mort` did so before it. If a font also has `GSUB`, HarfBuzz
still follows this one. That's so with many fonts for Persian.
-/

namespace Font.OpenType

open Pdf (word16 word32)

namespace Glyph

variable (glyph : Glyph)

/-- Whether one of Apple's tables has removed the glyph. It keeps its place until the last of them is done. -/
@[inline] def isGone : Bool := glyph.has CharFlag.gone

private def leave : Glyph :=
  { glyph with category := .cf, flags := glyph.flags ||| CharFlag.gone ||| CharFlag.hidden }

private def classify (definitions : Definitions) (id : GlyphId) : Glyph :=
  if definitions.hasClasses then { glyph with props := definitions.props id } else glyph

private def become (definitions : Definitions) (id : GlyphId) : Glyph :=
  { glyph.classify definitions id with id }

end Glyph

namespace Metamorphosis

inductive Action where
  /-- Put glyphs in another order. -/
  | rearrange
  /-- Replace glyphs one by one, by what is around them or all in the same way. -/
  | replaceInContext | replace
  /-- Replace several glyphs by one. -/
  | ligate
  | insert
deriving BEq, Inhabited, Repr

/-- A part of the table that a text goes through. -/
structure Part where
  action : Action
  /-- The machine for it. If the action is `replace`, there is none, but a list of glyphs in its place. -/
  table : StateTable
  /-- Whether it goes from the end of the text to its start. The text starts with its first character if `isLogical`, and else with
  its leftmost glyph. -/
  isBackward : Bool
  isLogical : Bool
deriving Inhabited

/-- Whether an entry changes the text. -/
private def Action.acts (action : Action) (table : StateTable) (entry : Nat) : Bool :=
  let hasArgument : Bool := table.argument entry 0 != 0xFFFF || table.argument entry 1 != 0xFFFF
  match action with
  | rearrange => table.has entry 0xF
  | replaceInContext => hasArgument
  | ligate => table.has entry (if table.isWide then 0x2000 else 0x3FFF)
  | insert => table.has entry 0x3FF && hasArgument
  | replace => false

/-- Takes up to two glyphs from each end of a row to the other one. -/
private def rearrange (table : StateTable) : Buffer → Buffer :=
  table.run true ((0, 0) : Nat × Nat) fun entry => do
    let buffer ← getThe Buffer
    let size := buffer.glyphs.size
    let (start, stop) ← get
    let start := if table.has entry StateTable.remembers then buffer.next else start
    let stop := if table.has entry 0x2000 then min (buffer.next + 1) size else stop
    set (start, stop)
    let (first, last) := moves[table.flags entry &&& 0xF]!
    unless first + last != 0 && start + max 1 (min 2 first + min 2 last) ≤ stop && stop ≤ start + 64 do return
    let (before, after) := (start + min 2 first, stop - min 2 last)
    let buffer := (buffer.mergeClusters start (min (buffer.next + 1) size)).mergeClusters start stop
    let part (count start stop : Nat) : Array Glyph :=
      let glyphs := buffer.glyphs.extract start stop
      if count == 3 then glyphs.reverse else glyphs
    set (buffer.overwrite start (part last after stop ++ part 0 before after ++ part first start before))
where
  /-- How many glyphs leave the start of the row and its end. With 3, two do so and change places. -/
  moves : Array (Nat × Nat) := #[(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (3, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 1), (3, 1),
    (2, 2), (3, 2), (2, 3), (3, 3)]

/-- Replaces the next glyph and another one that the machine remembers. -/
private def replaceInContext (definitions : Definitions) (table : StateTable) : Buffer → Buffer :=
  let { data, position, isWide, glyphCount, .. } := table
  let lists := table.part 0
  let found? (list : Nat) (glyph : GlyphId) : Option Nat :=
    if isWide then if list == 0xFFFF then none else valueAt? data (lists + word32 data (lists + 4 * list)) 2 glyphCount glyph
    else
      let place := position + 2 * (list + glyph.toNat)
      if place < lists || word16 data place == 0 then none else some place
  let replace (list i : Nat) (buffer : Buffer) : Buffer :=
    match found? list (buffer.at_ i).id with
    | some place => buffer.modify i (·.become definitions (word16 data place).toUInt32)
    | none => buffer
  table.run true (none : Option Nat) fun entry => do
    let buffer ← getThe Buffer
    let mark? ← get
    if mark?.isNone && buffer.next == buffer.glyphs.size then return
    let buffer := replace (table.argument entry 0) (mark?.getD 0) buffer
    set (replace (table.argument entry 1) (min buffer.next (buffer.glyphs.size - 1)) buffer)
    if table.has entry StateTable.remembers then set (some buffer.next)

/-- Makes ligatures of glyphs that the machine remembers. -/
private def ligate (definitions : Definitions) (table : StateTable) : Buffer → Buffer :=
  let { data, position, isWide, .. } := table
  let (actions, parts, ligatures) := (table.part 0, table.part 1, table.part 2)
  /- Follows the actions from `action` on, each of which is for the last glyph that none has been for yet. They add up to the ligature's
  number in a list. -/
  let rec follow (action sum : Nat) (places : Array Nat) (buffer : Buffer) : (left : Nat) → Array Nat × Buffer
    | 0 => (#[], buffer)
    | left + 1 =>
      let value := (word32 data action).toUInt32
      let buffer := buffer.moveTo places[left]!
      let offset := if value &&& 0x20000000 != 0 then value ||| 0xC0000000 else value &&& 0x3FFFFFFF
      let part := (if isWide then parts else position) + 2 * (buffer.current.id + offset).toNat
      let sum := sum + word16 data part
      let ligature := if isWide then ligatures + 2 * sum else position + sum
      let makesOne := value &&& 0xC0000000 != 0
      if action + 4 > data.size || part + 2 > data.size || makesOne && ligature + 2 > data.size then (places, buffer)
      else if !makesOne then follow (action + 4) sum places buffer left
      else
        let id := (word16 data ligature).toUInt32
        let buffer := buffer.modify buffer.next fun glyph => (if id == goneGlyph then glyph.leave else glyph).classify definitions id
        let buffer := buffer.replace id
        let buffer := (places.extract (left + 1) places.size).foldr (init := buffer) fun place buffer =>
          let buffer := buffer.moveTo place
          (buffer.modify buffer.next Glyph.leave).replace goneGlyph
        let stop := places.back! + 1
        let buffer := (buffer.moveTo stop).mergeDone places[left]! stop
        let places := places.extract 0 (left + 1)
        if value &&& 0x80000000 != 0 then (places, buffer) else follow (action + 4) sum places buffer left
  table.run false (#[] : Array Nat) fun entry => do
    let buffer ← getThe Buffer
    let stop := buffer.done
    if table.has entry StateTable.remembers then
      modify fun places => if places.back? == some stop then places else places.push stop
    let places ← get
    unless Action.ligate.acts table entry && !places.isEmpty && buffer.next < buffer.glyphs.size do return
    let action := if isWide then actions + 4 * table.argument entry 0 else position + (table.flags entry &&& 0x3FFF)
    let (places, buffer) := follow action 0 places buffer places.size
    set places
    set (buffer.moveTo stop)

/-- Adds glyphs before or after the next one, or at the end. They stand for the same characters as their neighbour. -/
private def add (definitions : Definitions) (ids : Array GlyphId) (isBefore : Bool) (buffer : Buffer) : Buffer :=
  if buffer.next < buffer.glyphs.size then
    let buffer := if isBefore then buffer else buffer.push buffer.current
    let buffer := ids.foldl (init := buffer) fun buffer id =>
      let buffer := buffer.modify buffer.next fun glyph => if id == goneGlyph then glyph.leave else glyph.classify definitions id
      buffer.push { buffer.current with id }
    if isBefore then buffer else buffer.skip
  else ids.foldl (init := buffer) fun buffer id => buffer.push { buffer.at_ (buffer.done - 1) with id }

/-- Inserts glyphs next to a glyph that the machine remembers, and next to the one that it's at. -/
private def insert (definitions : Definitions) (table : StateTable) : Buffer → Buffer :=
  let ids (i count : Nat) : Array GlyphId :=
    let start := table.part 0 + 2 * i
    if start + 2 * count > table.data.size then #[]
    else .ofFn (n := count) fun i => (word16 table.data (start + 2 * i)).toUInt32
  table.run false (0 : Nat) fun entry => do
    let flags := table.flags entry
    let start := (← getThe Buffer).done
    if table.argument entry 1 != 0xFFFF then
      let ids := ids (table.argument entry 1) (flags &&& 0x1F)
      let buffer ← getThe Buffer
      if buffer.budget ≤ ids.size then return
      let buffer := { buffer with budget := buffer.budget - ids.size }.moveTo (← get)
      set ((add definitions ids (flags &&& 0x400 != 0) buffer).moveTo (start + ids.size))
    if table.has entry StateTable.remembers then set start
    if table.argument entry 0 != 0xFFFF then
      let ids := ids (table.argument entry 0) ((flags >>> 5) &&& 0x1F)
      let buffer ← getThe Buffer
      if buffer.budget ≤ ids.size then return
      let buffer := { buffer with budget := buffer.budget - ids.size }
      let start := buffer.done
      -- If the machine stays here, it sees the new glyphs.
      set ((add definitions ids (flags &&& 0x800 != 0) buffer).moveTo
        (if table.has entry StateTable.stays then start else start + ids.size))

/-- Takes a text through one part. The part gets to see it if it has something to do with one of the glyphs in `seen`. -/
private def Part.apply (part : Part) (definitions : Definitions) (seen : Array GlyphId) (buffer : Buffer) : Buffer :=
  let { action, table, isBackward, isLogical } := part
  let { data, position, glyphCount, .. } := table
  let isReversed := if isLogical then isBackward else isBackward != buffer.direction.isBackward
  let inOrder (change : Buffer → Buffer) : Buffer :=
    if !table.concerns (action.acts table) seen then buffer
    else if isReversed then (change buffer.reverse).reverse
    else change buffer
  match action with
  | .rearrange => inOrder (rearrange table)
  | .replaceInContext => inOrder (replaceInContext definitions table)
  | .ligate => inOrder (ligate definitions table)
  | .insert => inOrder (insert definitions table)
  | .replace => buffer.modifyAll fun glyph =>
    match valueAt? data position 2 glyphCount glyph.id with
    | some place => glyph.become definitions (word16 data place).toUInt32
    | none => glyph

/-- Takes a text through all parts. If it has at least four glyphs, those that one part has replaced still count for the next ones as
glyphs that they may have something to do with. That's how HarfBuzz does it. -/
def apply (parts : Array Part) (definitions : Definitions) (buffer : Buffer) : Buffer :=
  let ids (buffer : Buffer) : Array GlyphId := buffer.glyphs.map (·.id)
  let isLong := buffer.glyphs.size ≥ 4
  (parts.foldl (init := (buffer, ids buffer)) fun (buffer, seen) part =>
    let buffer := part.apply definitions seen buffer
    (buffer, if isLong then seen ++ ids buffer else ids buffer)).1

/-- Apple's numbers for features, and for their settings that switch them on and off. -/
private def numbers : List (String × Nat × Nat × Nat) := [
  ("afrc", 11, 1, 0), ("c2pc", 38, 2, 0), ("c2sc", 38, 1, 0), ("calt", 36, 0, 1), ("case", 33, 0, 1), ("clig", 1, 18, 19),
  ("cpsp", 33, 2, 3), ("cswh", 36, 4, 5), ("dlig", 1, 4, 5), ("expt", 20, 10, 16), ("frac", 11, 2, 0), ("fwid", 22, 1, 7),
  ("halt", 22, 6, 7), ("hist", 40, 0, 1), ("hkna", 34, 0, 1), ("hlig", 1, 20, 21), ("hngl", 23, 1, 0), ("hojo", 20, 12, 16),
  ("hwid", 22, 2, 7), ("ital", 32, 2, 3), ("jp04", 20, 11, 16), ("jp78", 20, 2, 16), ("jp83", 20, 3, 16), ("jp90", 20, 4, 16),
  ("liga", 1, 2, 3), ("lnum", 21, 1, 2), ("mgrk", 15, 10, 11), ("nlck", 20, 13, 16), ("onum", 21, 0, 2), ("ordn", 10, 3, 0),
  ("palt", 22, 5, 7), ("pcap", 37, 2, 0), ("pkna", 22, 0, 7), ("pnum", 6, 1, 4), ("pwid", 22, 0, 7), ("qwid", 22, 4, 7),
  ("rlig", 1, 0, 1), ("ruby", 28, 2, 3), ("sinf", 10, 4, 0), ("smcp", 37, 1, 0), ("smpl", 20, 1, 16), ("ss01", 35, 2, 3),
  ("ss02", 35, 4, 5), ("ss03", 35, 6, 7), ("ss04", 35, 8, 9), ("ss05", 35, 10, 11), ("ss06", 35, 12, 13), ("ss07", 35, 14, 15),
  ("ss08", 35, 16, 17), ("ss09", 35, 18, 19), ("ss10", 35, 20, 21), ("ss11", 35, 22, 23), ("ss12", 35, 24, 25), ("ss13", 35, 26, 27),
  ("ss14", 35, 28, 29), ("ss15", 35, 30, 31), ("ss16", 35, 32, 33), ("ss17", 35, 34, 35), ("ss18", 35, 36, 37), ("ss19", 35, 38, 39),
  ("ss20", 35, 40, 41), ("subs", 10, 2, 0), ("sups", 10, 1, 0), ("swsh", 36, 2, 3), ("titl", 19, 4, 0), ("tnam", 20, 14, 16),
  ("tnum", 6, 0, 4), ("trad", 20, 0, 16), ("twid", 22, 3, 7), ("unic", 3, 14, 15), ("valt", 22, 5, 7), ("vert", 4, 0, 1),
  ("vhal", 22, 6, 7), ("vkna", 34, 2, 3), ("vpal", 22, 5, 7), ("vrt2", 4, 0, 1), ("vrtr", 4, 2, 3), ("zero", 14, 4, 5)]

private def smallCapitals : Nat × Nat := (37, 1)
/-- What stood for them in older fonts. -/
private def oldSmallCapitals : Nat × Nat := (3, 3)

/-- The features that a document asks for, as pairs of a feature's number and its setting. Those that the font's table `feat` doesn't
list count for nothing. -/
private def settings (face : Face) (features : Array (Tag × UInt32)) : Array (Nat × Nat) :=
  match face.table? (tag "feat") with
  | none => #[]
  | some (start, _) =>
    let word (i : Nat) : Nat := word16 face.data (start + i)
    /- Whether only one setting of a feature can hold. The others come in pairs, of which one switches off what the other does. -/
    let isExclusive? (number : Nat) : Option Bool :=
      ((List.range (word 4)).find? fun i => word (12 + 12 * i) == number && word (14 + 12 * i) != 0).map fun i =>
        word (20 + 12 * i) &&& 0x8000 != 0
    features.foldl (init := #[]) fun chosen (feature, value) => Option.getD (dflt := chosen) do
      let isAlternate := feature == tag "aalt"
      let (number, setting) ← if isAlternate then some (17, value.toNat) else
        (numbers.find? (tag ·.1 == feature)).map fun (_, number, on, off) => (number, if value == 0 then off else on)
      let isExclusive ← isExclusive? number <|> if (number, setting) == smallCapitals then isExclusive? oldSmallCapitals.1 else none
      let isChosen := chosen.any fun (other, known) =>
        other == number && (isExclusive || isAlternate || known / 2 == setting / 2)
      return if isChosen then chosen else chosen.push (number, setting)

/-- The parts of the table that apply to a text with the features that a document asks for, or nothing if the font has no such table. -/
def parts? (face : Face) (direction : Direction) (features : Array (Tag × UInt32)) : Option (Array Part) := do
  let (isWide, start, stop) ← (face.table? (tag "morx")).map (true, ·) <|> (face.table? (tag "mort")).map (false, ·)
  let data := face.data.extract start stop
  let length (name : String) : Nat := (face.table? (tag name)).elim 0 fun (start, stop) => stop - start
  -- HarfBuzz knows a font called Al Maghribi where the table is broken.
  guard (word16 data 0 != 0 && (data.size, length "GSUB", length "GDEF") != (19892, 2794, 340))
  let settings := settings face features
  let number (position : Nat) : Nat := if isWide then word32 data position else word16 data position
  let width := if isWide then 4 else 2
  let mut parts := #[]
  let mut chain := 8
  for _ in [0:word32 data 4] do
    let chainStop := chain + word32 data (chain + 4)
    let featureCount := number (chain + 8)
    let mut position := chain + 8 + 2 * width + 12 * featureCount
    guard (position ≤ chainStop && chainStop ≤ data.size)
    let enabled := featureCount.fold (init := (word32 data chain).toUInt32) fun i _ enabled =>
      let entry := chain + 8 + 2 * width + 12 * i
      let setting := (word16 data entry, word16 data (entry + 2))
      if settings.contains setting || setting == oldSmallCapitals && settings.contains smallCapitals then
        enabled &&& (word32 data (entry + 8)).toUInt32 ||| (word32 data (entry + 4)).toUInt32
      else enabled
    for _ in [0:number (chain + 8 + width)] do
      let length := number position
      let coverage := number (position + width)
      let has (bit : Nat) : Bool := (coverage >>> (8 * width - 8)) &&& bit != 0
      let body := position + 2 * width + 4
      guard (body ≤ position + length && position + length ≤ chainStop)
      let isEnabled := enabled &&& (word32 data (position + 2 * width)).toUInt32 != 0
      if isEnabled && (has 0x20 || has 0x80 != direction.isHorizontal) then
        if let some (action, entrySize) := action? isWide (coverage % 256) then
          parts := parts.push {
            action, table := .ofTable data isWide body face.glyphCount entrySize, isBackward := has 0x40, isLogical := has 0x10 }
      position := position + length
    chain := chainStop
  return parts
where
  action? (isWide : Bool) : Nat → Option (Action × Nat)
    | 0 => some (.rearrange, 4)
    | 1 => some (.replaceInContext, 8)
    | 2 => some (.ligate, if isWide then 6 else 4)
    | 4 => some (.replace, 0)
    | 5 => some (.insert, 8)
    | _ => none

end Metamorphosis

end Font.OpenType
