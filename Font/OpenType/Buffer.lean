import Font.OpenType.Layout

/-! A text while its glyphs are chosen and placed. -/

namespace Font.OpenType

inductive Direction where
  | leftToRight | rightToLeft | topToBottom | bottomToTop
deriving BEq, Inhabited, Repr

namespace Direction

@[inline] def isHorizontal : Direction → Bool
  | leftToRight | rightToLeft => true
  | _ => false

/-- Whether the pen moves against the order of the coordinates. -/
@[inline] def isBackward : Direction → Bool
  | rightToLeft | bottomToTop => true
  | _ => false

def reverse : Direction → Direction
  | leftToRight => rightToLeft
  | rightToLeft => leftToRight
  | topToBottom => bottomToTop
  | bottomToTop => topToBottom

end Direction

/-! What matters of a character even after it has become a glyph. -/

namespace CharFlag

/-- Nothing is to be seen of it. -/
def ignorable : UInt8 := 1
/-- It's not to be seen, but lookups don't pass over it. -/
def hidden : UInt8 := 2
/-- It belongs together with the character before it. -/
def continuation : UInt8 := 4
def joiner : UInt8 := 8
def nonJoiner : UInt8 := 16
/-- It's a space that the font doesn't have. -/
def lostSpace : UInt8 := 32
/-- One of Apple's tables has removed it. -/
def gone : UInt8 := 64

end CharFlag

/-- What becomes of a syllable in scripts that put letters in another order. -/
inductive SyllableKind where
  /-- Its letters are put in order. -/
  | whole
  /-- The same, but it lacks a letter, which a dotted circle stands for. -/
  | broken
  /-- Its letters stay where they are. -/
  | fixed
  /-- It's something between syllables. -/
  | none
deriving BEq, Inhabited

/-- A character, and the glyph that stands for it. -/
structure Glyph where
  char : UInt32
  id : GlyphId := 0
  /-- Where in the text the characters start that the glyph stands for. -/
  cluster : UInt32
  /-- The features that apply to it, in the bits that the plan gives them. -/
  mask : UInt32 := 0
  props : UInt16 := 0
  /-- The number of the ligature it belongs to in the upper three bits. The lower four have the number of its parts if
  it's the ligature itself, which the bit between says, or else the part that it stands at. -/
  ligature : UInt8 := 0
  /-- The number of its syllable, which is another one than those of its neighbours. -/
  syllable : UInt8 := 0
  kind : SyllableKind := .whole
  category : Category := .cn
  /-- The class of a mark, by which marks are put in order. All other characters have 0. -/
  combining : UInt8 := 0
  flags : UInt8 := 0
  /-- What it is to the shaper of its script, and where that puts it. -/
  part : UInt8 := 0
  place : UInt8 := 0
deriving Inhabited

namespace Glyph

variable (glyph : Glyph)

@[inline] def has (flag : UInt8) : Bool :=
  glyph.flags &&& flag != 0

@[inline] def hasProps (props : UInt16) : Bool :=
  glyph.props &&& props != 0

/-- Whether the glyph is a mark to the font. -/
@[inline] def isMark : Bool := glyph.hasProps GlyphProps.mark

/-- Whether the character is a mark in Unicode. -/
@[inline] def isUnicodeMark : Bool := glyph.category.isMark

/-- Makes another character of it. -/
def withChar (char : UInt32) : Glyph :=
  let { category, combining, isIgnorable, .. } := traits char
  let isHidden := 0x180B ≤ char && char ≤ 0x180D || char == 0x180F || 0xE0020 ≤ char && char ≤ 0xE007F || char == 0x034F
  let flag (holds : Bool) (flag : UInt8) : UInt8 := if holds then flag else 0
  { glyph with
    char, category, combining := if category.isMark then combining else 0
    flags := flag isIgnorable CharFlag.ignorable ||| flag isHidden CharFlag.hidden
      ||| flag category.isMark CharFlag.continuation ||| flag (char == 0x200D) CharFlag.joiner
      ||| flag (char == 0x200C) CharFlag.nonJoiner }

/-- Whether nothing is to be seen of it, unless the font has put another glyph in its place. -/
@[inline] def isIgnorable : Bool :=
  glyph.has CharFlag.ignorable && !glyph.hasProps GlyphProps.substituted

@[inline] def ligatureId : UInt8 := glyph.ligature >>> 5

@[inline] private def isLigature : Bool := glyph.ligature &&& 0x10 != 0

/-- The part of a ligature that a mark stands at, counted from 1. -/
@[inline] def ligaturePart : UInt8 := if glyph.isLigature then 0 else glyph.ligature &&& 0x0F

/-- How many parts it was put together from. -/
@[inline] def partCount : UInt8 :=
  if glyph.hasProps GlyphProps.ligature && glyph.isLigature then glyph.ligature &&& 0x0F else 1

@[inline] def asLigature (id : UInt8) (parts : Nat) : Glyph :=
  { glyph with ligature := id <<< 5 ||| 0x10 ||| parts.toUInt8 &&& 0x0F }

@[inline] def asPart (id part : UInt8) : Glyph :=
  { glyph with ligature := id <<< 5 ||| part &&& 0x0F }

end Glyph

/-- Where a glyph goes, in the font's units. -/
structure Position where
  /-- How far it moves the pen. -/
  xAdvance : Int32 := 0
  yAdvance : Int32 := 0
  /-- How far from the pen it's drawn. -/
  xOffset : Int32 := 0
  yOffset : Int32 := 0
  /-- How many glyphs further on the one is that it's attached to, or 0. -/
  chain : Int32 := 0
  /-- Whether it's attached as in cursive writing, and not as a mark. -/
  isCursive : Bool := false
deriving Inhabited

structure Buffer where
  /-- The glyphs that are done, `done` of them, and from `next` on those to come. What is between them is left over. -/
  glyphs : Array Glyph
  done : Nat := 0
  next : Nat := 0
  positions : Array Position := #[]
  direction : Direction
  /-- The characters around the text, the nearest ones first. -/
  before : Array UInt32 := #[]
  after : Array UInt32 := #[]
  /-- A picture of all glyphs. -/
  digest : Digest := {}
  /-- The number given to the last ligature. -/
  serial : UInt8 := 0
  random : UInt32 := 1
  /-- How many more steps the font's lookups may take. -/
  budget : Nat
  /-- How many glyphs they may make of the text. -/
  limit : Nat
  /-- The letter found for the last mark, and how far the text had been searched for it. -/
  lastBase : Option Nat := none
  lastBaseUntil : Nat := 0
deriving Inhabited

namespace Buffer

variable (buffer : Buffer)

@[inline] def at_ (i : Nat) : Glyph := buffer.glyphs[i]!

/-- The next glyph. -/
@[inline] def current : Glyph := buffer.at_ buffer.next

@[inline] def modify (i : Nat) (change : Glyph → Glyph) : Buffer :=
  { buffer with glyphs := buffer.glyphs.modify i change }

@[inline] def modifyAll (change : Glyph → Glyph) : Buffer :=
  { buffer with glyphs := buffer.glyphs.map change }

@[inline] def modifyPosition (i : Nat) (change : Position → Position) : Buffer :=
  { buffer with positions := buffer.positions.modify i change }

/-- Lets features apply to some glyphs, by their bits. -/
def enable (start stop : Nat) (mask : UInt32) : Buffer :=
  (stop - start).fold (init := buffer) fun i _ buffer =>
    buffer.modify (start + i) fun glyph => { glyph with mask := glyph.mask ||| mask }

/-- Takes a glyph to another place. Those on its way there move by one. -/
def move (old new : Nat) : Buffer :=
  let glyphs :=
    if old < new then
      (new - old).fold (init := buffer.glyphs) fun i _ glyphs => glyphs.swapIfInBounds (old + i) (old + i + 1)
    else (old - new).fold (init := buffer.glyphs) fun i _ glyphs => glyphs.swapIfInBounds (old - i) (old - i - 1)
  { buffer with glyphs }

/-- How many glyphs there are in all. -/
@[inline] def length : Nat := buffer.done + (buffer.glyphs.size - buffer.next)

/-- Passes over the next glyph, which is then done. -/
def advance : Buffer :=
  let { done, next, .. } := buffer
  if done == next then { buffer with done := done + 1, next := next + 1 }
  else { buffer with glyphs := buffer.glyphs.swapIfInBounds done next, done := done + 1, next := next + 1 }

/-- Leaves out the next glyph. -/
@[inline] def skip : Buffer := { buffer with next := buffer.next + 1 }

/-- Makes room for one more glyph that is done. -/
private def makeRoom : Buffer :=
  let { glyphs, done, next, .. } := buffer
  if done < next then buffer
  else
    let room := 8
    { buffer with
      glyphs := glyphs.extract 0 done ++ .replicate room default ++ glyphs.extract next glyphs.size
      next := next + room }

/-- Adds a glyph after those that are done. -/
def push (glyph : Glyph) : Buffer :=
  let buffer := buffer.makeRoom
  { buffer with glyphs := buffer.glyphs.set! buffer.done glyph, done := buffer.done + 1 }

/-- Goes on, or back, until so many glyphs are done. -/
def moveTo (count : Nat) : Buffer :=
  let { done, next, .. } := buffer
  if done == next then { buffer with done := count, next := count }
  else if done < count then (count - done).fold (init := buffer) fun _ _ buffer => buffer.advance
  else
    let back := done - count
    let start := next - back
    let glyphs := back.fold (init := buffer.glyphs) fun i _ glyphs =>
      glyphs.swapIfInBounds (count + (back - 1 - i)) (start + (back - 1 - i))
    { buffer with glyphs, done := count, next := start }

/-- Goes on to the end, and then starts over with what is done. -/
def restart : Buffer :=
  let { done, next, .. } := buffer
  if done == next then { buffer with done := 0, next := 0 }
  else
    let buffer := (buffer.glyphs.size - next).fold (init := buffer) fun _ _ buffer => buffer.advance
    { buffer with glyphs := buffer.glyphs.shrink buffer.done, done := 0, next := 0 }

@[inline] def setCluster (i : Nat) (cluster : UInt32) : Buffer :=
  buffer.modify i ({ · with cluster })

/-- Gives a new cluster to the glyphs before `stop` that share that of the last of them. -/
private def spreadBack (buffer : Buffer) (old new : UInt32) : (stop : Nat) → Buffer
  | 0 => buffer
  | i + 1 => if (buffer.at_ i).cluster == old then spreadBack (buffer.setCluster i new) old new i else buffer

/-- Gives a new cluster to the glyphs from `i` on that share that of the one before them. -/
private def spreadOn (buffer : Buffer) (old new : UInt32) (i : Nat) : Buffer :=
  if i < buffer.glyphs.size && (buffer.at_ i).cluster == old then spreadOn (buffer.setCluster i new) old new (i + 1)
  else buffer
termination_by buffer.glyphs.size - i
decreasing_by simp_all [setCluster, modify]; omega

/-- The end of the glyphs from `i` on that share a cluster with the one before. -/
private def clusterEnd (i stop : Nat) : Nat :=
  if i < stop then if (buffer.at_ i).cluster == (buffer.at_ (i - 1)).cluster then clusterEnd (i + 1) stop else i else i
termination_by stop - i

/-- The first of the glyphs up to `i`, but not before `start`, that share its cluster. -/
private def clusterStart (start : Nat) : (i : Nat) → Nat
  | 0 => 0
  | i + 1 =>
    if start ≤ i && (buffer.at_ i).cluster == (buffer.at_ (i + 1)).cluster then clusterStart start i else i + 1

private def lowestCluster (start stop : Nat) : UInt32 :=
  (stop - start).fold (init := (buffer.at_ start).cluster) fun i _ lowest => min lowest (buffer.at_ (start + i)).cluster

private def setClusters (start stop : Nat) (cluster : UInt32) : Buffer :=
  (stop - start).fold (init := buffer) fun i _ buffer => buffer.setCluster (start + i) cluster

/-- Makes one cluster of some glyphs that are still to come. The clusters that they are part of go with them. -/
def mergeClusters (start stop : Nat) : Buffer :=
  if stop < start + 2 then buffer
  else
    let cluster := buffer.lowestCluster start stop
    let stop := if (buffer.at_ (stop - 1)).cluster == cluster then stop else buffer.clusterEnd stop buffer.glyphs.size
    let start := if (buffer.at_ start).cluster == cluster then start else buffer.clusterStart buffer.next start
    let first := (buffer.at_ start).cluster
    let buffer := if buffer.next == start && first != cluster then buffer.spreadBack first cluster buffer.done else buffer
    buffer.setClusters start stop cluster

/-- Makes one cluster of some glyphs that are done. -/
def mergeDone (start stop : Nat) : Buffer :=
  if stop < start + 2 then buffer
  else
    let cluster := buffer.lowestCluster start stop
    let start := buffer.clusterStart 0 start
    let stop := buffer.clusterEnd stop buffer.done
    let buffer := if stop == buffer.done then buffer.spreadOn (buffer.at_ (stop - 1)).cluster cluster buffer.next else buffer
    buffer.setClusters start stop cluster

/-- The first of some glyphs that something holds for, or `stop`. -/
@[specialize] def find (start stop : Nat) (holds : Glyph → Bool) : Nat :=
  if start < stop then if holds (buffer.at_ start) then start else find (start + 1) stop holds else stop
termination_by stop - start

/-- The last of some glyphs that something holds for. -/
@[specialize] def findLast? (start : Nat) (stop : Nat) (holds : Glyph → Bool) : Option Nat :=
  match stop with
  | 0 => none
  | i + 1 => if i < start then none else if holds (buffer.at_ i) then some i else findLast? start i holds

/-- Puts glyphs in the place of those from `start` on. -/
def overwrite (start : Nat) (glyphs : Array Glyph) : Buffer :=
  glyphs.size.fold (init := buffer) fun i _ buffer => buffer.modify (start + i) fun _ => glyphs[i]

/-- Sorts some glyphs. Those that move become one cluster with those that they move past. -/
@[specialize] def sortBy (key : Glyph → UInt8) (start stop : Nat) : Buffer :=
  (stop - start).fold (init := buffer) fun i _ buffer =>
    let old := start + i
    let own := key (buffer.at_ old)
    let new := (buffer.findLast? start old (key · ≤ own)).elim start (· + 1)
    if new == old then buffer else (buffer.mergeClusters new (old + 1)).move old new

/-- Replaces the next glyph. -/
def replace (id : GlyphId) : Buffer :=
  (buffer.modify buffer.next ({ · with id })).advance

/-- Leaves out the next glyph. If nothing else is left of its cluster, a neighbour takes it over. -/
def delete : Buffer :=
  let { done, next, .. } := buffer
  let cluster := buffer.current.cluster
  let isLast := next + 1 ≥ buffer.glyphs.size
  let buffer :=
    if !isLast && (buffer.at_ (next + 1)).cluster == cluster then buffer
    else if done != 0 then
      let previous := (buffer.at_ (done - 1)).cluster
      if cluster < previous then buffer.spreadBack previous cluster done else buffer
    else if isLast then buffer
    else buffer.mergeClusters next (next + 2)
  buffer.skip

/-- Leaves out glyphs, and their positions if there are any yet. Their neighbours take their clusters over. -/
def remove (isGone : Glyph → Bool) : Buffer := Id.run do
  if !buffer.glyphs.any isGone then return buffer
  let mut buffer := { buffer with done := 0, next := 0 }
  let mut kept := #[]
  let mut positions := #[]
  for i in [0:buffer.glyphs.size] do
    let glyph := buffer.at_ i
    if !isGone glyph then
      kept := kept.push glyph
      positions := buffer.positions[i]?.elim positions positions.push
    else if i + 1 < buffer.glyphs.size && (buffer.at_ (i + 1)).cluster == glyph.cluster then continue
    else if let some last := kept.back? then
      if glyph.cluster < last.cluster then
        kept := kept.map fun other => if other.cluster == last.cluster then { other with cluster := glyph.cluster } else other
    else if i + 1 < buffer.glyphs.size then buffer := buffer.mergeClusters i (i + 2)
  return { buffer with glyphs := kept, positions }

def updateDigest : Buffer :=
  { buffer with digest := buffer.glyphs.foldl (init := {}) fun digest glyph => digest.add glyph.id }

/-- Splits the glyphs into groups, each up to the one that `continues` says doesn't belong to the one before it. -/
@[specialize] def groupEnd (continues : Glyph → Glyph → Bool) (start : Nat) : Nat :=
  go (start + 1)
where
  @[specialize] go (i : Nat) : Nat :=
    if i < buffer.glyphs.size then if continues (buffer.at_ (i - 1)) (buffer.at_ i) then go (i + 1) else i else i
  termination_by buffer.glyphs.size - i

theorem le_groupEnd_go (continues : Glyph → Glyph → Bool) (i : Nat) : i ≤ groupEnd.go buffer continues i := by
  fun_induction groupEnd.go <;> omega

/-- Goes through the groups of glyphs, whose number doesn't change. -/
@[specialize] def forGroups (continues : Glyph → Glyph → Bool) (change : Nat → Nat → Buffer → Buffer) : Buffer :=
  go 0 buffer.glyphs.size buffer
where
  @[specialize] go (start : Nat) (count : Nat) (buffer : Buffer) : Buffer :=
    if start < count then
      let stop := buffer.groupEnd continues start
      go stop count (change start stop buffer)
    else buffer
  termination_by count - start
  decreasing_by have := buffer.le_groupEnd_go continues (start + 1); simp only [groupEnd]; omega

/-- Turns the order of some glyphs around, and of their positions. -/
def reverseRange (start stop : Nat) : Buffer :=
  let turn {α} (things : Array α) : Array α :=
    ((stop - start) / 2).fold (init := things) fun i _ things => things.swapIfInBounds (start + i) (stop - 1 - i)
  { buffer with glyphs := turn buffer.glyphs, positions := if buffer.positions.isEmpty then #[] else turn buffer.positions }

def reverse : Buffer := buffer.reverseRange 0 buffer.glyphs.size

/-- Turns the order of the groups around, but not that inside them. -/
@[specialize] def reverseGroups (continues : Glyph → Glyph → Bool) : Buffer :=
  (buffer.forGroups continues fun start stop buffer => buffer.reverseRange start stop).reverse

end Buffer

end Font.OpenType
