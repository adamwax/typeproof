import Font.OpenType.Buffer

/-! How lookups find the glyphs that they apply to, among others that they pass over. -/

namespace Font.OpenType

open Pdf (word16)

/-- What a lookup passes over while it searches for glyphs, and which ones it can't take. -/
structure Matcher where
  /-- The properties of the lookup. -/
  props : UInt32
  /-- Glyphs without any of these bits don't match. -/
  mask : UInt32
  passesNonJoiners : Bool
  passesJoiners : Bool
  passesHidden : Bool
  staysInSyllable : Bool
deriving Inhabited

abbrev Shaping := StateM Buffer

/-- What it takes to apply a lookup besides the text. -/
structure Context where
  definitions : Definitions
  table : FeatureTable
  isPositioning : Bool
  mask : UInt32
  /-- Whether the features leave it to the lookup to pass over joiners and non-joiners. -/
  passesJoiners : Bool
  passesNonJoiners : Bool
  staysInSyllable : Bool
  isRandom : Bool
  /-- For the glyphs that the lookup is about. -/
  input : Matcher := default
  /-- For those around them. -/
  surroundings : Matcher := default

/-- The context for a lookup with such properties. -/
def Context.withProps (context : Context) (props : UInt32) : Context :=
  let { isPositioning, .. } := context
  let input : Matcher := {
    props, mask := context.mask, passesNonJoiners := isPositioning, passesJoiners := context.passesJoiners
    passesHidden := isPositioning, staysInSyllable := !isPositioning && context.staysInSyllable }
  { context with
    input
    surroundings := { input with
      mask := 0xFFFFFFFF, passesNonJoiners := isPositioning || context.passesNonJoiners, passesJoiners := true } }

/-- Whether a lookup with such properties sees a glyph. -/
def Definitions.shows (definitions : Definitions) (props : UInt32) (glyph : Glyph) : Bool :=
  if glyph.props.toUInt32 &&& props &&& LookupFlag.ignored != 0 then false
  else if !glyph.isMark then true
  else if props &&& LookupFlag.useMarkSet != 0 then
    (coverage? definitions.data (definitions.markSets.getD (props >>> 16).toNat definitions.data.size) glyph.id).isSome
  else props &&& LookupFlag.markClass == 0 || props &&& LookupFlag.markClass == (glyph.props &&& GlyphProps.markClass).toUInt32

namespace Matcher

inductive Meeting where
  | found | passed | blocked

/-- Whether a glyph is the one that's searched for, or can be passed over. `fits` is also told whether it could be. -/
@[inline] def meet (matcher : Matcher) (definitions : Definitions) (syllable : UInt8) (fits : Glyph → Bool → Bool)
    (glyph : Glyph) : Meeting :=
  if !definitions.shows matcher.props glyph then .passed
  else
    let isPassable := glyph.isIgnorable && (matcher.passesNonJoiners || !glyph.has CharFlag.nonJoiner)
      && (matcher.passesJoiners || !glyph.has CharFlag.joiner) && (matcher.passesHidden || !glyph.has CharFlag.hidden)
    if glyph.mask &&& matcher.mask != 0
        && !(matcher.staysInSyllable && syllable != 0 && syllable != glyph.syllable) && fits glyph isPassable then .found
    else if isPassable then .passed
    else .blocked

variable (matcher : Matcher) (definitions : Definitions) (buffer : Buffer) (fits : Glyph → Bool → Bool)

/-- Finds the first glyph from `i` on that fits, if nothing blocks the way. -/
@[specialize fits] def forward (i : Nat) : Option Nat :=
  go buffer.current.syllable i
where
  @[specialize fits] go (syllable : UInt8) (i : Nat) : Option Nat :=
    if i < buffer.glyphs.size then
      match matcher.meet definitions syllable fits (buffer.at_ i) with
      | .found => some i
      | .passed => go syllable (i + 1)
      | .blocked => none
    else none
  termination_by buffer.glyphs.size - i

/-- Finds the last glyph before `i` that fits, if nothing blocks the way. -/
@[specialize fits] def back (i : Nat) : Option Nat :=
  go buffer.current.syllable i
where
  @[specialize fits] go (syllable : UInt8) : Nat → Option Nat
    | 0 => none
    | i + 1 =>
      match matcher.meet definitions syllable fits (buffer.at_ i) with
      | .found => some i
      | .passed => go syllable i
      | .blocked => none

end Matcher

/-- What the values in a rule stand for. -/
inductive Meaning where
  | glyphs
  /-- Classes that the table at this position puts glyphs in. -/
  | classes (table : Nat)
  /-- The positions of lists of glyphs, seen from here. -/
  | lists (base : Nat)

/-- Glyphs in a row, as a rule describes them. -/
structure Row where
  count : Nat
  /-- The position of the first value. -/
  position : Nat
  meaning : Meaning

/-- Whether a glyph can be the `i`th in the row. -/
@[inline] def Row.fits (data : ByteArray) (row : Row) (i : Nat) (id : GlyphId) : Bool :=
  let field := row.position + 2 * i
  match row.meaning with
  | .glyphs => word16 data field == id.toNat
  | .classes table => classOf data table id == word16 data field
  | .lists base => (coverage? data (follow data base field) id).isSome

/-- The most glyphs that a rule may have in its row. -/
def longestRow : Nat := 64

/-- A rule of a contextual lookup. -/
structure Rule where
  /-- The glyphs before, from the last to the first. -/
  before : Row
  /-- How many glyphs the rule is about. The row has all of them but the first. -/
  count : Nat
  input : Row
  after : Row
  /-- The number of lookups that it applies, and their position. -/
  lookups : Nat × Nat

namespace Rule

/-- Reads a rule for glyphs in a row. -/
private def simple (data : ByteArray) (position : Nat) (meaning : Meaning) : Rule :=
  let count := word16 data position
  let input := { count := count - 1, position := position + 4, meaning }
  { count, input
    before := { count := 0, position, meaning }
    after := { count := 0, position, meaning }
    lookups := (word16 data (position + 2), position + 4 + 2 * (count - 1)) }

/-- Reads a rule that also describes the glyphs around the row. `known` is how many glyphs of the row it leaves out. -/
private def chained (data : ByteArray) (position known : Nat) (before input after : Meaning) : Rule :=
  let before := { count := word16 data position, position := position + 2, meaning := before : Row }
  let position := position + 2 + 2 * before.count
  let count := word16 data position
  let input := { count := count - 1, position := position + 4 - 2 * known, meaning := input : Row }
  let position := position + 2 + 2 * (count - known)
  let after := { count := word16 data position, position := position + 2, meaning := after : Row }
  let position := position + 2 + 2 * after.count
  { before, count, input, after, lookups := (word16 data position, position + 2) }

/-- Tries the rules of a contextual lookup for a glyph, until one of them holds. `index` is the glyph's place in the
list of those that the lookup is about. -/
@[specialize] def any {m : Type → Type} [Monad m] (data : ByteArray) (subtable : Subtable) (first : GlyphId)
    (index : Nat) (holds : Rule → m Bool) : m Bool := do
  let { action, position, format, .. } := subtable
  let isChain := action == .chain
  let inSet (list index : Nat) (read : Nat → Rule) : m Bool := do
    let set := followNth data position list index
    for i in [0:word16 data set] do
      if ← holds (read (follow data set (set + 2 + 2 * i))) then return true
    return false
  match format with
  | 1 =>
    inSet (position + 4) index fun rule => if isChain then chained data rule 1 .glyphs .glyphs .glyphs else simple data rule .glyphs
  | 2 =>
    let classes (field : Nat) : Nat := follow data position (position + field)
    if isChain then
      let input := classes 6
      inSet (position + 10) (classOf data input first) fun rule =>
        chained data rule 1 (.classes (classes 4)) (.classes input) (.classes (classes 8))
    else
      let input := classes 4
      inSet (position + 6) (classOf data input first) fun rule => simple data rule (.classes input)
  | _ =>
    let lists := Meaning.lists position
    if isChain then holds (chained data (position + 2) 0 lists lists lists)
    else
      let count := word16 data (position + 2)
      let none := { count := 0, position, meaning := lists : Row }
      holds {
        before := none, count, after := none
        input := { count := count - 1, position := position + 8, meaning := lists }
        lookups := (word16 data (position + 4), position + 6 + 2 * count) }

end Rule

/-- The glyphs that a lookup applies to. -/
structure Match where
  positions : Array Nat
  /-- The position after the last of them. -/
  stop : Nat
  /-- How many glyphs they are themselves put together from. -/
  parts : Nat

namespace Context

/-- Finds the glyphs of a row that starts with the next one. -/
@[specialize fits] def matchInput (context : Context) (buffer : Buffer) (count : Nat) (fits : Nat → GlyphId → Bool) :
    Option Match :=
  if count > longestRow then none
  else go 1 { positions := #[buffer.next], stop := buffer.next + 1, parts := first.partCount.toNat }
where
  first : Glyph := buffer.current
  @[specialize fits] go (i : Nat) (found : Match) : Option Match :=
    if i < count then
      match context.input.forward context.definitions buffer (fun glyph _ => fits (i - 1) glyph.id) found.stop with
      | none => none
      | some position =>
        let glyph := buffer.at_ position
        let isTogether :=
          if first.ligatureId != 0 && first.ligaturePart != 0 then
            first.ligatureId == glyph.ligatureId && first.ligaturePart == glyph.ligaturePart || isOnPassedLigature
          else glyph.ligatureId == 0 || glyph.ligaturePart == 0 || glyph.ligatureId == first.ligatureId
        if isTogether then
          go (i + 1) {
            positions := found.positions.push position, stop := position + 1
            parts := found.parts + glyph.partCount.toNat }
        else none
    else some found
  termination_by count - i
  /-- Marks can become one although they stand at different parts of a ligature, if the lookup passes over it. -/
  isOnPassedLigature : Bool :=
    !context.isPositioning && passesLigature buffer.done
  passesLigature : Nat → Bool
    | 0 => false
    | i + 1 =>
      let glyph := buffer.at_ i
      if glyph.ligatureId != first.ligatureId then false
      else if glyph.ligaturePart == 0 then !context.definitions.shows context.input.props glyph
      else passesLigature i

/-- What the second glyph of a row must be, so that most rules can be passed over quickly. It's `none` if the row could
also pass over that glyph, and no glyph at all if there is none. -/
def second? (context : Context) (buffer : Buffer) : Option GlyphId :=
  let { input, definitions, .. } := context
  match input.forward definitions buffer (fun _ _ => true) (buffer.next + 1) with
  | none => some 0xFFFFFFFF
  | some i =>
    let glyph := buffer.at_ i
    if glyph.isIgnorable then none else some glyph.id

/-- Whether the glyphs before those that are still to come are as a row describes them, from the last to the first. -/
def matchBefore (context : Context) (buffer : Buffer) (row : Row) : Bool :=
  go 0 buffer.done
where
  go (i stop : Nat) : Bool :=
    if i < row.count then
      match context.surroundings.back context.definitions buffer
          (fun glyph _ => row.fits context.table.data i glyph.id) stop with
      | some position => go (i + 1) position
      | none => false
    else true
  termination_by row.count - i

/-- Whether the glyphs from `start` on are as a row describes them. -/
def matchAfter (context : Context) (buffer : Buffer) (row : Row) (start : Nat) : Bool :=
  go 0 start
where
  go (i start : Nat) : Bool :=
    if i < row.count then
      match context.surroundings.forward context.definitions buffer
          (fun glyph _ => row.fits context.table.data i glyph.id) start with
      | some position => go (i + 1) (position + 1)
      | none => false
    else true
  termination_by row.count - i

/-- Finds the glyphs that a rule is about, if it holds for the next one. -/
def matchRule (context : Context) (buffer : Buffer) (rule : Rule) : Option Match := do
  let found ← context.matchInput buffer rule.count fun i id => rule.input.fits context.table.data i id
  guard (context.matchAfter buffer rule.after found.stop && context.matchBefore buffer rule.before)
  return if rule.count == 0 then { found with positions := #[] } else found

/-- Applies the lookups of a rule to the glyphs that it's about. A lookup may change how many glyphs there are, and then
the positions of those after it are only guessed: new glyphs are taken to follow the one that the lookup was applied
to, and so are those that are gone. -/
def applyRule (context : Context) (recurse : Nat → Shaping Bool) (rule : Rule) (found : Match) : Shaping Unit := do
  let start ← get
  let output (position : Nat) : Nat := position - start.next + start.done
  let mut positions := found.positions.map output
  let mut stop : Int := output found.stop
  for i in [0:rule.lookups.1] do
    let record := rule.lookups.2 + 4 * i
    let place := word16 context.table.data record
    let some position := positions[place]? | continue
    let length := (← get).length
    if position ≥ length then continue
    modify (·.moveTo position)
    unless ← recurse (word16 context.table.data (record + 2)) do continue
    let mut change : Int := (← get).length - length
    if change == 0 then continue
    stop := stop + change
    if stop < position then
      change := change + (position - stop)
      stop := position
    if change > 0 && change.toNat + positions.size > longestRow then break
    let kept := positions.extract 0 (place + 1)
    let added := Array.ofFn (n := change.toNat) fun j => position + j + 1
    let removed := min (-change).toNat (positions.size - (place + 1))
    let shift : Int := if change > 0 then change else -removed
    let moved := (positions.extract (place + 1 + removed) positions.size).map fun (position : Nat) => (position + shift : Int).toNat
    positions := kept ++ added ++ moved
  modify (·.moveTo stop.toNat)

/-- Applies a contextual lookup to the next glyph. -/
def applyRules (context : Context) (recurse : Nat → Shaping Bool) (subtable : Subtable) (index : Nat) : Shaping Bool := do
  Rule.any context.table.data subtable (← get).current.id index fun rule => do
    match context.matchRule (← get) rule with
    | some found =>
      context.applyRule recurse rule found
      return true
    | none => return false

end Context

end Font.OpenType
