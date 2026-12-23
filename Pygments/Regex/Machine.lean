import Pygments.Regex.Expression

/-!
# Matching

An expression becomes a graph of steps, each of which knows the next one. Wherever there is a choice, the machine puts the
other way aside, and comes back to it when a step fails. Most choices are none, because the next character already decides:
`Start` says for a step what it can begin with.

Every step takes some of the fuel. Python can need exponentially many of them for some expressions, and would go on forever.
-/

namespace Pygments

/-- What a match can begin with. -/
structure Start where
  /-- The bits of ASCII, as in `CharSet`. -/
  low : UInt64 := 0
  high : UInt64 := 0
  /-- Whether it can be another character. -/
  others : Bool := false
  /-- Whether the text can be at its end. -/
  atEnd : Bool := false

namespace Start

def anything : Start := { low := ~~~0, high := ~~~0, others := true, atEnd := true }

def ofSet (set : CharSet) : Start := { low := set.low, high := set.high, others := set.hasOthers }

def either (first second : Start) : Start where
  low := first.low ||| second.low
  high := first.high ||| second.high
  others := first.others || second.others
  atEnd := first.atEnd || second.atEnd

def both (first second : Start) : Start where
  low := first.low &&& second.low
  high := first.high &&& second.high
  others := first.others && second.others
  atEnd := first.atEnd && second.atEnd

/-- Whether a match can begin at a position. -/
@[inline] def admits (start : Start) (text : String) (position : Nat) : Bool :=
  if h : position < text.utf8ByteSize then
    let byte := text.getUTF8Byte ⟨position⟩ h
    if byte < 128 then CharSet.hasBit start.low start.high byte else start.others
  else start.atEnd

end Start

/-- Where each group has matched: the first position and the last, both plus one, or zeros. -/
abbrev Groups := Array Nat

/-- The positions of a group, if it has matched. -/
def Groups.get? (groups : Groups) (number : Nat) : Option (Nat × Nat) :=
  let start := groups.getD (2 * number - 2) 0
  let stop := groups.getD (2 * number - 1) 0
  if start == 0 || stop == 0 then none else some (start - 1, stop - 1)

inductive Step where
  /-- The match is complete. -/
  | done
  | fail
  | literal (text : String) (next : Step)
  | one (set : CharSet) (next : Step)
  /-- Characters of a set, as many as there are, but at most `least + more`. If the rest fails, there can be fewer. -/
  | many (set : CharSet) (least more : Nat) (start : Start) (next : Step)
  /-- Characters of a set, as few as the rest needs. -/
  | few (set : CharSet) (least more : Nat) (start : Start) (next : Step)
  /-- Characters of a set, never fewer than there are. -/
  | all (set : CharSet) (least more : Nat) (next : Step)
  | either (choices : List (Start × Step))
  | mark (index : Nat) (next : Step)
  | again (number : Nat) (ignoresCase : Bool) (next : Step)
  | check (place : Place) (next : Step)
  /-- Whether the character before, or the next one, is in a set. -/
  | near (isBefore isNegated : Bool) (set : CharSet) (next : Step)
  | ahead (isNegated : Bool) (inner next : Step)
  | behind (isNegated : Bool) (width : Nat) (inner next : Step)
  | once (inner next : Step)
  | ifGroup (number : Nat) (yes no : Step)
  /-- Repeats steps that end with `repeat`. -/
  | loop (least : Nat) (most? : Option Nat) (prefersMore : Bool) (innerStart : Start) (inner : Step) (start : Start) (next : Step)
  | repeat
deriving Inhabited

/-- The loops that the machine is in, the innermost first. -/
inductive Loops where
  | none
  /-- A loop, how often its steps have been done, and where they started the last time. -/
  | within (loop : Step) (count : Nat) (last? : Option Nat) (outer : Loops)

/-- What to try when a step fails, the latest first. -/
inductive Choices where
  | none
  | step (step : Step) (position : Nat) (groups : Groups) (loops : Loops) (others : Choices)
  /-- Fewer characters, down to a position. -/
  | fewer (least position : Nat) (start : Start) (next : Step) (groups : Groups) (loops : Loops) (others : Choices)
  /-- More characters of a set, up to a number. -/
  | more (set : CharSet) (count position : Nat) (start : Start) (next : Step) (groups : Groups) (loops : Loops) (others : Choices)

inductive Result where
  | found (stop : Nat) (groups : Groups) (fuel : Nat)
  /-- There is no match, or no fuel is left. -/
  | missed (fuel : Nat)
deriving Inhabited

/-! ## Texts -/

/-- The character at a position, unless the text ends there. -/
@[inline] private def charAt? (text : String) (position : Nat) : Option Char :=
  if h : (⟨position⟩ : String.Pos.Raw).atEnd text then none else some (String.Pos.Raw.get' text ⟨position⟩ h)

/-- The position after the character at another one if that is in a set, or else the same position. -/
@[inline] private def pass (set : CharSet) (text : String) (position : Nat) : Nat :=
  if h : position < text.utf8ByteSize then
    let byte := text.getUTF8Byte ⟨position⟩ h
    if byte < 128 then if CharSet.hasBit set.low set.high byte then position + 1 else position
    else
      let c := String.Pos.Raw.get text ⟨position⟩
      if set.others c then position + c.utf8Size else position
  else position

/-- Passes over characters in a set, up to a number of them. -/
private def passAll (set : CharSet) (text : String) (position : Nat) : (count : Nat) → Nat
  | 0 => position
  | count + 1 =>
    let next := pass set text position
    if next == position then position else passAll set text next count

/-- Passes over so many characters in a set, if they are there. -/
private def passExactly (set : CharSet) (text : String) (position : Nat) : (count : Nat) → Option Nat
  | 0 => position
  | count + 1 =>
    let next := pass set text position
    if next == position then none else passExactly set text next count

/-- The position before the character that ends at another one. -/
@[inline] private def before (text : String) (position : Nat) : Nat := (String.Pos.Raw.prev text ⟨position⟩).byteIdx

/-- The position so many characters back, unless the text starts after it. -/
private def back? (text : String) (position : Nat) : (count : Nat) → Option Nat
  | 0 => position
  | count + 1 => if position == 0 then none else back? text (before text position) count

/-- The last position not before `least` where the next step can begin. -/
private partial def lastStart? (start : Start) (text : String) (least position : Nat) : Option Nat :=
  if start.admits text position then position
  else if position <= least then none
  else lastStart? start text least (before text position)

/-- The first position from which the next step can begin after characters of a set, and how many more of them there can be. -/
private def firstStart? (set : CharSet) (start : Start) (text : String) (position : Nat) : (count : Nat) → Option (Nat × Nat)
  | 0 => if start.admits text position then some (position, 0) else none
  | count + 1 =>
    if start.admits text position then some (position, count + 1)
    else
      let next := pass set text position
      if next == position then none else firstStart? set start text next count

/-- Whether a text has the bytes of another one at a position. `count` of them are left. -/
private def hasAt (text expected : String) (position : Nat) : (count : Nat) → Bool
  | 0 => true
  | count + 1 =>
    let offset := expected.utf8ByteSize - (count + 1)
    if h : position + offset < text.utf8ByteSize ∧ offset < expected.utf8ByteSize then
      text.getUTF8Byte ⟨position + offset⟩ h.1 == expected.getUTF8Byte ⟨offset⟩ h.2 && hasAt text expected position count
    else false

private def isWordAt (text : String) (position : Nat) : Bool := (charAt? text position).any CharSet.word.contains

private def isWordBefore (text : String) (position : Nat) : Bool := position > 0 && isWordAt text (before text position)

private def isNewlineAt (text : String) (position : Nat) : Bool := charAt? text position == some '\n'

private def Place.matches (place : Place) (text : String) (position : Nat) : Bool :=
  let isAtEnd := position == text.utf8ByteSize
  match place with
  | .textStart => position == 0
  | .textEnd => isAtEnd
  | .lineStart => position == 0 || isNewlineAt text (position - 1)
  | .lineEnd => isAtEnd || isNewlineAt text position
  | .lastLineEnd => isAtEnd || position + 1 == text.utf8ByteSize && isNewlineAt text position
  | .wordEdge => isWordBefore text position != isWordAt text position
  | .noWordEdge => isWordBefore text position == isWordAt text position

/-- The position after a text that is the same as another one apart from its case. -/
private partial def passSame? (text : String) (start stop position : Nat) : Option Nat := do
  if start == stop then return position
  let expected ← charAt? text start
  let c ← charAt? text position
  guard ((CharSet.variants expected).contains c)
  passSame? text (start + expected.utf8Size) stop (position + c.utf8Size)

/-! ## The machine -/

/-- Does a step, and then what follows from it. -/
partial def Step.run (step : Step) (text : String) (position : Nat) (groups : Groups) (loops : Loops) (choices : Choices)
    (fuel : Nat) : Result :=
  if fuel == 0 then .missed 0 else
  let fuel := fuel - 1
  match step with
  | .done => .found position groups fuel
  | .fail =>
    match choices with
    | .none => .missed fuel
    | .step step position groups loops others => step.run text position groups loops others fuel
    | .fewer least position start next groups loops others =>
      match lastStart? start text least position with
      | none => fail.run text position groups loops others fuel
      | some position =>
        let others := if position > least then .fewer least (before text position) start next groups loops others else others
        next.run text position groups loops others fuel
    | .more set count position start next groups loops others =>
      let after := pass set text position
      if count == 0 || after == position then fail.run text position groups loops others fuel else
      match firstStart? set start text after (count - 1) with
      | none => fail.run text position groups loops others fuel
      | some (position, count) => next.run text position groups loops (.more set count position start next groups loops others) fuel
  | .literal expected next =>
    if hasAt text expected position expected.utf8ByteSize then
      next.run text (position + expected.utf8ByteSize) groups loops choices fuel
    else fail.run text position groups loops choices fuel
  | .one set next =>
    let after := pass set text position
    if after == position then fail.run text position groups loops choices fuel
    else next.run text after groups loops choices fuel
  | .many set least more start next =>
    match passExactly set text position least with
    | none => fail.run text position groups loops choices fuel
    | some least =>
      let last := passAll set text least more
      let fuel := fuel - (last - position) / 8
      match lastStart? start text least last with
      | none => fail.run text position groups loops choices fuel
      | some position =>
        let choices := if position > least then .fewer least (before text position) start next groups loops choices else choices
        next.run text position groups loops choices fuel
  | .few set least more start next =>
    match (passExactly set text position least).bind (firstStart? set start text · more) with
    | none => fail.run text position groups loops choices fuel
    | some (after, count) =>
      next.run text after groups loops (.more set count after start next groups loops choices) (fuel - (after - position) / 8)
  | .all set least more next =>
    match passExactly set text position least with
    | none => fail.run text position groups loops choices fuel
    | some least => next.run text (passAll set text least more) groups loops choices fuel
  | .either options =>
    match options.dropWhile (!·.1.admits text position) with
    | [] => fail.run text position groups loops choices fuel
    | (_, step) :: options =>
      let options := options.dropWhile (!·.1.admits text position)
      let choices := if options.isEmpty then choices else .step (.either options) position groups loops choices
      step.run text position groups loops choices fuel
  | .mark index next => next.run text position (groups.set! index (position + 1)) loops choices fuel
  | .again number ignoresCase next =>
    let after? := do
      let (start, stop) ← groups.get? number
      if ignoresCase then passSame? text start stop position
      else
        let expected := String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩
        guard (hasAt text expected position expected.utf8ByteSize)
        return position + (stop - start)
    match after? with
    | none => fail.run text position groups loops choices fuel
    | some after => next.run text after groups loops choices (fuel - (after - position) / 8)
  | .check place next =>
    (if place.matches text position then next else fail).run text position groups loops choices fuel
  | .near isBefore isNegated set next =>
    let place := if isBefore then before text position else position
    let isIn := (!isBefore || position > 0) && (charAt? text place).any set.contains
    (if isIn != isNegated then next else fail).run text position groups loops choices fuel
  | .ahead isNegated inner next =>
    match inner.run text position groups .none .none fuel with
    | .found _ groups' fuel =>
      if isNegated then fail.run text position groups loops choices fuel else next.run text position groups' loops choices fuel
    | .missed fuel => (if isNegated then next else fail).run text position groups loops choices fuel
  | .behind isNegated width inner next =>
    let result := match back? text position width with
      | none => Result.missed fuel
      | some start => inner.run text start groups .none .none fuel
    match result with
    | .found _ groups' fuel =>
      if isNegated then fail.run text position groups loops choices fuel else next.run text position groups' loops choices fuel
    | .missed fuel => (if isNegated then next else fail).run text position groups loops choices fuel
  | .once inner next =>
    match inner.run text position groups .none .none fuel with
    | .found position groups fuel => next.run text position groups loops choices fuel
    | .missed fuel => fail.run text position groups loops choices fuel
  | .ifGroup number yes no =>
    (if (groups.get? number).isSome then yes else no).run text position groups loops choices fuel
  | .loop .. => Step.repeat.run text position groups (.within step 0 none loops) choices fuel
  | .repeat =>
    match loops with
    | .within loop@(.loop least most? prefersMore innerStart inner start next) count last? outer =>
      if count < least then
        inner.run text position groups (.within loop (count + 1) last? outer) choices fuel
      else
        -- Steps that matched nothing are not done again, because they would do so forever.
        let canRepeat := most?.all (count < ·) && last? != some position && innerStart.admits text position
        let canEnd := start.admits text position
        let within := Loops.within loop (count + 1) (some position) outer
        if !canRepeat then (if canEnd then next else fail).run text position groups outer choices fuel
        else if !canEnd then inner.run text position groups within choices fuel
        else if prefersMore then inner.run text position groups within (.step next position groups outer choices) fuel
        else next.run text position groups outer (.step inner position groups within choices) fuel
    | _ => .missed fuel

/-! ## From expressions to steps -/

/-- A step with what it can begin with. -/
private structure Part where
  start : Start := .anything
  step : Step := .done

/-- What an expression can begin with if something else comes after it. It can be more than what is really possible. -/
private partial def Expression.start (expression : Expression) (next : Start) : Start :=
  match expression with
  | .literal text => text.toList.head?.elim next fun c => .ofSet (.ofChar c)
  | .one set => .ofSet set
  | .sequence parts => parts.foldr (·.start ·) next
  | .either choices => choices.foldl (fun start choice => start.either (choice.start next)) {}
  | .group _ inner | .once inner => inner.start next
  | .again .. => .anything
  | .repeated least _ _ inner => if least == 0 then (inner.start next).either next else inner.start next
  | .place _ | .ahead .. | .behind .. => next
  | .ifGroup _ yes no => (yes.start next).either (no.start next)

mutual

/-- The step for an expression, after which another one is next. -/
private partial def Expression.compile (expression : Expression) (next : Part) : Part :=
  match expression with
  | .literal text =>
    match text.toList with
    | [] => next
    | c :: _ => { start := .ofSet (.ofChar c), step := .literal text next.step }
  | .one set => { start := .ofSet set, step := .one set next.step }
  | .sequence parts => parts.foldr (·.compile ·) next
  | .either choices =>
    let parts := choices.map (·.compile next)
    { start := parts.foldl (fun start part => start.either part.start) {}, step := .either (parts.map fun part => (part.start, part.step)) }
  | .group number inner =>
    let close := { next with step := .mark (2 * number - 1) next.step }
    let inner := inner.compile close
    { inner with step := .mark (2 * number - 2) inner.step }
  | .again number ignoresCase => { step := .again number ignoresCase next.step }
  | .repeated least most? greed inner => repeated least most? greed inner next
  | .place place => { next with step := .check place next.step }
  | .ahead isNegated inner =>
    match inner.single? with
    | some set => { start := if isNegated then next.start else next.start.both (.ofSet set), step := .near false isNegated set next.step }
    | none =>
      let inner := inner.compile {}
      { start := if isNegated then next.start else next.start.both inner.start, step := .ahead isNegated inner.step next.step }
  | .behind isNegated width inner =>
    match inner.single? with
    | some set => { next with step := .near true isNegated set next.step }
    | none => { next with step := .behind isNegated width (inner.compile {}).step next.step }
  | .once inner =>
    let inner := inner.compile {}
    { inner with step := .once inner.step next.step }
  | .ifGroup number yes no =>
    let (yes, no) := (yes.compile next, no.compile next)
    { start := yes.start.either no.start, step := .ifGroup number yes.step no.step }

private partial def repeated (least : Nat) (most? : Option Nat) (greed : Greed) (inner : Expression) (next : Part) : Part :=
  -- No text has more characters than this.
  let more := most?.elim (2 ^ 62) (· - least)
  let start (inner : Start) := if least == 0 then inner.either next.start else inner
  if greed == .all then
    match inner.single? with
    | some set => { start := start (.ofSet set), step := .all set least more next.step }
    | none => (Expression.once (.repeated least most? .most inner)).compile next
  else if most? == some 0 then next
  else match inner.single? with
    | some set =>
      { start := start (.ofSet set)
        step := if greed == .most then .many set least more next.start next.step else .few set least more next.start next.step }
    | none =>
      if least == 0 && most? == some 1 then
        let inner := inner.compile next
        let choices := [(inner.start, inner.step), (next.start, next.step)]
        { start := start inner.start, step := .either (if greed == .most then choices else choices.reverse) }
      else
        -- After the steps, they can begin again or the next one can.
        let inner := inner.compile { start := (inner.start next.start).either next.start, step := .repeat }
        { start := start inner.start
          step := .loop least most? (greed == .most) inner.start inner.step next.start next.step }

end

/-! ## Regular expressions -/

structure Regex where
  start : Start
  step : Step
  groups : Nat
  names : List (String × Nat)

structure Match where
  start : Nat
  stop : Nat
  groups : Groups := #[]

namespace Regex

def ofExpression (parsed : Parsed) : Regex :=
  let { start, step } := parsed.expression.compile {}
  { start, step, groups := parsed.groups, names := parsed.names }

def parse (pattern : String) (flags : Parser.Flags := {}) : Except String Regex :=
  return ofExpression (← Expression.parse pattern flags)

/-- Matches at a position of a text. Also returns how much fuel is left. -/
def matchAt (regex : Regex) (text : String) (position fuel : Nat) : Option Match × Nat :=
  if !regex.start.admits text position then (none, fuel) else
  match regex.step.run text position (.replicate (2 * regex.groups) 0) .none .none fuel with
  | .found stop groups fuel => (some { start := position, stop, groups }, fuel)
  | .missed fuel => (none, fuel)

end Regex

end Pygments
