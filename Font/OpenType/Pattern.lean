/-!
Patterns for syllables. They are regular expressions about the parts of a syllable, as the specifications for scripts
have them.
-/

namespace Font.OpenType

/-- What a row of parts can look like. Each part is given by its number. -/
inductive Pattern where
  | empty
  /-- One of several parts. -/
  | one (parts : List UInt8)
  /-- One pattern after the other. -/
  | both (first second : Pattern)
  | either (first second : Pattern)
  /-- A pattern as often as it fits, or not at all. -/
  | many (pattern : Pattern)

namespace Pattern

instance : Append Pattern := ⟨both⟩

instance : OrOp Pattern where
  or
    | one parts, one others => one (parts ++ others)
    | first, second => either first second

def maybe (pattern : Pattern) : Pattern := pattern ||| empty

/-- The places where a pattern names parts, and how they can follow each other. Sets of places are numbers with a bit
for each place. -/
private structure Places where
  parts : Array (List UInt8) := #[]
  first : Nat := 0
  last : Nat := 0
  /-- What can follow each place. -/
  next : Array Nat := #[]
  canBeEmpty : Bool := true

namespace Places

/-- Lets some places follow those that can be the last ones. -/
private def followedBy (places : Places) (others : Nat) : Array Nat :=
  places.next.mapIdx fun i next => if places.last.testBit i then next ||| others else next

/-- Puts the places of another pattern behind these. The result says of the other ones where they are now. -/
private def beside (places others : Places) : Places :=
  let shift (set : Nat) : Nat := set <<< places.parts.size
  { others with first := shift others.first, last := shift others.last, next := others.next.map shift }

private def ofPattern : Pattern → Places
  | empty => {}
  | one parts => { parts := #[parts], first := 1, last := 1, next := #[0], canBeEmpty := false }
  | both first second =>
    let first := ofPattern first
    let second := first.beside (ofPattern second)
    { parts := first.parts ++ second.parts
      first := if first.canBeEmpty then first.first ||| second.first else first.first
      last := if second.canBeEmpty then first.last ||| second.last else second.last
      next := first.followedBy second.first ++ second.next
      canBeEmpty := first.canBeEmpty && second.canBeEmpty }
  | either first second =>
    let first := ofPattern first
    let second := first.beside (ofPattern second)
    { parts := first.parts ++ second.parts
      first := first.first ||| second.first
      last := first.last ||| second.last
      next := first.next ++ second.next
      canBeEmpty := first.canBeEmpty || second.canBeEmpty }
  | many pattern =>
    let places := ofPattern pattern
    { places with next := places.followedBy places.first, canBeEmpty := true }

end Places

end Pattern

/-- A pattern that is ready to be compared with texts. -/
structure Matching where
  first : Nat
  last : Nat
  next : Array Nat
  /-- The places that each part fits. -/
  fitting : Array Nat

def Pattern.matching (pattern : Pattern) : Matching :=
  let { parts, first, last, next, .. } := Places.ofPattern pattern
  let count := (parts.map fun parts => parts.foldl (init := 0) fun most part => max most (part.toNat + 1)).foldl max 0
  { first, last, next
    fitting := .ofFn (n := count) fun part =>
      parts.size.fold (init := 0) fun i _ set => if parts[i].contains part.toNat.toUInt8 then set ||| 1 <<< i else set }

/-- The end of the longest row of parts from `start` on that fits, or `start` if none does. -/
def Matching.longest (matching : Matching) (parts : Array UInt8) (start : Nat) : Nat :=
  go matching.first start start
where
  /-- `places` can be next, and `stop` is the end of the longest row so far. -/
  go (places i stop : Nat) : Nat :=
    if h : i < parts.size then
      let here := places &&& matching.fitting.getD parts[i].toNat 0
      if here == 0 then stop
      else go (following here 0) (i + 1) (if here &&& matching.last == 0 then stop else i + 1)
    else stop
  termination_by parts.size - i
  /-- Adds what can follow any of some places. -/
  following (places found : Nat) : Nat :=
    if h : places = 0 then found
    else following (places - 1 <<< places.log2) (found ||| matching.next.getD places.log2 0)
  termination_by places
  decreasing_by
    rw [Nat.one_shiftLeft]
    exact Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.two_pow_pos _)

end Font.OpenType
