import Collab.Message

/-!
Finds the words of a comment again after they were deleted, wherever they have come back.

A comment in a wrong place is worse than one without a place. So words only count if they are part of what an edit has just
brought, if enough of what stood around them before is there again, and if no other place is nearly as good, or was when they
went.
-/

namespace Collab

/-- Words of a text, with some of what stands before and after them. -/
structure Excerpt where
  before : String
  words : String
  after : String
  /-- How many bytes of that also stand around the same words at another place of the text, if they are at another place. -/
  rival : Option Nat := none
deriving Repr, BEq, DecidableEq, Inhabited

namespace Excerpt

/-- How many characters are remembered on either side of the words. Figures and tables often begin with the same lines. -/
def margin : Nat := 200

/-- How many bytes at the end of `before` stand right before `index`. -/
private def agreeingBefore (before bytes : ByteArray) (index : Nat) : Nat :=
  go before.size index
where
  go : Nat → Nat → Nat
    | left + 1, index + 1 => if before[left]! == bytes[index]! then go left index else before.size - (left + 1)
    | left, _ => before.size - left

/-- How many bytes at the start of `after` stand at `index`. -/
private def agreeingAfter (after bytes : ByteArray) (index : Nat) : Nat :=
  go after.size
where
  go : Nat → Nat
    | 0 => after.size
    | left + 1 =>
      let passed := after.size - (left + 1)
      if index + passed < bytes.size && after[passed]! == bytes[index + passed]! then go left else passed

/-- Goes through the places from `first` to `last` at which some words begin. There is at least one byte of them. -/
@[specialize] private def foldPlaces {β : Type} (words bytes : ByteArray) (first last : Nat) (init : β)
    (step : β → Nat → β) : β :=
  (min (last + 1) bytes.size - first).fold (init := init) fun offset _ found =>
    let index := first + offset
    if bytes[index]! == words[0]! && agreeingAfter words bytes index == words.size then step found index else found

def of (text : Text) (span : Span) : Excerpt :=
  let before := text.slice { start := span.start - margin, stop := span.start }
  let words := text.slice span
  let after := text.slice { start := span.stop, stop := span.stop + margin }
  let (head, tail, all) := (before.toUTF8, after.toUTF8, text.toString.toUTF8)
  let own := (text.slice { start := 0, stop := span.start }).utf8ByteSize
  let rival := foldPlaces words.toUTF8 all 0 all.size none fun (rival : Option Nat) index =>
    if index = own then rival
    else some (max (rival.getD 0) (agreeingBefore head all index + agreeingAfter tail all (index + words.utf8ByteSize)))
  { before, words, after, rival }

/-- The words of a comment that are gone. -/
structure Sought where
  /-- Where they used to be. -/
  doc : DocId
  span : Span
  /-- What they may have been. The first of these that is somewhere decides. -/
  excerpts : List Excerpt
deriving Inhabited

/-- What an edit has made of a file. -/
structure News where
  doc : DocId
  text : Text
  replacements : List Replacement
deriving Inhabited

/-- Where words are again. -/
structure Found where
  doc : DocId
  span : Span
deriving Repr, BEq, DecidableEq, Inhabited

/-- How many bytes around words have to be the same as before. A place is better than others if there are as many more of
them. -/
private def enough : Nat := 12

/-- The shortest words, in bytes, that count at another place without anything around them. -/
private def shortest : Nat := 6

/-- A part of a file, with something new in it. All numbers count bytes of it. -/
private structure Stretch where
  bytes : ByteArray
  /-- Where what is new begins and ends. -/
  first : Nat
  last : Nat
  /-- Where the words used to be, if that is here. -/
  old : Option (Nat × Nat)

/-- How many bytes of an excerpt are in a stretch if its words are the ones at `index`, or `none` if they are not. -/
private def Stretch.worth? (stretch : Stretch) (before words after : ByteArray) (rival : Option Nat) (index : Nat) :
    Option Nat := do
  let { bytes, first, last, old } := stretch
  let stop := index + words.size
  let (left, right) := (agreeingBefore before bytes index, agreeingAfter after bytes stop)
  let isCertain := min enough (before.size + after.size) ≤ left + right
  let isBack := old.any fun (start, last) => index ≤ last && start ≤ stop
  -- What somebody pastes can be the words alone.
  let isAlone := min before.size (index - first) ≤ left && min after.size (last - stop) ≤ right && shortest ≤ words.size
  -- It can also be a copy of the same words from somewhere else.
  let isOwn := isBack || rival.all (· + enough ≤ left + right)
  guard (if first ≤ index && stop ≤ last then isOwn && (isCertain || isAlone) else isBack && isCertain)
  return left + words.size + right

/-- The best place for an excerpt so far. -/
private structure Best where
  found : Found
  worth : Nat
  /-- What the best of the other places is worth. -/
  second : Nat := 0

private def Best.add (best : Option Best) (found : Found) (worth : Nat) : Option Best :=
  match best with
  | some best =>
    if best.found == found then some best
    else if best.worth < worth then some { found, worth, second := best.worth }
    else some { best with second := max best.second worth }
  | none => some { found, worth }

private def isStart (byte : UInt8) : Bool := byte &&& 0xC0 != 0x80

/-- How many characters begin in the first `count` bytes. -/
private def charactersIn (bytes : ByteArray) (count : Nat) : Nat :=
  count.fold (init := 0) fun index _ found => if isStart bytes[index]! then found + 1 else found

/-- Looks at every place where the words of an excerpt could be again in one file. -/
private def Best.look (best : Option Best) (excerpt : Excerpt) (sought : Sought) (news : News) : Option Best :=
  let length := excerpt.words.length
  let (before, words, after) := (excerpt.before.toUTF8, excerpt.words.toUTF8, excerpt.after.toUTF8)
  let reach := length + margin
  news.replacements.foldl (init := best) fun best { place, come, .. } =>
    let isBack := sought.doc == news.doc && sought.span.start ≤ place + come && place ≤ sought.span.stop
    if come = 0 || !isBack && come < length then best
    else
      let start := place - reach
      let at' (position : Nat) : Nat := (news.text.slice { start, stop := position }).utf8ByteSize
      let stretch : Stretch := {
        bytes := (news.text.slice { start, stop := place + come + reach }).toUTF8
        first := at' place, last := at' (place + come)
        old := if isBack then some (at' sought.span.start, at' sought.span.stop) else none }
      foldPlaces words stretch.bytes (stretch.first - words.size) stretch.last best fun best index =>
        match stretch.worth? before words after excerpt.rival index with
        | some worth =>
          let start := start + charactersIn stretch.bytes index
          Best.add best { doc := news.doc, span := { start, stop := start + length } } worth
        | none => best

/-- Finds the words of a comment in what some edits have brought, unless it is not clear which ones they are. -/
def find? (sought : Sought) (news : List News) : Option Found := do
  let best ← sought.excerpts.findSome? fun excerpt =>
    if excerpt.words.isEmpty then none else news.foldl (Best.look · excerpt sought ·) none
  guard (best.second = 0 || best.second + enough ≤ best.worth)
  return best.found

end Excerpt

end Collab
