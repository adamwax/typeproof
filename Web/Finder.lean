import Web.Buffer
import Web.Change
import Web.Text

/-! Finding text in a document, and putting other text in its place. -/

namespace Web

/-- What someone looks for. -/
structure Question where
  query : String := ""
  matchCase : Bool := false
  wholeWord : Bool := false
deriving BEq, Repr, Inhabited

namespace Question

inductive Change where
  | type (query : String)
  | toggleCase
  | toggleWord
deriving Repr, Inhabited

def update (question : Question) : Change → Question
  | .type query => { question with query }
  | .toggleCase => { question with matchCase := !question.matchCase }
  | .toggleWord => { question with wholeWord := !question.wholeWord }

end Question

structure Finder extends Question where
  replacement : String := ""
  /-- Whether the field for a replacement is open. -/
  replacing : Bool := false
  /-- Where the query stands, as pairs of positions in order. -/
  found : Array (Nat × Nat) := #[]
  chosen : Option Nat := none
deriving BEq, Repr, Inhabited

namespace Finder

open Text (byteAt)

/-- The search stops after this many matches. -/
def limit : Nat := 10000

/-- Makes an ASCII capital small. -/
@[inline] def small (byte : UInt8) : UInt8 :=
  if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

/-- Whether a byte belongs to a word. Every letter outside ASCII counts. -/
def isWordByte (byte : UInt8) : Bool :=
  byte ≥ 128 || (97 ≤ small byte && small byte ≤ 122) || (48 ≤ byte && byte ≤ 57)

/-- Whether `needle` stands in `text` at the byte offset `index`. -/
def standsAt (text needle : String) (matchCase : Bool) (index : Nat) : Bool :=
  go 0
where
  go (offset : Nat) : Bool :=
    if inside : offset < needle.utf8ByteSize then
      let found := byteAt text (index + offset)
      let wanted := needle.getUTF8Byte ⟨offset⟩ inside
      (if matchCase then found == wanted else small found == small wanted) && go (offset + 1)
    else
      true
  termination_by needle.utf8ByteSize - offset

/-- Whether no word runs across either end of the bytes from `start` to `stop`. -/
def endsWords (text : String) (start stop : Nat) : Bool :=
  !(start > 0 && isWordByte (byteAt text (start - 1)) && isWordByte (byteAt text start)) &&
    !(isWordByte (byteAt text (stop - 1)) && isWordByte (byteAt text stop))

/-- Every place in `text` where the query stands, without overlaps. `position` is that of the first
character of `text`. -/
def search (finder : Finder) (text : String) (position : Nat := 0) : Array (Nat × Nat) :=
  let needle := finder.query
  if empty : needle.utf8ByteSize = 0 then #[]
  else go needle (Nat.pos_of_ne_zero empty) needle.length 0 position #[]
where
  go (needle : String) (filled : 0 < needle.utf8ByteSize) (length index position : Nat)
      (found : Array (Nat × Nat)) : Array (Nat × Nat) :=
    if inside : index < text.utf8ByteSize then
      if found.size ≥ limit then found
      else if text.getUTF8Byte ⟨index⟩ inside &&& 0xC0 == 0x80 then
        go needle filled length (index + 1) position found
      else if standsAt text needle finder.matchCase index &&
          (!finder.wholeWord || endsWords text index (index + needle.utf8ByteSize)) then
        go needle filled length (index + needle.utf8ByteSize) (position + length)
          (found.push (position, position + length))
      else
        go needle filled length (index + 1) (position + 1) found
    else
      found
  termination_by text.utf8ByteSize - index

/-- The first match from `position` on, starting over at the top if there is none. -/
def nextFrom (finder : Finder) (position : Nat) : Option Nat :=
  if finder.found.isEmpty then none
  else some <| (finder.found.findIdx? (·.1 ≥ position)).getD 0

/-- The last match that starts before `position`, starting over at the end if there is none. -/
def previousFrom (finder : Finder) (position : Nat) : Option Nat :=
  if finder.found.isEmpty then none
  else
    let before := (finder.found.findIdx? (·.1 ≥ position)).getD finder.found.size
    some <| (if before = 0 then finder.found.size else before) - 1

/-- The match to go on to from the caret. That is the one after the chosen match, unless the caret has
gone elsewhere since. -/
def after (finder : Finder) (caret : Nat) : Option Nat :=
  let next := finder.nextFrom caret
  if next == finder.chosen then next.map fun index => (index + 1) % finder.found.size else next

/-- Looks through the whole text again, and chooses the first match from `position` on. -/
def refresh (finder : Finder) (buffer : Buffer) (position : Nat) : Finder :=
  let finder := { finder with found := finder.search buffer.toString }
  { finder with chosen := finder.nextFrom position }

/-- Follows an edit by searching only the lines it touched. -/
def follow (finder : Finder) (before after : Buffer) (changes : Array Change) : Finder :=
  match changes[0]?, changes.back? with
  | some first, some last =>
    if finder.query.isEmpty then finder
    else
      let start := before.lineStart (before.lineAt first.start)
      let stop := before.lineEnd (before.lineAt last.stop)
      let shift (position : Nat) : Nat := position + after.length - before.length
      let earlier := finder.found.filter (·.1 < start)
      let later := (finder.found.filter (·.1 > stop)).map fun (a, b) => (shift a, shift b)
      let found := earlier ++ finder.search (after.slice start (shift stop)) start ++ later
      let chosen := finder.chosen.bind fun index => do
        let (position, _) ← finder.found[index]?
        found.findIdx? (·.1 == if position > stop then shift position else position)
      { finder with found, chosen }
  | _, _ => finder

/-- Where the chosen match starts and stops. -/
def chosenPlace (finder : Finder) : Option (Nat × Nat) := do
  finder.found[← finder.chosen]?

/-- What to change to replace the chosen match. -/
def replaceOne (finder : Finder) : Option Change := do
  let (start, stop) ← finder.chosenPlace
  return { start, stop, text := finder.replacement }

def replaceAll (finder : Finder) : Array Change :=
  finder.found.map fun (start, stop) => { start, stop, text := finder.replacement }

/-- Which match is chosen out of how many, in words. -/
def summary (finder : Finder) : String :=
  let count := finder.found.size
  if finder.query.isEmpty then ""
  else if count = 0 then "No matches"
  else
    let total := if count ≥ limit then s!"{limit}+" else toString count
    match finder.chosen with
    | some index => s!"{index + 1} of {total}"
    | none => total

end Finder

end Web
