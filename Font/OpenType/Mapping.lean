import Font.OpenType.Tables
import Pdf.Inflate

/-!
# Mappings

The option `mapping=tex-text` names a file, `tex-text.tec`, that says how characters are replaced before a font sees them.
That's how `--` becomes a dash. TECkit makes such files, and describes them in its document `TECkit_Binary_Format`.
-/

namespace Font.OpenType

open Pdf (word16 word32)
open Pdf.Syntax (byteAt)

/-- A text after a mapping. -/
structure Mapped where
  text : Array UInt32
  /-- For each character, the place of the one in the old text that it comes from, or of the first if there are several. -/
  origins : Array Nat
deriving BEq, Inhabited, Repr

/-- A table that a mapping takes a text through. All positions are in the file. -/
private structure Pass where
  /-- Whether there is something about characters after the first 65536. -/
  hasPlanes : Bool
  /-- The tables that lead from a character to its entry in `entries`, and there. -/
  pages : Nat
  entries : Nat
  /-- The sets of characters that rules look for, and what they become. -/
  classes : Nat
  replacements : Nat
  /-- The lists of rules, and the rules themselves. -/
  lists : Nat
  rules : Nat

/-- What a `.tec` file does with a text. -/
structure Mapping where
  private mk ::
  private data : ByteArray
  private passes : Array Pass

namespace Mapping

/-! ## Rules -/

/-- Stands for what is before a text and after it. Rules can look for that. -/
private def outside : UInt32 := 0xFFFFFFFF

/-- The part of a rule that says which characters it is for. It works like a regular expression. -/
private structure Pattern where
  data : ByteArray
  pass : Pass
  /-- The position of the first element. -/
  elements : Nat
  /-- How many characters there are from where the rule applies to the end of the text, or to its start for what comes before. -/
  length : Nat
  /-- The character at a distance from there. -/
  charAt : Nat → UInt32

/-- What becomes of trying a pattern: the distance where the characters end that match. The state says for each element from which
distance to which it has matched. -/
private abbrev Trial := OptionT (StateM (Array (Nat × Nat))) Nat

/-- The characters of a class. -/
private def classMember (data : ByteArray) (pass : Pass) (table number i : Nat) : UInt32 :=
  let start := table + word32 data (table + 4 * number) + 4
  (if pass.hasPlanes then word32 data (start + 4 * i) else word16 data (start + 2 * i)).toUInt32

/-- The place of a character in a class. -/
private def classIndex? (data : ByteArray) (pass : Pass) (number : Nat) (char : UInt32) : Option Nat :=
  let count := word32 data (pass.classes + word32 data (pass.classes + 4 * number))
  search? count fun i =>
    let member := classMember data pass pass.classes number i
    if char < member then .lt else if member < char then .gt else .eq

namespace Pattern

/-- How many times an element has to match at least, and how many times it can. -/
private def times (pattern : Pattern) (i : Nat) : Nat × Nat :=
  let times := (byteAt pattern.data (pattern.elements + 4 * i)).toNat
  (times / 16, times % 16)

/-- Whether an element matches a character. -/
private def accepts (pattern : Pattern) (element : Nat) (char : UInt32) : Bool :=
  let { data, pass, .. } := pattern
  let kind := byteAt data (element + 1)
  let isFound :=
    if kind &&& 0x40 == 0 then char.toNat == word32 data element % 0x200000
    else match kind &&& 0x3F with
      | 1 => (classIndex? data pass (word16 data (element + 2)) char).isSome
      | 5 => char != outside
      | 6 => char == outside
      | _ => false
  isFound != (kind &&& 0x80 != 0)

mutual

/-- Matches the elements from `i` to `stop` with the characters from a distance on. Each one matches as often as it can. `rest` is
what has to match after them. If it doesn't, they are tried in other ways. -/
private partial def row (pattern : Pattern) (i stop distance : Nat) (rest : Nat → Trial) : Trial := do
  if i ≥ stop then return ← rest distance
  let { data, elements, charAt, .. } := pattern
  let element := elements + 4 * i
  let (least, most) := pattern.times i
  if byteAt data (element + 1) == 0x42 then
    let last := i + (byteAt data (element + 3)).toNat - 1
    pattern.group i last 0 distance distance fun distance => pattern.row (last + 1) stop distance rest
  else
    let count := ((List.range most).takeWhile fun more => pattern.accepts element (charAt (distance + more))).length
    guard (least ≤ count)
    -- All that comes after the text is the same place. So it can match any number of times.
    let place (count : Nat) : Nat := min (distance + count) (max distance (pattern.length + 1))
    -- TECkit copies all of these characters, even if the rest matches only with fewer.
    modify (·.setIfInBounds i (distance, place count))
    (List.range (place count + 1 - place least)).firstM fun fewer => pattern.row (i + 1) stop (place count - fewer) rest

/-- Goes on after the group from `i` to `last` has matched `count` times from the distance `first` on. -/
private partial def group (pattern : Pattern) (i last count first distance : Nat) (rest : Nat → Trial) : Trial :=
  let (least, most) := pattern.times i
  let stop : Trial := do
    modify (·.setIfInBounds i (first, distance))
    rest distance
  let again : Trial := do
    guard (count < most)
    modify fun spans => spans.mapIdx fun k span => if i < k && k < last then (0, 0) else span
    pattern.alternatives i last distance fun distance' =>
      -- What matches nothing once does so any number of times.
      if distance' == distance then stop else pattern.group i last (count + 1) first distance' rest
  again <|> (do guard (least ≤ count); stop)

/-- Matches one of the rows in the group that ends with the element `last`. `i` is the one before the first row that is still to
be tried. -/
private partial def alternatives (pattern : Pattern) (i last distance : Nat) (rest : Nat → Trial) : Trial :=
  let stop := i + (byteAt pattern.data (pattern.elements + 4 * i + 2)).toNat
  if i < stop && stop < last then pattern.row (i + 1) stop distance rest <|> pattern.alternatives stop last distance rest
  else pattern.row (i + 1) last distance rest

end

end Pattern

/-- Applies the rule at a position to the characters from `place` on. The answer has what they become and how many they are, if
the rule is for them. -/
private def applyRule? (data : ByteArray) (pass : Pass) (rule : Nat) (text : Array UInt32) (place : Nat) :
    Option (Mapped × Nat) := do
  let count (i : Nat) : Nat := (byteAt data (rule + i)).toNat
  let (matched, after, before) := (count 0, count 1, count 2)
  let elements := rule + 4
  let left : Pattern := {
    data, pass, elements := elements + 4 * (matched + after), length := place
    charAt := fun distance => if distance < place then text[place - 1 - distance]! else outside }
  let right : Pattern := {
    data, pass, elements, length := text.size - place, charAt := fun distance => text.getD (place + distance) outside }
  discard ((left.row 0 before 0 pure).run #[]).1
  let (size?, spans) := (right.row 0 matched 0 fun size => do
    discard <| right.row matched (matched + after) size pure
    return size).run (.replicate matched (0, 0))
  let size ← size?
  let first := elements + 4 * (matched + after + before)
  let new := (count 3).fold (init := ({ text := #[], origins := #[] } : Mapped)) fun i _ new =>
    let element := first + 4 * i
    let (start, stop) := spans.getD (byteAt data (element + 1)).toNat (0, 0)
    let add (new : Mapped) (char : UInt32) (distance : Nat) : Mapped :=
      { text := new.text.push char, origins := new.origins.push (place + distance) }
    match byteAt data element with
    | 0 => add new (word32 data element).toUInt32 0
    | 1 =>
      let index? := do
        guard (start < stop)
        classIndex? data pass (word16 data (elements + 4 * (byteAt data (element + 1)).toNat + 2)) (right.charAt start)
      index?.elim new fun index => add new (classMember data pass pass.replacements (word16 data (element + 2)) index) start
    | _ => (stop - start).fold (init := new) fun i _ new => add new (right.charAt (start + i)) (start + i)
  let size := min size (text.size - place)
  return match new.text.idxOf? outside with
    -- A copy of what comes after the text ends the text.
    | some stop => ({ text := new.text.take stop, origins := new.origins.take stop }, text.size - place)
    | none => (new, size)

/-! ## Tables -/

/-- The position of what a table says about a character, if it says something. -/
private def entry? (data : ByteArray) (pass : Pass) (char : UInt32) : Option Nat := do
  let char := char.toNat
  let (page, blocks) ← if pass.hasPlanes then do
      let plane := (byteAt data (pass.pages + char / 65536)).toNat
      guard (plane != 255)
      let pages := pass.pages + 20
      pure (pages + 256 * plane, pages + 256 * (byteAt data (pass.pages + 17)).toNat)
    else do
      guard (char < 65536)
      pure (pass.pages, pass.pages + 256)
  let block := blocks + 512 * (byteAt data (page + char / 256 % 256)).toNat
  return pass.entries + 4 * word16 data (block + 2 * (char % 256))

/-- Takes a text through a table. -/
private def applyPass (data : ByteArray) (pass : Pass) (text : Array UInt32) : Mapped :=
  go text.size 0 { text := .emptyWithCapacity text.size, origins := .emptyWithCapacity text.size }
where
  /-- The first rule that is for the characters from `place` on. A rule can also insert something without replacing any. -/
  find? (rules : List Nat) (place : Nat) (canInsert : Bool) : Option (Mapped × Nat) :=
    rules.findSome? fun rule => (applyRule? data pass rule text place).filter fun (_, size) => canInsert || size > 0
  go : (most place : Nat) → Mapped → Mapped
    | 0, _, new => new
    | most + 1, place, new =>
      if place ≥ text.size then new else
      let char := text[place]!
      let add (new : Mapped) (char : UInt32) : Mapped := { text := new.text.push char, origins := new.origins.push place }
      let append (new more : Mapped) : Mapped := { text := new.text ++ more.text, origins := new.origins ++ more.origins }
      match entry? data pass char with
      | none => go most (place + 1) (add new char)
      | some entry =>
        let kind := byteAt data entry
        if kind == 0 then go most (place + 1) (add new (word32 data entry).toUInt32)
        else if kind &&& 0xC0 != 0x80 && kind != 0xFF then go most (place + 1) (add new char)
        else
          let count := (byteAt data (entry + 1)).toNat + if kind == 0xFF then 0 else 256 * (kind &&& 0x3F).toNat
          let rules := (List.range' (word16 data (entry + 2)) count).map fun i => pass.rules + word32 data (pass.lists + 4 * i)
          let (new, found?) := match find? rules place true with
            | some (inserted, 0) => (append new inserted, find? rules place false)
            | found? => (new, found?)
          match found? with
          | some (more, size) => go most (place + size) (append new more)
          | none => go most (place + 1) (add new char)

/-- Takes a text through a mapping. -/
def apply (mapping : Mapping) (text : Array UInt32) : Mapped :=
  mapping.passes.foldl (init := { text, origins := .range text.size }) fun old pass =>
    let new := applyPass mapping.data pass old.text
    { new with origins := new.origins.map fun place => old.origins.getD place 0 }

/-- Reads the part of a file that leads from Unicode to Unicode. -/
def ofBytes (file : ByteArray) : Except String Mapping := do
  let data := if Pdf.Syntax.startsWith file 0 "zQmp" then (Pdf.Flate.inflateFrom file 10).out else file
  unless Pdf.Syntax.startsWith data 0 "qMap" do throw "it isn't a mapping"
  if word32 data 12 &&& 3 != 0 then throw "it wants a normal form of Unicode"
  let positions := 32 + 4 * word32 data 20
  let passes ← (Array.range (min (word32 data 24) data.size)).mapM fun i => do
    let start := word32 data (positions + 4 * i)
    unless Pdf.Syntax.startsWith data start "U->U" do throw "it isn't only about Unicode"
    let field (i : Nat) : Nat := start + word32 data (start + 4 * i)
    return {
      hasPlanes := word32 data (start + 12) &&& 1 != 0, pages := field 4, entries := field 5, classes := field 6
      replacements := field 7, lists := field 8, rules := field 9 }
  return { data, passes }

end Mapping

end Font.OpenType
