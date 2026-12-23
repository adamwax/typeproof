import Bib.Stack
import Bib.Text

/-!
# Names of people (§382–§420, §426, §427)

A field such as `author` has a list of names with `and` between them. A name has up to four parts: the first name, one
like `von` or `de la`, the last name, and one like `Jr`. The style says how to put them together.
-/

namespace Bib

/-- Goes on in a group with `level` groups open. Returns the position after the brace that closes them, or the end of the
text, and how many are open there. -/
private def skipGroup (text : ByteArray) (position : Nat) (level : Nat := 1) : Nat × Nat := Id.run do
  let mut k := position
  let mut level := level
  while level > 0 && k < text.size do
    let c := text.get! k
    if c == '}' then level := level - 1
    else if c == '{' then level := level + 1
    k := k + 1
  return (k, level)

/-! ## Lists of names -/

/-- §386. Whether the rest of an `and` is at this position, and white space after it. -/
private def continuesAnd (names : ByteArray) (position : Nat) : Bool :=
  position + 3 ≤ names.size && toLower (names.get! position) == 'n' && toLower (names.get! (position + 1)) == 'd'
    && isWhite (names.get! (position + 2))

/-- §384–§386 -/
private def findNameEnd (names : ByteArray) (start : Nat) : NameEnd := Id.run do
  let mut k := start
  let mut level := 0
  let mut mismatches := 0
  let mut isAfterWhite := false
  while k < names.size do
    let c := names.get! k
    k := k + 1
    if c == '{' then (k, level) := skipGroup names k
    else if c == '}' then mismatches := mismatches + 1
    else if toLower c == 'a' && isAfterWhite && continuesAnd names k then return { next := k + 2, level, mismatches }
    isAfterWhite := isWhite c
  if level > 0 then mismatches := mismatches + 1
  return { next := k, level, mismatches }

/-- Where each name in a list ends. -/
private def findNameEnds (names : ByteArray) : BibM (Array NameEnd) := do
  let { names := last, nameEnds, .. } ← get
  if names == last then return nameEnds
  let mut nameEnds := #[]
  let mut start := 0
  while start < names.size do
    let found := findNameEnd names start
    nameEnds := nameEnds.push found
    start := found.next
  modify ({ · with names, nameEnds })
  return nameEnds

private def reportAllMismatches (names : ByteArray) (nameEnds : Array NameEnd) : BibM Unit :=
  reportMismatches names (nameEnds.foldl (· + ·.mismatches) 0)

/-- §426, §427. The number of names in a list. -/
def countNames (names : ByteArray) : BibM Nat := do
  let nameEnds ← findNameEnds names
  reportAllMismatches names nameEnds
  return nameEnds.size

/-! ## The words of a name -/

/-- §387. The words of a name, which white space, hyphens, ties and commas separate. -/
private structure Words where
  words : Array ByteArray := #[]
  /-- How many words there are before each comma. More than two commas do not count. -/
  commas : Array Nat := #[]
  /-- How many groups are open after the name. -/
  level : Nat

private def setSeparator (word : Nat) (c : UInt8) : BibM Unit :=
  modify fun state => { state with separators := (state.separators.rightpad (word + 1) 0).set! word c }

/-- §387–§394. Divides a name into words. It is the one with this number in a list, from `start` to `stop`. -/
private def splitWords (names : ByteArray) (number : Int32) (start stop level : Nat) : BibM Words := do
  let isSeparator (c : UInt8) := isWhite c || isSepChar c || c == ','
  let mut stop := stop
  while stop > start && isSeparator (names.get! (stop - 1)) do
    stop := stop - 1
    if names.get! stop == ',' then executionError [s!"Name {number} in \"", names, "\" has a comma at the end"]
  let name := names.extract start stop
  let mut { words, commas, level } := { level : Words }
  let mut isBetweenWords := true
  let mut k := 0
  while k < name.size do
    let c := name.get! k
    let mut next := k + 1
    if c == ',' then
      if commas.size == 2 then executionError [s!"Too many commas in name {number} of \"", names, "\""]
      else
        commas := commas.push words.size
        setSeparator words.size c
      isBetweenWords := true
    else if isSeparator c then
      unless isBetweenWords do setSeparator words.size (if isWhite c then ' ' else c)
      isBetweenWords := true
    else
      if isBetweenWords then words := words.push .empty
      isBetweenWords := false
      if c == '}' then executionError [s!"Name {number} of \"", names, "\" isn't brace balanced"]
      else
        if c == '{' then (next, level) := skipGroup name next (level + 1)
        words := words.modify (words.size - 1) (· ++ name.extract k next)
    k := next
  return { words, commas, level }

/-! ## The parts of a name -/

/-- §398, §399. Whether the first letter of a special character is in lower case. `position` is after its backslash. -/
private def isSmallSpecial (word : ByteArray) (position : Nat) : Bool := Id.run do
  let stop := skipWhile word isAlpha word.size position
  let isSmall (c : UInt8) := c >= 'a' && c <= 'z'
  if letterCommands.contains (word.extract position stop) then return isSmall (word.get! position)
  let mut k := stop
  let mut level := 1
  while level > 0 && k < word.size do
    let c := word.get! k
    if c >= 'A' && c <= 'Z' then return false
    if isSmall c then return true
    if c == '}' then level := level - 1
    else if c == '{' then level := level + 1
    k := k + 1
  return false

/-- §397. Whether a word is like `von`: its first letter that is in no group is in lower case, or that of its first special
character. -/
private def isVon (word : ByteArray) : Bool := Id.run do
  let mut k := 0
  while k < word.size do
    let c := word.get! k
    if c >= 'A' && c <= 'Z' then return false
    if c >= 'a' && c <= 'z' then return true
    k := k + 1
    if c == '{' then
      if k + 2 < word.size && word.get! k == '\\' then return isSmallSpecial word (k + 1)
      k := (skipGroup word k).1
  return false

/-- Consecutive words of a name, from the one numbered `start` to the one before `stop`. A name that starts with a comma has
the last name start at -1, before all words. -/
private structure Part where
  start : Int
  stop : Int

/-- §395. A name, divided into its parts. -/
private structure Name where
  words : Array ByteArray
  first : Part
  von : Part
  last : Part
  junior : Part

/-- §401. Where the last name starts among the words from `start` to `stop`: after the last word that is like `von`, apart
from the very last one. -/
private def lastNameStart (words : Array ByteArray) (start stop : Nat) : Int := Id.run do
  for back in [2:stop + 1 - start] do
    if isVon words[stop - back]! then return stop - back + 1
  return if stop > start then start else (stop : Int) - 1

/-- §395, §396 -/
private def findParts (words : Array ByteArray) (commas : Array Nat) (separators : Array UInt8) : Name := Id.run do
  let count := words.size
  if let some lastEnd := commas[0]? then
    let juniorEnd := commas.getD 1 lastEnd
    let lastStart := lastNameStart words 0 lastEnd
    return {
      words
      first := { start := juniorEnd, stop := count }
      von := { start := 0, stop := lastStart }
      last := { start := lastStart, stop := lastEnd }
      junior := { start := lastEnd, stop := juniorEnd } }
  let junior := { start := count, stop := count }
  for start in [0:count - 1] do
    if isVon words[start]! then
      let lastStart := lastNameStart words start count
      return {
        words
        first := { start := 0, stop := start }
        von := { start, stop := lastStart }
        last := { start := lastStart, stop := count }
        junior }
  -- Words that a hyphen joins to the last one belong to the last name, too.
  let mut lastStart := count - 1
  while lastStart > 0 && separators[lastStart]! == '-' do lastStart := lastStart - 1
  return {
    words
    first := { start := 0, stop := lastStart }
    von := { start := lastStart, stop := lastStart }
    last := { start := lastStart, stop := count }
    junior }

private def Name.word (name : Name) (number : Int) : ByteArray :=
  if number < 0 then .empty else name.words[number.toNat]!

/-- §405, §407–§410. The part that a letter in a format string stands for. -/
private def Name.part? (name : Name) (letter : UInt8) : Option Part :=
  let letter := toLower letter
  if letter == 'f' then some name.first
  else if letter == 'v' then some name.von
  else if letter == 'l' then some name.last
  else if letter == 'j' then some name.junior
  else none

/-! ## Formatting -/

/-- §319. Adds to a text in a buffer, and makes the buffers longer when it does not fit. -/
private def append (text piece : ByteArray) : BibM ByteArray := do
  while text.size + piece.size > (← get).room.buffer do growBuffers
  return text ++ piece

/-- §418. Whether there are this many characters in a text from `start` on. `level` is the number of open groups that the last
count ended with, and the new one is returned. BibTeX does not start from 0 each time, though it ends a count within a group
if it has seen enough, and so a special character may not count as one. -/
private def hasCharacters (text : ByteArray) (start count : Nat) (level : Int) : Bool × Int := Id.run do
  let mut found := 0
  let mut level := level
  let mut k := start
  while k < text.size && found < count do
    let c := text.get! k
    k := k + 1
    if c == '{' then
      level := level + 1
      if level == 1 && k < text.size && text.get! k == '\\' then
        let (next, openGroups) := skipGroup text (k + 1)
        k := next
        level := openGroups
    else if c == '}' then level := level - 1
    found := found + 1
  return (found == count, level)

/-- §415, §416. The first letter of a word, or its first special character. -/
private def abbreviate (word : ByteArray) : ByteArray := Id.run do
  for k in [0:word.size] do
    if isAlpha (word.get! k) then return word.extract k (k + 1)
    if word.get! k == '{' && k + 1 < word.size && word.get! (k + 1) == '\\' then
      return word.extract k (skipGroup word (k + 2)).1
  return .empty

/-- §403. What a group of a format string asks for. -/
private structure Group where
  /-- The part of the name to write, if there is a letter for one. -/
  part : Part := { start := 0, stop := 0 }
  /-- Whether to write whole words, and not their first letters only. -/
  isFull : Bool := false
  /-- Whether anything is written. -/
  isWritten : Bool := true
  /-- Whether the group has a brace at its end. -/
  isClosed : Bool := false
  /-- The position after the group. -/
  next : Nat

/-- §403–§406. Reads the group that starts before `position`. -/
private def readGroup (name : Name) (format : ByteArray) (position : Nat) : BibM Group := do
  let mut group : Group := { next := position }
  let mut hasLetter := false
  while group.next < format.size && !group.isClosed do
    let c := format.get! group.next
    group := { group with next := group.next + 1 }
    if isAlpha c then
      match if hasLetter then none else name.part? c with
      | some part =>
        let isFull := group.next < format.size && toLower (format.get! group.next) == toLower c
        let next := if isFull then group.next + 1 else group.next
        group := { group with part, isFull, next, isWritten := part.start != part.stop }
      | none =>
        executionError ["The format string \"", format, "\" has an illegal brace-level-1 letter"]
        group := { group with isWritten := false }
      hasLetter := true
    else if c == '}' then group := { group with isClosed := true }
    else if c == '{' then group := { group with next := (skipGroup format group.next).1 }
  return group

/-- §412–§417. Adds the words of a part to a text. `between?` is what the format string has to separate them, if it says so,
and `start` is where the text of this group starts. -/
private def writeWords (name : Name) (group : Group) (between? : Option ByteArray) (formatSize start : Nat)
    (text : ByteArray) (level : Int) : BibM (ByteArray × Int) := do
  let { separators, .. } ← get
  let mut text := text
  let mut level := level
  let mut k := group.part.start
  while k < group.part.stop do
    let word := name.word k
    if group.isFull then
      -- BibTeX looks at the size of the format string here, and not at that of the text.
      reserveBuffer (formatSize + word.size)
      text := text ++ word
    else text ← append text (abbreviate word)
    k := k + 1
    if k < group.part.stop then
      if let some between := between? then
        reserveBuffer (formatSize + between.size)
        text := text ++ between
      else
        unless group.isFull do text ← append text "."
        let separator := separators[k.toNat]?.getD 0
        if isSepChar separator then text ← append text (.mk #[separator])
        else if k == group.part.stop - 1 then text ← append text "~"
        else
          let (isLong, after) := hasCharacters text start 3 level
          level := after
          text ← append text (if isLong then " " else "~")
  return (text, level)

/-- §411. Adds to a text what the group of a format string says that starts before `position`. -/
private def writeGroup (name : Name) (format : ByteArray) (position : Nat) (group : Group) (text : ByteArray)
    (level : Int) : BibM (ByteArray × Int) := do
  let start := text.size
  let mut text := text
  let mut level := level
  let mut k := position
  let mut depth := 1
  while depth > 0 do
    let c := format.get! k
    k := k + 1
    if isAlpha c && depth == 1 then
      if group.isFull then k := k + 1
      let mut between? := none
      if format.get! k == '{' then
        let (next, _) := skipGroup format (k + 1)
        between? := some (format.extract (k + 1) (next - 1))
        k := next
      (text, level) ← writeWords name group between? format.size start text level
    else
      if c == '{' then depth := depth + 1
      else if c == '}' then depth := depth - 1
      if depth > 0 then text ← append text (.mk #[c])
  -- §419. A tie at the end becomes a space if enough is before it. Of two ties, one stays as it is.
  let endsWithTie (text : ByteArray) := text.size > 0 && text.get! (text.size - 1) == '~'
  if endsWithTie text then
    let shorter := text.extract 0 (text.size - 1)
    if endsWithTie shorter then text := shorter
    else
      let (isLong, after) := hasCharacters shorter start 3 level
      level := after
      if isLong then text := shorter.push ' '
  return (text, level)

/-- §402. Puts a name together the way that a format string says. -/
private def writeName (name : Name) (format : ByteArray) (level : Nat) : BibM ByteArray := do
  let mut text := .empty
  let mut level : Int := level
  let mut isOpen := false
  let mut k := 0
  while k < format.size do
    let c := format.get! k
    k := k + 1
    if c == '{' then
      let group ← readGroup name format k
      if group.isClosed && group.isWritten then (text, level) ← writeGroup name format k group text level
      isOpen := !group.isClosed
      k := group.next
    else if c == '}' then reportMismatches format 1
    else text ← append text (.mk #[c])
  if isOpen then reportMismatches format 1
  return text

/-- §382, §383. Formats the name with this number in a list. -/
def formatName (names : ByteArray) (number : Int32) (format : ByteArray) : BibM ByteArray := do
  reserveBuffer names.size
  let nameEnds := (← findNameEnds names).extract 0 number.toNatClampNeg
  reportAllMismatches names nameEnds
  if .ofNat nameEnds.size < number then
    let problem := if number == 1 then "There is no name in \"" else s!"There aren't {number} names in \""
    executionError [problem, names, "\""]
  let (stop, level) := nameEnds.back?.elim (0, 0) fun { next, level, .. } => (next, level)
  let start := nameEnds.pop.back?.elim 0 (·.next)
  let stop := if stop < names.size then stop - " and".length else stop
  let { words, commas, level := levelAfter } ← splitWords names number start stop level
  let name := findParts words commas (← get).separators
  reserveBuffer format.size
  writeName name format levelAfter

end Bib
