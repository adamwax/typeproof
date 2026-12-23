import Bib.Characters

/-!
# Texts with braces and special characters (§364–§376, §430–§433, §441–§445, §450–§453)

Braces protect the text in them from changes. The exception is a special character: a group that is not in another one
and starts with a backslash, such as `{\"o}`. It counts as one character, and its letters change like others.
-/

namespace Bib

/-- §338, §339. The control sequences that stand for letters. -/
def letterCommands : List ByteArray := ["i", "j", "oe", "OE", "ae", "AE", "aa", "AA", "o", "O", "l", "L", "ss"]
/-- Those of them that have no counterpart for a capital letter. -/
private def smallLetterCommands : List ByteArray := ["i", "j", "ss"]
/-- Those of them that stand for two letters. -/
private def pairCommands : List ByteArray := ["oe", "OE", "ae", "AE", "ss"]

/-- Whether a brace at this position starts a special character, if it is not in a group. -/
private def startsSpecial (text : ByteArray) (position : Nat) : Bool :=
  position + 1 < text.size && text.get! (position + 1) == '\\'

/-- A piece of a special character. -/
private structure SpecialPart where
  /-- The letters after a backslash. -/
  command : ByteArray
  /-- Where the text after them starts. -/
  start : Nat
  /-- Where the next backslash is, or the end of the special character, which can lack its brace. -/
  stop : Nat
  /-- How many groups are open at `stop`. -/
  level : Nat

/-- Reads the command at a backslash, and what follows it. `symbolsAreCommands` tells whether a symbol after the backslash,
as in `\"o`, belongs to neither. Only widths are found so. -/
private def specialPart (text : ByteArray) (backslash level : Nat) (symbolsAreCommands : Bool) : SpecialPart := Id.run do
  let commandEnd := skipWhile text isAlpha text.size (backslash + 1)
  let isSymbol := symbolsAreCommands && commandEnd == backslash + 1 && commandEnd < text.size
  let start := if isSymbol then commandEnd + 1 else commandEnd
  let mut stop := start
  let mut level := level
  while stop < text.size && level > 0 && text.get! stop != '\\' do
    let c := text.get! stop
    if c == '}' then level := level - 1
    else if c == '{' then level := level + 1
    stop := stop + 1
  return { command := text.extract (backslash + 1) commandEnd, start, stop, level }

/-- The parts of the special character whose brace is at this position. -/
private def specialParts (text : ByteArray) (position : Nat) (symbolsAreCommands : Bool := false) :
    Array SpecialPart := Id.run do
  let mut parts := #[]
  let mut backslash := position + 1
  let mut level := 1
  while backslash < text.size && level > 0 do
    let part := specialPart text backslash level symbolsAreCommands
    parts := parts.push part
    backslash := part.stop
    level := part.level
  return parts

/-! ## Changing the case of letters -/

/-- §365 -/
inductive Conversion where
  /-- To lower case, apart from the first letter of the text and those after a colon and white space. -/
  | title
  | lower
  | upper
  /-- What the style asks for is none of these. -/
  | none
deriving BEq

private def Conversion.convert : Conversion → UInt8 → UInt8
  | .title, c | .lower, c => toLower c
  | .upper, c => toUpper c
  | .none, c => c

/-- §371–§375. Adds a piece of a special character to a text, with its case changed. -/
private def addConverted (result text : ByteArray) (part : SpecialPart) (conversion : Conversion) : ByteArray :=
  let { command, start, stop, .. } := part
  let add (result text : ByteArray) : ByteArray := text.foldl (init := result) fun result c => result.push (conversion.convert c)
  if conversion == .upper && smallLetterCommands.contains command then
    add (add result command) (text.extract (skipWhile text isWhite stop start) stop)
  else
    let result := result.push '\\'
    add (if letterCommands.contains command then add result command else result ++ command) (text.extract start stop)

/-- The result of going through a text, and how many times its braces were found not to match. -/
structure Checked (α : Type) where
  value : α
  mismatches : Nat

/-- §370–§376. Changes the case of the letters that are in no group. `isAfterColon` tells how the last text ended that this
was done to, and the same is returned for this one. -/
def changeCase (conversion : Conversion) (text : ByteArray) (isAfterColon : Bool) : Checked (ByteArray × Bool) := Id.run do
  let mut result := .emptyWithCapacity text.size
  let mut level := 0
  let mut mismatches := 0
  let mut isAfterColon := isAfterColon
  let mut k := 0
  while k < text.size do
    let c := text.get! k
    let isStart := conversion == .title && (k == 0 || isAfterColon && isWhite (text.get! (k - 1)))
    let mut next := k + 1
    result := result.push (if level == 0 && !isStart then conversion.convert c else c)
    if c == '{' then
      level := level + 1
      if level == 1 && k + 4 ≤ text.size && startsSpecial text k && !isStart then
        for part in specialParts text k do
          result := addConverted result text part conversion
          next := part.stop
          level := part.level
      isAfterColon := false
    else if c == '}' then
      if level == 0 then mismatches := mismatches + 1
      level := level - 1
      isAfterColon := false
    else if level == 0 && conversion == .title then
      if c == ':' then isAfterColon := true
      else if !isWhite c then isAfterColon := false
    k := next
  if level > 0 then mismatches := mismatches + 1
  return { value := (result, isAfterColon), mismatches }

/-! ## Keys to sort by -/

/-- §430–§433. Keeps letters, digits, and white space, which becomes a space, as do characters that join words. A command
for a letter becomes that letter. -/
def purify (text : ByteArray) : ByteArray := Id.run do
  let mut result := .emptyWithCapacity text.size
  let mut level := 0
  let mut k := 0
  while k < text.size do
    let c := text.get! k
    let mut next := k + 1
    if isWhite c || isSepChar c then result := result.push ' '
    else if isAlpha c || isNumeric c then result := result.push c
    else if c == '{' then
      level := level + 1
      if level == 1 && startsSpecial text k then
        for { command, start, stop, level := levelAfter } in specialParts text k do
          if letterCommands.contains command then
            result := result ++ command.extract 0 (if pairCommands.contains command then 2 else 1)
          for c in (text.extract start stop).data do
            if isAlpha c || isNumeric c then result := result.push c
          next := stop
          level := levelAfter
    else if c == '}' then level := level - 1
    k := next
  return result

/-! ## Counting characters -/

/-- §442, §445. How far a text goes. -/
structure Extent where
  characters : Nat := 0
  bytes : Nat := 0
  /-- How many groups are open at the end. -/
  level : Nat := 0

/-- §442, §445. The extent of the first characters of a text, up to a limit. Braces do not count, and a special character
counts as one, even if its last brace is missing. -/
def extentOf (text : ByteArray) (limit : Nat) : Extent := Id.run do
  let mut { characters, bytes, level } := ({} : Extent)
  while bytes < text.size && characters < limit do
    let c := text.get! bytes
    if c == '{' then
      level := level + 1
      if level == 1 && startsSpecial text bytes then
        characters := characters + 1
        for part in specialParts text bytes do
          bytes := part.stop
          level := part.level
      else bytes := bytes + 1
    else
      if c == '}' then level := level - 1 else characters := characters + 1
      bytes := bytes + 1
  return { characters, bytes, level }

/-- §443–§445. The first characters of a text, with braces for the groups that are open after them. -/
def textPrefix (text : ByteArray) (limit : Nat) : ByteArray :=
  let { bytes, level, .. } := extentOf text limit
  text.extract 0 bytes ++ "".pushn '}' level

/-! ## Widths -/

/-- §453. The width of a letter that a command stands for. -/
private def commandWidth (command : ByteArray) : Nat :=
  if command == "ss" then 500
  else if command == "ae" then 722
  else if command == "oe" then 778
  else if command == "AE" then 903
  else if command == "OE" then 1014
  else charWidth (command.get! 0)

/-- §451–§453. The width of a text in `cmr10`, in hundredths of a point. Its characters are taken literally, apart from
special characters. -/
def widthOf (text : ByteArray) : Checked Nat := Id.run do
  let mut width := 0
  let mut level := 0
  let mut mismatches := 0
  let mut k := 0
  while k < text.size do
    let c := text.get! k
    let mut next := k + 1
    if c == '{' then
      level := level + 1
      if level == 1 && startsSpecial text k then
        for { command, start, stop, level := levelAfter } in specialParts text k (symbolsAreCommands := true) do
          if letterCommands.contains command then width := width + commandWidth command
          -- White space after a command has no width, and neither have braces.
          width := text.foldl (start := skipWhile text isWhite stop start) (stop := stop) (init := width) fun width c =>
            if c == '{' || c == '}' then width else width + charWidth c
          next := stop
          level := levelAfter
      else width := width + charWidth c
    else
      if c == '}' then
        if level == 0 then mismatches := mismatches + 1
        level := level - 1
      width := width + charWidth c
    k := next
  if level > 0 then mismatches := mismatches + 1
  return { value := width, mismatches }

end Bib
