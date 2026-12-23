import Pygments.Regex.CharSet

/-!
# Regular expressions

They have the syntax of Python's module `re`, and mean the same. One thing is added for the tables of lexers: `\p{Lu}` is a
class of characters in `unicode.txt`.
-/

namespace Pygments

/-- How often something is repeated if there is a choice. -/
inductive Greed where
  | most | least
  /-- As often as it can be, even if the rest then fails. -/
  | all
deriving BEq

/-- A place between two characters. -/
inductive Place where
  | textStart | textEnd
  | lineStart | lineEnd
  /-- The end of the text, or the end of a line that is the last. -/
  | lastLineEnd
  | wordEdge | noWordEdge

inductive Expression where
  | literal (text : String)
  | one (set : CharSet)
  | sequence (parts : List Expression)
  | either (choices : List Expression)
  | group (number : Nat) (inner : Expression)
  /-- What a group has matched. -/
  | again (number : Nat) (ignoresCase : Bool)
  | repeated (least : Nat) (most? : Option Nat) (greed : Greed) (inner : Expression)
  | place (place : Place)
  /-- What comes next has to match, or must not. -/
  | ahead (isNegated : Bool) (inner : Expression)
  /-- What comes before has to match, or must not. It has so many characters. -/
  | behind (isNegated : Bool) (width : Nat) (inner : Expression)
  /-- Only the first way to match counts. -/
  | once (inner : Expression)
  /-- Which of the two counts depends on whether a group has matched. -/
  | ifGroup (number : Nat) (yes no : Expression)
deriving Inhabited

namespace Expression

def empty : Expression := .sequence []

private def isLiteral (text : String) : Bool := text.utf8ByteSize == (text.toList.head?.elim 1 Char.utf8Size)

/-- The characters that an expression stands for, if it always matches a single one. -/
def single? : Expression → Option CharSet
  | .literal text => if isLiteral text then text.toList.head?.map .ofChar else none
  | .one set => some set
  | _ => none

/-- How many characters a match has at least and at most, if there is a limit. -/
partial def width : Expression → Nat × Option Nat
  | .literal text => (text.length, some text.length)
  | .one _ => (1, some 1)
  | .sequence parts => parts.foldl (init := (0, some 0)) fun (low, high) part =>
    let (low', high') := part.width
    (low + low', return (← high) + (← high'))
  | .either choices => (choices.map width).foldl widest ((choices.head?.map width).getD (0, some 0))
  | .group _ inner | .once inner => inner.width
  | .again .. => (0, none)
  | .repeated least most? _ inner =>
    let (low, high) := inner.width
    (low * least, return (← high) * (← most?))
  | .place _ | .ahead .. | .behind .. => (0, some 0)
  | .ifGroup _ yes no => widest yes.width no.width
where
  widest (first second : Nat × Option Nat) : Nat × Option Nat :=
    (min first.1 second.1, return max (← first.2) (← second.2))

end Expression

/-! ## Reading -/

namespace Parser

structure Flags where
  /-- `i` -/
  ignoresCase : Bool := false
  /-- `m`: `^` and `$` match at every line. -/
  isMultiline : Bool := false
  /-- `s`: `.` matches the end of a line, too. -/
  matchesAll : Bool := false
  /-- `x`: blanks and comments do not count. -/
  isVerbose : Bool := false
  /-- `a`: classes such as `\w` have only characters of ASCII. -/
  isAscii : Bool := false

structure State where
  pattern : String
  position : Nat := 0
  /-- The number of the next group. -/
  nextGroup : Nat := 1
  names : List (String × Nat) := []
  /-- The groups that have not ended yet. -/
  openGroups : List Nat := []

end Parser

/-- Reads a pattern. If something is wrong with it, it fails with what Python says. -/
private abbrev Parser := EStateM String Parser.State

namespace Parser

private def fail {α : Type} (problem : String) (start? : Option Nat := none) : Parser α := do
  let { pattern, position, .. } ← get
  let characters := (String.Pos.Raw.extract pattern 0 ⟨start?.getD position⟩).length
  throw s!"{problem} at position {characters}"

private def peek : Parser (Option Char) := do
  let { pattern, position, .. } ← get
  return if h : (⟨position⟩ : String.Pos.Raw).atEnd pattern then none else some (String.Pos.Raw.get' pattern ⟨position⟩ h)

private def skip (c : Char) : Parser Unit := modify fun state => { state with position := state.position + c.utf8Size }

private def next? : Parser (Option Char) := do
  let c? ← peek
  c?.forM skip
  return c?

private def accept (c : Char) : Parser Bool := do
  let isNext := (← peek) == some c
  if isNext then skip c
  return isNext

/-- Reads up to a character, which is not part of the result. -/
private partial def readUntil (stop : Char) (what : String) (text : String := "") : Parser String := do
  let some c ← next? | fail (if text.isEmpty then s!"missing {what}" else s!"missing {stop}, unterminated name")
  if c == stop then
    if text.isEmpty then fail s!"missing {what}"
    return text
  readUntil stop what (text.push c)

private partial def readDigits (digits : String := "") : Parser String := do
  let some c := (← peek).filter Char.isDigit | return digits
  skip c
  readDigits (digits.push c)

/-! ### Escapes -/

private def hexValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

private def readHex (start : Nat) (letter : Char) (count : Nat) : Parser Char := do
  let mut value := 0
  let mut text := s!"\\{letter}"
  for _ in [0:count] do
    let some c := (← peek).filter fun c => (hexValue? c).isSome | fail s!"incomplete escape {text}" start
    skip c
    text := text.push c
    value := 16 * value + (hexValue? c).getD 0
  return .ofNat value

/-- Reads the rest of a character's code in octal. -/
private partial def readOctal (value count : Nat) : Parser Char := do
  let some c := (← peek).filter fun c => '0' ≤ c && c ≤ '7' && count > 0 | return .ofNat value
  skip c
  readOctal (8 * value + (c.toNat - '0'.toNat)) (count - 1)

/-- What a letter after a backslash stands for, in brackets as well as outside. -/
private def escapedClass? (flags : Flags) (letter : Char) : Parser (Option CharSet) := do
  let ascii (set : CharSet) : CharSet := if flags.isAscii then { set with others := fun _ => false, hasOthers := false } else set
  match letter with
  | 'd' => return ascii .digit
  | 'D' => return (ascii .digit).complement
  | 's' => return ascii .space
  | 'S' => return (ascii .space).complement
  | 'w' => return ascii .word
  | 'W' => return (ascii .word).complement
  | 'p' =>
    unless ← accept '{' do return none
    return CharSet.named? (← readUntil '}' "class name")
  | _ => return none

/-- A character that is written with a backslash and a letter. -/
private def escapedCharacter? (start : Nat) (letter : Char) : Parser (Option Char) := do
  match letter with
  | 'a' => return '\x07'
  | 'f' => return '\x0c'
  | 'n' => return '\n'
  | 'r' => return '\r'
  | 't' => return '\t'
  | 'v' => return '\x0b'
  | 'x' => readHex start letter 2
  | 'u' => readHex start letter 4
  | 'U' => readHex start letter 8
  | '0' => readOctal 0 2
  | _ =>
    if letter.isAlphanum then return none
    return letter

/-! ### Brackets -/

/-- Reads a character or a class in brackets. -/
private def readItem (flags : Flags) (start : Nat) : Parser (Char ⊕ CharSet) := do
  let position := (← get).position
  let some c ← next? | fail "unterminated character set" start
  if c != '\\' then return .inl c
  let some letter ← next? | fail "bad escape (end of pattern)" position
  if letter == 'b' then return .inl '\x08'
  if '1' ≤ letter && letter ≤ '7' then return .inl (← readOctal (letter.toNat - '0'.toNat) 2)
  if let some set ← escapedClass? flags letter then return .inr set
  let some c ← escapedCharacter? position letter | fail s!"bad escape \\{letter}" position
  return .inl c

/-- Reads the rest of a set after its opening bracket at `start`. -/
private partial def readSet (flags : Flags) (start : Nat) (ranges : Array CharSet.Range := #[])
    (classes : List CharSet := []) : Parser CharSet := do
  if !(ranges.isEmpty && classes.isEmpty) then
    if ← accept ']' then return classes.foldl .union (.ofRanges ranges)
  let position := (← get).position
  let first ← readItem flags start
  let addFirst (ranges : Array CharSet.Range) :=
    match first with
    | .inl c => (ranges.push (c, c), classes)
    | .inr set => (ranges, set :: classes)
  unless ← accept '-' do
    let (ranges, classes) := addFirst ranges
    return ← readSet flags start ranges classes
  if (← peek) == some ']' then
    let (ranges, classes) := addFirst (ranges.push ('-', '-'))
    return ← readSet flags start ranges classes
  let last ← readItem flags start
  match first, last with
  | .inl first, .inl last =>
    if last < first then fail s!"bad character range {first}-{last}" position
    readSet flags start (ranges.push (first, last)) classes
  | _, _ => fail "bad character range" position

private def brackets (flags : Flags) (start : Nat) : Parser CharSet := do
  let isNegated ← accept '^'
  let set ← readSet flags start
  let set := if flags.ignoresCase then set.anyCase else set
  return if isNegated then set.complement else set

/-! ### Flags -/

private def setFlag (flags : Flags) (isSet : Bool) : Char → Option Flags
  | 'i' => some { flags with ignoresCase := isSet }
  | 'm' => some { flags with isMultiline := isSet }
  | 's' => some { flags with matchesAll := isSet }
  | 'x' => some { flags with isVerbose := isSet }
  | 'a' => some { flags with isAscii := isSet }
  | 'u' => some { flags with isAscii := !isSet }
  | _ => none

/-- Reads the letters of flags. -/
private partial def readFlags (flags : Flags) (isSet : Bool := true) : Parser Flags := do
  let some c ← peek | fail "missing -, : or )"
  if isSet && c == '-' then
    skip c
    return ← readFlags flags false
  if c == ':' || c == ')' then return flags
  let some flags := setFlag flags isSet c | fail "unknown flag"
  skip c
  readFlags flags isSet

/-! ### Groups and sequences -/

/-- The number of a group with this name or number. -/
private def groupNumber (name : String) (start : Nat) : Parser Nat := do
  let { names, nextGroup, .. } ← get
  if let some number := name.toNat? then
    unless 0 < number && number < nextGroup do fail s!"invalid group reference {number}" start
    return number
  let some number := names.lookup name | fail s!"unknown group name '{name}'" start
  return number

private def ofLiteral (flags : Flags) (c : Char) : Expression :=
  match if flags.ignoresCase then CharSet.variants c else [c] with
  | [c] => .literal c.toString
  | variants => .one (.ofRanges (variants.toArray.map fun c => (c, c)))

/-- Puts together what is one after the other. Characters become a text. -/
private def join (parts : Array Expression) : Expression :=
  let parts := parts.foldl (init := #[]) fun (joined : Array Expression) part =>
    match joined.back?, part with
    | some (.literal text), .literal more => joined.pop.push (.literal (text ++ more))
    | _, _ => joined.push part
  match parts with
  | #[part] => part
  | parts => .sequence parts.toList

/-- Puts together what there is to choose from. Characters become a set. -/
private def choose (choices : Array Expression) : Expression :=
  match choices with
  | #[choice] => choice
  | choices =>
    match choices.mapM Expression.single? with
    | some sets => .one (sets.foldl .union {})
    | none => .either choices.toList

/-- Reads the numbers of a repetition after its opening brace. It can also be a brace like any other character. -/
private def bounds? : Parser (Option (Nat × Option Nat)) := do
  let { position, .. } ← get
  let least ← readDigits
  let most ← if ← accept ',' then readDigits else pure least
  if !(← accept '}') || (least.isEmpty && most.isEmpty && (← get).position == position + 1) then
    modify ({ · with position })
    return none
  if most.toNat?.any (· < least.toNat?.getD 0) then fail "min repeat greater than max repeat" position
  return some (least.toNat?.getD 0, most.toNat?)

/-- Reads how often something is repeated, if it is. -/
private def repetition? : Parser (Option (Nat × Option Nat)) := do
  if ← accept '*' then return some (0, none)
  if ← accept '+' then return some (1, none)
  if ← accept '?' then return some (0, some 1)
  if ← accept '{' then
    let bounds ← bounds?
    if bounds.isNone then modify fun state => { state with position := state.position - 1 }
    return bounds
  return none

/-- What does not count in a verbose pattern. -/
private def isBlank (c : Char) : Bool := c == ' ' || '\t' ≤ c && c ≤ '\r'

private partial def skipComment : Parser Unit := do
  if (← next?).any (· != '\n') then skipComment

/-- Reads flags for the whole pattern, which can only be at its start. -/
private partial def globalFlags (flags : Flags) : Parser Flags := do
  let { position, .. } ← get
  if flags.isVerbose && (← peek).any isBlank then
    discard next?
    return ← globalFlags flags
  if ← accept '(' <&&> accept '?' then
    if (← peek).any fun c => (setFlag flags true c).isSome then
      let flags ← readFlags flags
      if ← accept ')' then return ← globalFlags flags
  modify ({ · with position })
  return flags

mutual

/-- Reads alternatives up to a closing parenthesis or the end. -/
private partial def alternatives (flags : Flags) (choices : Array Expression := #[]) : Parser Expression := do
  let choices := choices.push (← sequence flags)
  if ← accept '|' then alternatives flags choices else return choose choices

private partial def sequence (flags : Flags) (parts : Array Expression := #[]) : Parser Expression := do
  let some c ← peek | return join parts
  if c == '|' || c == ')' then return join parts
  let start := (← get).position
  if c == '*' || c == '+' || c == '?' || c == '{' then
    if let some (least, most?) ← repetition? then
      let some part := parts.back?.filter fun part => !(part matches .place _) | fail "nothing to repeat" start
      if part matches .repeated .. then fail "multiple repeat" start
      let greed ← if ← accept '?' then pure .least else if ← accept '+' then pure .all else pure Greed.most
      return ← sequence flags (parts.pop.push (.repeated least most? greed part))
  skip c
  if flags.isVerbose && isBlank c then sequence flags parts
  else if flags.isVerbose && c == '#' then
    skipComment
    sequence flags parts
  else if ← pure (c == '(') <&&> accept '?' then sequence flags (parts ++ (← extension flags start))
  else sequence flags (parts.push (← atom flags start c))

/-- Reads what starts with a character. -/
private partial def atom (flags : Flags) (start : Nat) (c : Char) : Parser Expression := do
  match c with
  | '.' => return .one (if flags.matchesAll then ({} : CharSet).complement else (CharSet.ofChar '\n').complement)
  | '^' => return .place (if flags.isMultiline then .lineStart else .textStart)
  | '$' => return .place (if flags.isMultiline then .lineEnd else .lastLineEnd)
  | '[' => return .one (← brackets flags start)
  | '(' => capture flags start none
  | '\\' => escape flags start
  | _ => return ofLiteral flags c

private partial def escape (flags : Flags) (start : Nat) : Parser Expression := do
  let some letter ← next? | fail "bad escape (end of pattern)" start
  match letter with
  | 'A' => return .place .textStart
  | 'Z' => return .place .textEnd
  | 'b' => return .place .wordEdge
  | 'B' => return .place .noWordEdge
  | _ =>
    if '1' ≤ letter && letter ≤ '9' then return ← numbered letter
    if let some set ← escapedClass? flags letter then return .one set
    let some c ← escapedCharacter? start letter | fail s!"bad escape \\{letter}" start
    return ofLiteral flags c
where
  /-- Reads the number of a group, or three digits in octal that are the code of a character. -/
  numbered (first : Char) : Parser Expression := do
    let { position, .. } ← get
    let isOctal (c : Char) := '0' ≤ c && c ≤ '7'
    let mut digits := first.toString
    if let some c := (← peek).filter Char.isDigit then
      skip c
      digits := digits.push c
      if isOctal first && isOctal c && (← peek).any isOctal then
        modify ({ · with position })
        return ofLiteral flags (← readOctal (first.toNat - '0'.toNat) 2)
    let number ← groupNumber digits start
    if (← get).openGroups.contains number then fail "cannot refer to an open group" start
    return .again number flags.ignoresCase

/-- Reads the rest of a group that is remembered. -/
private partial def capture (flags : Flags) (start : Nat) (name? : Option String) : Parser Expression := do
  let number := (← get).nextGroup
  modify fun state => { state with
    nextGroup := number + 1
    openGroups := number :: state.openGroups
    names := name?.elim state.names fun name => (name, number) :: state.names }
  let inner ← closed flags start
  modify fun state => { state with openGroups := state.openGroups.erase number }
  return .group number inner

/-- Reads alternatives and the parenthesis after them. -/
private partial def closed (flags : Flags) (start : Nat) : Parser Expression := do
  let inner ← alternatives flags
  unless ← accept ')' do fail "missing ), unterminated subpattern" start
  return inner

/-- Reads what starts with `(?`. -/
private partial def extension (flags : Flags) (start : Nat) : Parser (Array Expression) := do
  let some c ← next? | fail "unexpected end of pattern"
  match c with
  | ':' => one (closed flags start)
  | '=' => return #[.ahead false (← closed flags start)]
  | '!' => return #[.ahead true (← closed flags start)]
  | '>' => return #[.once (← closed flags start)]
  | '#' =>
    discard <| readUntil ')' "comment"
    return #[]
  | '<' =>
    let isNegated ← accept '!'
    unless ← pure isNegated <||> accept '=' do fail "unknown extension ?<" start
    let inner ← closed flags start
    let (width, width?) := inner.width
    if width? != some width then fail "look-behind requires fixed-width pattern"
    return #[.behind isNegated width inner]
  | 'P' =>
    if ← accept '<' then return #[← capture flags start (← readUntil '>' "group name")]
    unless ← accept '=' do fail "unknown extension ?P" start
    return #[.again (← groupNumber (← readUntil ')' "group name") start) flags.ignoresCase]
  | '(' =>
    let number ← groupNumber (← readUntil ')' "group name") start
    let yes ← sequence flags
    let no ← if ← accept '|' then sequence flags else pure .empty
    if (← peek) == some '|' then fail "conditional backref with more than two branches"
    unless ← accept ')' do fail "missing ), unterminated subpattern" start
    return #[.ifGroup number yes no]
  | _ =>
    modify fun state => { state with position := state.position - c.utf8Size }
    let flags ← readFlags flags
    unless ← accept ':' do fail "global flags not at the start of the expression" start
    one (closed flags start)
where
  /-- What is in a group without a number counts as one thing. -/
  one (inner : Parser Expression) : Parser (Array Expression) := do
    let inner ← inner
    return #[if inner matches .repeated .. | .place _ then .sequence [inner] else inner]

end

end Parser

/-- What a pattern says, and how many groups it has. -/
structure Parsed where
  expression : Expression
  groups : Nat
  names : List (String × Nat)

/-- Reads a pattern, or says what is wrong with it. -/
def Expression.parse (pattern : String) (flags : Parser.Flags := {}) : Except String Parsed :=
  let whole : Parser Expression := do
    let expression ← Parser.alternatives (← Parser.globalFlags flags)
    if (← Parser.peek).isSome then Parser.fail "unbalanced parenthesis"
    return expression
  match whole.run { pattern } with
  | .ok expression { nextGroup, names, .. } => .ok { expression, groups := nextGroup - 1, names }
  | .error problem _ => .error problem

end Pygments
