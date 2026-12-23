import Std.Data.HashMap
import Biber.Unicode

/-!
# The language of `.bib` files

Biber's parser for these files is not that of BibTeX. The manual of the Perl module Text::BibTeX describes its language. What
it says about mistakes was found out by trying them.
-/

namespace Biber.Bibtex

/-- Something that the parser has to say about a file. -/
structure Message where
  line : Nat
  /-- Which part of the value it is about, such as `name 2`. -/
  item : String := ""
  text : String
  isError : Bool := false

/-- How Biber writes a message. -/
def Message.toString (message : Message) (file : String) : String :=
  let item := if message.item.isEmpty then "" else s!", {message.item}"
  s!"BibTeX subsystem: {file}, line {message.line}{item}, {message.text}"

structure Field where
  name : String
  /-- The value, with macros replaced and white space reduced to single spaces. -/
  value : String
  line : Nat
deriving Inhabited

structure Entry where
  type : String
  /-- The key, which is only empty if there was none. -/
  key : String := ""
  fields : Array Field := #[]
  /-- Whether the entry would have a mistake if it were written out again. -/
  isBroken : Bool := false
deriving Inhabited

/-- Text for the head of the reference list. -/
structure Preamble where
  text : String
  line : Nat

/-- What a file has in it. -/
structure File where
  entries : Array Entry := #[]
  preambles : Array Preamble := #[]
  messages : Array Message := #[]
  /-- Whether there is anything in it other than white space and comments. -/
  isBlank : Bool := true

/-! ## Tokens -/

/-- What a token is, apart from its text. -/
inductive Token
  | name | number | string | openEntry | closeEntry | equals | hash | comma | parenthesis | endOfInput
deriving BEq

/-- What a token is called in messages. -/
private def Token.description : Token → String
  | .name => "name (entry type, key, field, or macro name)"
  | .number => "number"
  | .string => "quoted string ({...} or \"...\")"
  | .openEntry => "start of entry (\"{\" or \"(\")"
  | .closeEntry => "end of entry (\"}\" or \")\")"
  | .equals => "\"=\""
  | .hash => "\"#\""
  | .comma => "\",\""
  | .parenthesis => "\"(\""
  | .endOfInput => "end of input"

/-- Where an entry has got to. The meaning of braces depends on it. -/
inductive Place
  | beforeType | afterType | afterComment | inside
deriving BEq

structure State where
  position : Nat := 0
  line : Nat := 1
  /-- The line that the entry begins in. -/
  entryLine : Nat := 1
  /-- Whether it is one for the reference list, and not a macro or a preamble. -/
  isRegular : Bool := false
  place : Place := .beforeType
  /-- The brace or parenthesis that the entry was opened with. -/
  opener : Char := '{'
  /-- The token that comes next, its text, and its line. -/
  token : Token := .endOfInput
  text : String := ""
  tokenLine : Nat := 1
  tokenStart : Nat := 0
  macros : Std.HashMap String String := {}
  /-- Macros in this entry that are not defined, with their lines. -/
  undefined : Array (String × Nat) := #[]
  /-- The last line with a null character that was reported. -/
  nullLine : Nat := 0
  /-- Whether the last string closes a brace that it does not open. -/
  isUnbalanced : Bool := false
  file : File := {}
  /-- Whether there was a mistake in the syntax. Then nothing more is said about the file. -/
  hasFailed : Bool := false

/-- Reads a file. A mistake ends the entry that it is in. -/
abbrev Parser := ReaderT ByteArray (ExceptT Unit (StateM State))

private def say (text : String) (line? : Option Nat := none) : Parser Unit :=
  modify fun state =>
    if state.hasFailed then state else
    let message := { line := line?.getD state.line, text }
    { state with file.messages := state.file.messages.push message }

/-- Reports a mistake in the syntax. Unlike in warnings, characters are decomposed. -/
private def sayError (text : String) (line : Nat) : Parser Unit :=
  modify fun state =>
    if state.hasFailed then state else
    let message := { line, text := Unicode.nfd text, isError := true }
    { state with hasFailed := true, file.messages := state.file.messages.push message }

/-- The byte at a place, or 0 at the end. -/
@[inline] private def byteAt (position : Nat) : Parser UInt8 := do
  let bytes ← read
  return if h : position < bytes.size then bytes[position] else 0

private def textBetween (start stop : Nat) : Parser String := do
  return String.fromUTF8! ((← read).extract start stop)

/-- Reports a null character, once for each line. -/
private def sayNull : Parser Unit := do
  let { line, nullLine, .. } ← get
  if line != nullLine then say "warning: invalid UTF-8 byte sequence (replaced with U+FFFD)"
  modify ({ · with nullLine := line })

private def isLetter (c : UInt8) : Bool := c >= 65 && c <= 90 || c >= 97 && c <= 122
private def isDigit (c : UInt8) : Bool := c >= 48 && c <= 57
private def isAmong (c : UInt8) (text : String) : Bool := text.any (·.toNat == c.toNat)

/-- Whether a byte can be in the name of a type, a field, a macro, or in a key. -/
private def isNameByte (c : UInt8) : Bool :=
  c >= 128 || isLetter c || isDigit c || isAmong c "!$&*+-./:;<>?@[]^_`|~"

private partial def skipWhile (condition : UInt8 → Bool) : Parser Unit := do
  let bytes ← read
  modify fun state =>
    let rec go (k : Nat) : Nat := if h : k < bytes.size then if condition bytes[k] then go (k + 1) else k else k
    { state with position := go state.position }

/-- Whether the line that starts here looks like a field. If a string has such a line, its end may be missing. -/
private partial def looksLikeField (position : Nat) : Parser Bool := do
  let start ← skip (fun c => c == 32 || c == 9) position
  unless isLetter (← byteAt start) do return false
  let stop ← skip (fun c => isLetter c || isDigit c || isAmong c "'+-./:") start
  return (← byteAt (← skip (fun c => c == 32 || c == 9) stop)) == 61
where
  skip (condition : UInt8 → Bool) (k : Nat) : Parser Nat := do
    if condition (← byteAt k) then skip condition (k + 1) else return k

/-- Says that an entry has a name or a value that cannot be written out as it is. -/
private def markBroken : Parser Unit :=
  modify fun state =>
    let entries := state.file.entries
    if state.isRegular then { state with file.entries := entries.modify (entries.size - 1) ({ · with isBroken := true }) } else state

/-- Passes over a string that starts here with a brace, a parenthesis, or a quotation mark. Returns whether it has an end. -/
private partial def skipString (delimiter : Char) : Parser Bool := do
  let first := (← get).line
  modify ({ · with isUnbalanced := false })
  let size := (← read).size
  let rec go (position braces parentheses : Nat) (hasWarned : Bool) : Parser Bool := do
    modify ({ · with position })
    if position >= size then return false
    let go := go (position + 1)
    let finish : Parser Bool := do
      modify ({ · with position := position + 1 })
      return true
    match Char.ofNat (← byteAt position).toNat with
    | '\n' =>
      modify fun state => { state with line := state.line + 1 }
      if !hasWarned && (← looksLikeField (position + 1)) then
        say s!"warning: possible runaway string started at line {first}"
        go braces parentheses true
      else go braces parentheses hasWarned
    | '{' => go (braces + 1) parentheses hasWarned
    | '}' =>
      if braces == 0 then
        sayError "error: unbalanced braces: too many }'s" (← get).line
        modify ({ · with isUnbalanced := true })
        go braces parentheses hasWarned
      else if braces == 1 && delimiter == '{' then finish
      else go (braces - 1) parentheses hasWarned
    | '"' => if delimiter == '"' && braces == 0 then finish else go braces parentheses hasWarned
    | '(' => go braces (parentheses + 1) hasWarned
    | ')' =>
      if delimiter == '(' && parentheses == 1 then
        if braces > 0 then sayError "error: unbalanced braces: too many {'s" (← get).line
        finish
      else go braces (parentheses - 1) hasWarned
    | '\x00' =>
      sayNull
      go braces parentheses hasWarned
    | _ => go braces parentheses hasWarned
  go ((← get).position + 1) (if delimiter == '{' then 1 else 0) (if delimiter == '(' then 1 else 0) false

/-- Reads the token after the current one. -/
private partial def advance : Parser Unit := do
  let start := (← get).position
  let accept (token : Token) : Parser Unit := do
    let text ← textBetween start (← get).position
    modify ({ · with token, text })
  let acceptByte (token : Token) : Parser Unit := do
    modify ({ · with position := start + 1 })
    accept token
  let acceptString (delimiter : Char) : Parser Unit := do
    accept (if ← skipString delimiter then .string else .endOfInput)
  modify fun state => { state with tokenLine := state.line, tokenStart := start }
  if start >= (← read).size then return ← accept .endOfInput
  let byte ← byteAt start
  let c := Char.ofNat byte.toNat
  let { place, .. } ← get
  match c with
  | '\n' =>
    modify fun state => { state with position := start + 1, line := state.line + 1 }
    advance
  | ' ' | '\t' | '\r' =>
    modify ({ · with position := start + 1 })
    advance
  | '%' =>
    skipWhile (· != 10)
    advance
  | '=' => acceptByte .equals
  | '#' => acceptByte .hash
  | ',' => acceptByte .comma
  | '"' =>
    if place == .afterComment then
      sayError "error: comment entries must be delimited by either braces or parentheses" (← get).line
    else if place != .inside then say "warning: start of string seen at weird place"
    acceptString c
  | '{' | '(' =>
    match place with
    | .afterType =>
      modify ({ · with opener := c, place := .inside })
      acceptByte .openEntry
    | .afterComment => acceptString c
    | .beforeType =>
      sayStrange c
      acceptByte .parenthesis
    | .inside =>
      if c == '{' then acceptString c else
      sayStrange c
      acceptByte .parenthesis
  | '}' | ')' =>
    let opener := (← get).opener
    if place != .inside then sayStrange c
    else if (c == '}') != (opener == '{') then
      say s!"warning: entry started with \"{opener}\", but ends with \"{c}\""
    acceptByte .closeEntry
  | _ =>
    if isNameByte byte then
      skipWhile isNameByte
      let text ← textBetween start (← get).position
      accept (if text.all Char.isDigit then .number else .name)
    else
      if byte < 32 || byte == 127 then
        let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
        say s!"warning: invalid token (character \\x{String.ofList (List.replicate (2 - digits.length) '0' ++ digits)})"
      else say s!"warning: invalid token (text was '{c}')"
      modify ({ · with position := start + 1 })
      advance
where
  sayStrange (c : Char) : Parser Unit :=
    say s!"warning: \"{c}\" in strange place -- should get a syntax error"

/-! ## Entries -/

/-- Ends the entry with a message about the token that comes next. -/
private def fail {α : Type} (expected : List Token) (note : String := "") : Parser α := do
  let { token, text, tokenLine, line, .. } ← get
  let found := if token == .endOfInput then "at end of input" else s!"found \"{text.map fun c => if c == '\n' then ' ' else c}\""
  let expected := match expected.map Token.description with
    | [] => ""
    | [one] => one
    | several => s!"one of: {", ".intercalate several.dropLast} or {several.getLast?.getD ""}"
  sayError s!"syntax error: {found}, expected {expected}{note}" (if token == .endOfInput then line else tokenLine)
  throw ()

private def failAfterEntry {α : Type} : Parser α :=
  fail [.closeEntry] " (skipping to next \"@\")"

private def expect (token : Token) : Parser Unit := do
  if (← get).token != token then fail [token]
  advance

/-- The text between the delimiters of a string. Tabs only stay tabs in its first line, and only if there is more in it. -/
private def contentOf (string : String) : String :=
  let content := String.Pos.Raw.extract string ⟨1⟩ ⟨string.utf8ByteSize - 1⟩
  if !content.any (fun c => c == '\n' || c == '\x00') then content else
  let hasBlankStart := (content.takeWhile (· != '\n')).all fun c => c == ' ' || c == '\t'
  let (result, _) := content.foldl (init := ("", !hasBlankStart)) fun (result, isFirstLine) c =>
    let c := if c == '\x00' then '\uFFFD' else if c == '\t' && !isFirstLine then ' ' else c
    (result.push c, isFirstLine && c != '\n')
  result

/-- Spaces and line ends become single spaces, and none is left at the ends. -/
def collapse (text : String) : String :=
  let (result, _) := text.foldl (init := ("", true)) fun (result, wasSpace) c =>
    if c == ' ' || c == '\n' then (if wasSpace then result else result.push ' ', true) else (result.push c, false)
  (result.dropSuffix " ").copy

/-- Whether an entry starts here although the last one has not ended. -/
private def startsEntry : Parser Bool := do
  let { token, text, .. } ← get
  return token == .name && text.startsWith "@"

/-- Passes over what comes after a mistake, up to a token with which the parser can go on. -/
private partial def skipTo (tokens : List Token) : Parser Unit := do
  unless (.endOfInput :: tokens).contains (← get).token || (← startsEntry) do
    advance
    skipTo tokens

/-- Reads a value without `#`. -/
private def simpleValue : Parser String := do
  let { token, text, macros, tokenLine, .. } ← get
  let value ← match token with
    | .string =>
      if (← get).isUnbalanced then markBroken
      pure (contentOf text)
    | .number => pure text
    | .name =>
      if let some value := macros[text.toLower]? then pure value else
      modify fun state => { state with undefined := state.undefined.push (text, tokenLine) }
      pure ""
    | _ => fail [.number, .name, .string]
  advance
  return value

/-- Reads values with `#` between them. One with a mistake counts as empty. -/
private partial def value (before : String := "") : Parser String := do
  let part ← try simpleValue catch _ =>
    skipTo [.hash, .comma, .closeEntry]
    pure ""
  let result := before ++ part
  if (← get).token != .hash then return result
  advance
  value result

/-- Reads fields up to the end of the entry. -/
private partial def fields (add : Field → Parser Unit) (isFirst : Bool) : Parser Unit := do
  if (← get).token == .closeEntry then return
  if ← startsEntry then failAfterEntry
  let { token, text := name, tokenLine := line, .. } ← get
  unless token == .name do fail (if isFirst then [.number, .name, .closeEntry, .string] else [.name, .closeEntry])
  if (name.front).isDigit then
    sayError s!"syntax error: invalid field name \"{name}\": cannot start with digit" line
    markBroken
  advance
  let value ← try expect .equals; value catch _ =>
    skipTo [.comma, .closeEntry]
    pure ""
  add { name := name.toLower, value := collapse value, line }
  match (← get).token with
  | .comma => advance; fields add false
  | .closeEntry => return
  | _ => failAfterEntry

private def addEntry (entry : Entry) : Parser Unit :=
  modify fun state => { state with isRegular := true, file.entries := state.file.entries.push entry }

/-- Reads what is between the braces of an entry. -/
private def contents (type : String) : Parser Unit := do
  let first := [.number, .name, .closeEntry, .string]
  match type with
  | "string" =>
    fields (isFirst := true) fun { name, value, .. } =>
      modify fun state => { state with macros := state.macros.insert name value }
  | "preamble" =>
    unless [.string, .number, .name].contains (← get).token do fail first
    let text := collapse (← value)
    modify fun state => { state with file.preambles := state.file.preambles.push { text, line := state.entryLine } }
  | _ =>
    let { token, text := key, .. } ← get
    unless token == .name || token == .number do
      addEntry { type }
      fail first
    addEntry { type, key }
    advance
    expect .comma
    fields (isFirst := false) fun field =>
      modify fun state =>
        let entries := state.file.entries
        { state with file.entries := entries.modify (entries.size - 1) fun entry =>
          { entry with fields := entry.fields.push field } }

/-- Reads an entry after its `@`. -/
private def entry : Parser Unit := do
  modify ({ · with place := .beforeType })
  advance
  let { token, text, .. } ← get
  unless token == .name do fail [.name]
  let type := text.toLower
  modify ({ · with place := if type == "comment" then .afterComment else .afterType })
  advance
  if type == "comment" && (← get).token == .string then return
  let isRegular := !["comment", "string", "preamble"].contains type
  unless (← get).token == .openEntry do
    if isRegular then addEntry { type }
    if ← startsEntry then failAfterEntry
    if (← get).token == .string then fail [.openEntry]
    fail [.openEntry, .string]
  advance
  contents type
  if (← get).token != .closeEntry then failAfterEntry

/-- Passes over everything up to an `@`, and says how much there was, with marks as characters of their own. Comments are only comments
after white space. -/
private partial def skipJunk (count : Nat := 0) : Parser Unit := do
  let start := (← get).position
  if start >= (← read).size then return
  match Char.ofNat (← byteAt start).toNat with
  | '@' =>
    if count > 0 then say s!"warning: {count} characters of junk seen at toplevel"
  | '\n' =>
    modify fun state => { state with position := start + 1, line := state.line + 1 }
    skipJunk count
  | ' ' | '\t' | '\r' | '\x0b' | '\x0c' =>
    modify ({ · with position := start + 1 })
    skipJunk count
  | '%' =>
    skipWhile (· != 10)
    skipJunk count
  | '\x00' =>
    sayNull
    modify ({ · with position := start + 1 })
    skipJunk (count + 1)
  | _ =>
    skipWhile fun c => c != 64 && c != 10 && c != 32 && c != 9 && c != 13 && c != 0
    skipJunk (count + (Unicode.nfd (← textBetween start (← get).position)).length)

private partial def entries : Parser Unit := do
  skipJunk
  if (← get).position >= (← read).size then return
  modify fun state => { state with
    position := state.position + 1, entryLine := state.line, isRegular := false, undefined := #[], file.isBlank := false }
  try
    entry
    for (name, line) in (← get).undefined do say s!"warning: undefined macro \"{name}\"" line
  catch _ =>
    /- The token that was the mistake may already be the next entry. -/
    if ← startsEntry then modify fun state => { state with position := state.tokenStart }
  entries

/-- The names of months are macros from the start. -/
private def months : List String :=
  ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]

/-- Composes characters, and ends all lines in line feeds, whatever else Unicode has for the end of a line. -/
private def normalizeSource (source : String) : String :=
  let source := Unicode.nfc (source.dropWhile '\uFEFF').copy
  let isEnd (c : Char) := c == '\r' || c == '\x0b' || c == '\x0c' || c == '\u0085' || c == '\u2028' || c == '\u2029'
  if !source.any isEnd then source else (source.replace "\r\n" "\n").map fun c => if isEnd c then '\n' else c

/-- Reads a file. Everything in it is written out and read once more: a preamble with its text between quotation marks, so another
one in the text ends it, and a value between braces, so one that closes too many can end the entry. -/
def parse (source : String) : File :=
  let read (source : String) (state : State) : State := ((entries.run source.toUTF8).run.run { state with position := 0 }).2
  let state := read (normalizeSource source) { macros := .ofList (months.mapIdx fun k name => (name, toString (k + 1))) }
  let readPreamble (state : State) (preamble : Preamble) : State :=
    read s!"@preamble\{\"{preamble.text}\"}" { state with line := preamble.line }
  let readEntry (entry : Entry) : Entry :=
    let fields := entry.fields.map fun { name, value, .. } => s!"{name} = \{{value}},\n"
    let { entries, messages, .. } := (read s!"@{entry.type}\{{entry.key},\n{fields.foldl (· ++ ·) ""}}" { macros := state.macros }).file
    { entries[0]?.getD entry with isBroken := messages.any (·.isError) }
  let { entries, .. } := state.file
  let entries := entries.map fun entry => if entry.isBroken then readEntry entry else entry
  (state.file.preambles.foldl readPreamble { state with file.preambles := #[], file.entries := entries }).file

end Biber.Bibtex
