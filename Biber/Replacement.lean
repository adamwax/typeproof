import Biber.Regex

/-!
# Replacements

What a source map puts in place of a match is read as Perl reads a string in quotation marks: `$1` is a group,
`\x{e9}` is a character, and `\L`, `\U`, `\l`, `\u` and `\Q` change what follows them.
-/

namespace Biber.Replacement

/-- What happens to text up to the next `\E`. -/
private inductive Mode
  | lower | upper | quote
deriving BEq

private structure Output where
  text : String := ""
  /-- The modes that text is in, the last one first. -/
  modes : List Mode := []
  /-- What the next character becomes. -/
  next? : Option Mode := none

private def quote (text : String) : String :=
  text.foldl (init := "") fun result c =>
    if c.val < 0x80 && !c.isAlphanum && c != '_' then (result.push '\\').push c else result.push c

private def Output.add (output : Output) (text : String) : Output :=
  if text.isEmpty then output else
  let text := if output.modes.contains .lower then Unicode.lowerCase text
    else if output.modes.contains .upper then Unicode.upperCase text else text
  let changeFirst (change : Char → String) : String := change text.front ++ (text.drop 1).copy
  let text := match output.next? with
    | some .lower => changeFirst Unicode.lower
    | some .upper => changeFirst Unicode.title
    | _ => text
  { output with text := output.text ++ (if output.modes.contains .quote then quote text else text), next? := none }

/-- Starts a mode. Upper and lower case end each other. -/
private def Output.start (output : Output) (mode : Mode) : Output :=
  { output with modes := mode :: if mode == .quote then output.modes else output.modes.filter (· == .quote) }

private def takeWhile (condition : Char → Bool) (text : List Char) : String × List Char :=
  let (taken, rest) := text.span condition
  (.ofList taken, rest)

private def isNameCharacter (c : Char) : Bool := c.isAlphanum || c == '_' || c == ':'

private def character (digits : String) (base : Nat) : String :=
  let number := digits.trimAscii.copy.foldl (init := 0) fun n c =>
    base * n + (if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10)
  .singleton (if number.isValidChar then .ofNat number else '\uFFFD')

/-- Reads the digits of a character, which may be in braces. -/
private def digits (text : List Char) (limit base : Nat) : String × List Char :=
  match text with
  | '{' :: rest =>
    let (digits, rest) := takeWhile (· != '}') rest
    (character digits base, rest.drop 1)
  | _ =>
    let isDigit (c : Char) : Bool := c.isDigit || base == 16 && ('a' <= c.toLower && c.toLower <= 'f')
    let (digits, _) := takeWhile isDigit (text.take limit)
    (character digits base, text.drop digits.length)

private def escape (output : Output) (c : Char) (rest : List Char) : Output × List Char :=
  match c with
  | 'L' => (output.start .lower, rest)
  | 'F' => (output.start .lower, rest)
  | 'U' => (output.start .upper, rest)
  | 'Q' => (output.start .quote, rest)
  | 'E' => ({ output with modes := output.modes.drop 1 }, rest)
  | 'l' => ({ output with next? := some .lower }, rest)
  | 'u' => ({ output with next? := some .upper }, rest)
  | 't' => (output.add "\t", rest)
  | 'n' => (output.add "\n", rest)
  | 'r' => (output.add "\r", rest)
  | 'x' =>
    let (text, rest) := digits rest 2 16
    (output.add text, rest)
  | 'N' =>
    match rest with
    | '{' :: 'U' :: '+' :: rest =>
      let (text, rest) := digits ('{' :: rest) 0 16
      (output.add text, rest)
    | _ => (output, rest)
  | '0' =>
    let (text, rest) := digits rest 2 8
    (output.add text, rest)
  | '1' | '2' | '3' | '4' | '5' | '6' | '7' =>
    let (text, rest) := digits (c :: rest) 3 8
    (output.add text, rest)
  | _ => (output.add (.singleton c), rest)

/-- What follows a dollar sign. Names of variables stand for nothing, as there are none. -/
private def afterDollar (found : Match) (rest : List Char) : Except String (String × List Char) := do
  match rest with
  | [] => throw "Final $ should be \\$ or $name"
  | '&' :: rest => return (found.group 0, rest)
  | '`' :: rest => return (.ofList (found.text.extract 0 found.start).toList, rest)
  | '\'' :: rest => return (.ofList (found.text.extract found.stop found.text.size).toList, rest)
  | '{' :: rest =>
    let (name, rest) := takeWhile (· != '}') rest
    if rest.isEmpty then throw "Missing right curly or square bracket"
    return (group name.trimAscii.copy, rest.drop 1)
  | c :: _ =>
    if c.isDigit then
      let (name, rest) := takeWhile Char.isDigit rest
      return (group name, rest)
    let (_, rest) := takeWhile isNameCharacter (rest.dropWhile Char.isWhitespace)
    return ("", rest)
where
  group (name : String) : String :=
    match name.toNat? with
    | some number => if number == 0 then "" else found.group number
    | none => ""

private partial def expandFrom (found : Match) (output : Output) (rest : List Char) : Except String Output := do
  match rest with
  | [] => return output
  | '"' :: _ | ['\\'] => throw "Can't find string terminator '\"' anywhere before EOF"
  | '\\' :: c :: rest =>
    let (output, rest) := escape output c rest
    expandFrom found output rest
  | '$' :: rest =>
    let (text, rest) ← afterDollar found rest
    expandFrom found (output.add text) rest
  | '@' :: rest =>
    let (name, afterName) := takeWhile isNameCharacter rest
    if name.isEmpty || name.front.isDigit then expandFrom found (output.add "@") rest
    else expandFrom found output afterName
  | _ =>
    let (text, rest) := takeWhile (fun c => !"\\$@\"".contains c) rest
    expandFrom found (output.add text) rest

/-- Fills in a replacement for a match, or says what is wrong with it. -/
def expand (replacement : String) (found : Match) : Except String String :=
  return (← expandFrom found {} replacement.toList).text

end Biber.Replacement
