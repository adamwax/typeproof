import Pygments.Lexer
import Pygments.Minted.Request
import Pygments.Regex.Machine

/-!
# Which part of the code a listing shows

Options can say where it starts and stops, and what every line loses at its start.
-/

namespace Pygments.Minted

/-! ## Ranges -/

/-- What is left of a text that has another one in it, from what comes before that, that itself, and what comes after it. -/
private abbrev Cut := (before mark after : String) → String

private def isInLine (c : Char) : Bool := c != '\n'

private def starts : List (String × Cut) := [
  ("rangestartstring", fun _ mark after => mark ++ after),
  ("rangestartstringline", fun before mark after => (before.takeEndWhile isInLine).copy ++ mark ++ after),
  ("rangestartafterstring", fun _ _ after => after),
  ("rangestartafterstringline", fun _ _ after => ((after.dropWhile isInLine).drop 1).copy)]

private def stops : List (String × Cut) := [
  ("rangestopstring", fun before mark _ => before ++ mark),
  ("rangestopstringline", fun before mark after => before ++ mark ++ after.takeWhile isInLine),
  ("rangestopbeforestring", fun before _ _ => before),
  ("rangestopbeforestringline", fun before _ _ => (before.dropEndWhile isInLine).copy)]

/-- The options that have a value. -/
private def given (request : Request) (cuts : List (String × Cut)) : List (String × Cut) :=
  cuts.filter fun (name, _) => !(request.option name).isEmpty

/-- Cuts the code where the first of some options says. -/
private def cut (request : Request) (cuts : List (String × Cut)) (code : String) : Except String String := do
  let (name, cut) :: _ := given request cuts | return code
  let mark := request.option name
  let before :: after := code.splitOn mark | return code
  if after.isEmpty then throw s!"Failed to find string for \"{name}\""
  return cut before mark (mark.intercalate after)

/-- What the match with a number is, counted from 1. After an empty match, the search goes on one character later. -/
private partial def findMatch? (regex : Regex) (code : String) (number position fuel : Nat) : Option String := do
  guard (position <= code.utf8ByteSize)
  let next (position : Nat) := (String.Pos.Raw.next code ⟨position⟩).byteIdx
  match regex.matchAt code position fuel with
  | (none, fuel) => findMatch? regex code number (next position) fuel
  | (some { start, stop, .. }, fuel) =>
    if number <= 1 then return String.Pos.Raw.extract code ⟨start⟩ ⟨stop⟩
    findMatch? regex code (number - 1) (if stop == start then next stop else stop) fuel

/-- The part of the code that matches a regular expression. -/
private def matching (request : Request) (code : String) : Except String String := do
  let flags := { isMultiline := request.isOn "rangeregexmultiline", matchesAll := request.isOn "rangeregexdotall" }
  let regex ← match Regex.parse (request.option "rangeregex") flags with
    | .ok regex => pure regex
    | .error problem => throw s!"Failed to compile \"rangeregex\" regular expression: \\detokenize\{{problem}}"
  let number := request.number "rangeregexmatchnumber"
  let some found := findMatch? regex code number 0 10000000
    | let what := if number <= 1 then "match" else s!"match number {number}"
      throw s!"Failed to find {what} with regular expression \"rangeregex\""
  return found

private def range (request : Request) (code : String) : Except String String := do
  let (starts, stops) := (given request starts, given request stops)
  if !(request.option "rangeregex").isEmpty then
    unless starts.isEmpty && stops.isEmpty do
      throw "Cannot use \"rangeregex\" at the same time as range string options"
    return ← matching request code
  for (options, name) in [(starts, "rangestart"), (stops, "rangestop")] do
    if options.length > 1 then throw s!"Cannot use multiple \"{name}\" options at the same time"
  cut request stops (← cut request starts code)

/-! ## Lines -/

/-- The lines of a text, each with what ends it. -/
private def splitLines (code : String) : Array (String × String) :=
  let (lines, line) := code.foldl (init := (#[], "")) fun (lines, line) c =>
    if c == '\n' && line.isEmpty && lines.back?.any (·.2 == "\r") then (lines.modify (lines.size - 1) fun (line, _) => (line, "\r\n"), "")
    else if lineEnds.contains c then (lines.push (line, c.toString), "")
    else (lines, line.push c)
  if line.isEmpty then lines else lines.push (line, "")

/-- Drops so many characters from the start of each line. -/
private def gobble (count : Nat) (lines : Array (String × String)) : String :=
  lines.foldl (fun code (line, lineEnd) => code ++ line.drop count ++ lineEnd) ""

/-- Takes away what makes the code a comment, if every line starts with it. -/
private def uncomment (mark code : String) : String :=
  let lines := splitLines code
  if lines.all fun (line, _) => line.startsWith mark then gobble mark.length lines else code

private def isIndent (c : Char) : Bool := c == ' ' || c == '\t'

/-- What two texts start with. -/
private def sharedStart : List Char → List Char → List Char
  | a :: first, b :: second => if a == b then a :: sharedStart first second else []
  | _, _ => []

/-- Takes away the blanks and tabs that all lines start with. A line that has nothing else becomes empty. -/
def dedent (code : String) : String :=
  let lines := (code.splitOn "\n").map fun line => if line.all isIndent then "" else line
  let indents := (lines.filter (!·.isEmpty)).map fun line => (line.takeWhile isIndent).copy.toList
  let shared := match indents with
    | [] => []
    | indent :: indents => indents.foldl sharedStart indent
  "\n".intercalate (lines.map fun line => (line.drop shared.length).copy)

/-- The part of the code to show, or why there is none. -/
def shownCode (request : Request) (code : String) : Except String String := do
  let code ← range request code
  let mark := request.option "literatecomment"
  let code := if mark.isEmpty then code else uncomment mark code
  let code := if request.isOn "autogobble" then dedent code else code
  let count := request.number "gobble"
  return if count == 0 then code else gobble count (splitLines code)

end Pygments.Minted
