import Std.Internal.Parsec.String
import Tex.Files

/-!
# A small shell

With `-shell-escape`, TeX Live leaves the command of a `\write18` to the shell of the system, which can do anything. Some
packages only work like that, among them `minted` before version 3. This shell has what they need. It parts a command into
words, runs one program after the other, and puts what a program prints into a file. Here, too, programs are functions that
only know the files of the job, so nothing is ever started.
-/

namespace Tex

open Std.Internal.Parsec Std.Internal.Parsec.String

/-- What a document has if it needs a shell. -/
structure Shell where
  /-- Whether a file with this name and these contents is a package that needs one. -/
  isNeededBy : String → ByteArray → Bool := fun _ _ => false
  /-- The programs that documents can only run with a shell, besides those for files. -/
  programs : List (String × Program) := []

namespace Shell

/-! ## Reading a command -/

/-- A part of a word. -/
private inductive Part where
  | text (text : String)
  /-- What a command prints. -/
  | printed (command : String)

/-- A program with its arguments. -/
private structure Step where
  words : Array (Array Part)
  /-- The file that gets what the program prints. -/
  output? : Option (Array Part)

/-- A text between two marks. A backslash in front of some characters goes. -/
private def marked (mark : Char) (escaped : String) : Parser String :=
  skipChar mark *> manyChars (attempt (skipChar '\\' *> satisfy (escaped.contains ·)) <|> satisfy (· != mark)) <* skipChar mark

private def part : Parser Part :=
  .text <$> marked '\'' "" <|> .text <$> marked '"' "\"\\$`" <|> .printed <$> marked '`' "`\\$"
    <|> .text <$> many1Chars (skipChar '\\' *> any <|> satisfy fun (c : Char) => !" \t\n'\"`&|;<>".contains c)

private def word : Parser (Array Part) := many1 part <* ws

/-- Where the complaints of a program should go, as in `2>/dev/null`. They are in the transcript in any case. -/
private def complaints : Parser Unit := do
  skipString "2>"
  discard <| optional (skipChar '>')
  (skipString "&1" <* ws) <|> discard (ws *> word)

private def step : Parser Step := do
  let spoken := word <* many complaints
  return { words := ← many1 spoken, output? := ← optional (skipChar '>' *> ws *> spoken) }

/-- The programs that a command runs. Behind `&&`, one only runs if the last one has worked, and behind `||` if it has not. -/
private def steps : Parser (Array (String × Step)) := do
  let first ← ws *> step
  return #[("&&", first)] ++ (← many (return (← (pstring "&&" <|> pstring "||") <* ws, ← step)) <* eof)

/-! ## Programs for files -/

/-- The arguments that are not options. -/
private def names (arguments : List String) : List String := arguments.filter (!·.startsWith "-")

private def forFiles : List (String × Program) := [
  -- A folder comes with the first file in it.
  ("mkdir", fun _ _ => return none),
  ("mv", fun files arguments => do
    let [source, target] := names arguments | return some "leantex Warning: mv needs two names."
    if (← files.read source).isNone then return some s!"leantex Warning: mv cannot find {source}."
    files.rename source target
    return none),
  ("rm", fun files arguments => do (names arguments).forM files.remove; return none),
  ("touch", fun files arguments => do
    for name in names arguments do
      if (← files.read name).isNone then files.write name .empty
    return none),
  ("uname", fun files _ => do files.write standardOutput "Linux\n".toUTF8; return none)]

/-! ## Running a command -/

mutual

/-- What a word is once the commands in it have run. If all of it is a command that prints nothing, there is no word. -/
private partial def expand (programs : List (String × Program)) (files : FileAccess) (parts : Array Part) : IO (Option String) := do
  let mut word := ""
  let mut hasText := false
  for part in parts do
    match part with
    | .text text => word := word ++ text; hasText := true
    | .printed command =>
      let (_, output) ← files.printedBy fun files => run programs files command
      word := word ++ (String.fromUTF8Lossy output).trimAsciiEnd
  return if word.isEmpty && !hasText then none else some word

/-- Runs a command with programs. Returns what to tell the author if it fails. -/
private partial def run (programs : List (String × Program)) (files : FileAccess) (command : String) : IO (Option String) := do
  let .ok steps := steps.run command | return some "leantex Warning: this command has something that cannot be done here."
  let mut problem? := none
  for (sign, { words, output? }) in steps do
    if problem?.isSome != (sign == "||") then continue
    let name :: arguments := (← words.filterMapM (expand programs files)).toList | continue
    let find : Program := fun files names => do
      for name in names do
        if !name.startsWith "-" && (programs.lookup name).isNone then return some s!"leantex Warning: there is no program {name}."
        files.write standardOutput s!"{name}\n".toUTF8
      return none
    let program? := if ["command", "which"].contains name then some find else programs.lookup name
    let some program := program? | problem? := some s!"leantex Warning: there is no program {name}."
    let (result?, output) ← files.printedBy fun files => program files arguments
    problem? := result?
    let output? ← output?.bindM (expand programs files)
    files.write (output?.getD standardOutput) output
  return problem?

end

/-- Runs a command. It can use the programs that documents have without a shell, too. -/
def runWith (shell : Shell) (programs : List (String × Program)) (files : FileAccess) (command : String) : IO (Option String) :=
  run (shell.programs ++ programs ++ forFiles) files command

end Shell

end Tex
