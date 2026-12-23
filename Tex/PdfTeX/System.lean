import Tex.Engine.Nest

/-!
# Shell escape

`\write18` has a command for the system, and `\input` and `\openin` can read what one prints. TeX Live only runs a few
programs that are known to be safe, and refuses all others. Here these programs are functions that the job comes with, so
nothing is ever started. Some packages do not work like that. A document that has one of them gets a shell, as if the author
had asked for it.
-/

namespace Tex.Engine

/-- What parts the words of a command. -/
private def isGap (c : Char) : Bool := c == ' ' || c == '\t'

/-- The words of a command, or `none` if its quotation marks are wrong. They have to be double, and a word ends with the one
that closes. `word` is what there is of the current word. -/
private def wordsOf (word : Option String) (isQuoted : Bool) : List Char → Option (List String)
  | [] => if isQuoted then none else some word.toList
  | '\'' :: _ => none
  | '"' :: rest => do
    guard (!isQuoted || rest.head?.all isGap)
    wordsOf (some (word.getD "")) (!isQuoted) rest
  | c :: rest => do
    if isGap c && !isQuoted then return word.toList ++ (← wordsOf none false rest)
    wordsOf (some ((word.getD "").push c)) isQuoted rest

/-- What came of a command. -/
private structure Outcome where
  /-- What the transcript says about it. -/
  verdict : String
  /-- What the program printed, if there is one for the command. -/
  output? : Option ByteArray := none
  /-- What the program says if it fails. -/
  problem? : Option String := none

/-- Runs a command if there is a program for it. -/
private def run (command : String) : TexM Outcome := do
  let { files, programs, shell, hasShell, .. } ← env
  let start (verdict : String) (program : FileAccess → IO (Option String)) : TexM Outcome := do
    match ← (files.printedBy program).toBaseIO with
    | .ok (problem?, output) => return { verdict, output? := some output, problem? }
    | .error problem => return { verdict, output? := some .empty, problem? := some problem.toString }
  if ← hasShell.get then return ← start "executed" (shell.runWith programs · command)
  let (name, rest) := (command.toList.dropWhile isGap).span (!isGap ·)
  let some program := programs.lookup (String.ofList name) | return { verdict := "disabled (restricted)" }
  let some arguments := wordsOf none false rest | return { verdict := "quotation error in system command" }
  /- Where complaints should go is nothing for the program. They are in the transcript in any case. -/
  start "executed safely (allowed)" (program · (arguments.filter (!·.startsWith "2>")))

private def reportProblem (problem? : Option String) : Proc Unit := proc do
  let some problem := problem? | return
  beginNote
  printNl problem
  endDiagnostic true

/-- Carries out the command of a `\write18`. -/
def runSystem (command : ByteArray) : Proc Unit := proc do
  beginNote
  printNl "runsystem("
  for byte in command do printCharacter ⟨byte.toUInt32⟩
  let { verdict, problem?, .. } ← run (decode command)
  print s!")...{verdict}."
  endDiagnostic true
  reportProblem problem?

/-- What the program for a command prints, or `none` if there is no such program. -/
def outputOf (command : String) : TexM (Option ByteArray) := do
  let { output?, problem?, .. } ← run command
  reportProblem problem?
  return output?

end Tex.Engine
