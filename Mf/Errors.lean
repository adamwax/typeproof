import Mf.Printing

/-!
# Reporting errors (§67–§94)

Metafont has no way to be interrupted from outside, so `check_interrupt` and `pause_for_instructions` are left out.
-/

namespace Mf

open Tex

/-- §68. Starts an error message. -/
def printErr (message : String) : Proc Unit := proc do
  printNl "! "
  print message

/-- §74. Says what to print if the next error leaves the user wondering. -/
def help (lines : Array String) : Proc Unit := proc do (← env).helpLine.set lines

/-- §94. Starts to report that `s` is missing. -/
def missingErr (s : String) : Proc Unit := proc do
  printErr "Missing `"
  print s
  print "' has been inserted"

/-- Prints the help for the current error and forgets it, starting each line with `start` and ending it with `stop`. -/
private def giveHelp (lines : Array String) (printLine : String → Proc Unit) : Proc Unit := proc do
  for line in lines do printLine line
  help #[]

/-- §85. Prints the string `errHelp`. A `%` in it ends a line, and `%%` stands for `%`. -/
private partial def printErrHelp : Proc Unit := proc do
  let s ← errHelp.get
  go (← strStart.get s) (← strStart.get (s + 1))
where
  go (j stop : Int32) : Proc Unit := proc do
    if j < stop then
      let c ← poolChar j
      if c != '%' then
        printStr c
        go (j + 1) stop
      else if j + 1 == stop || (← poolChar (j + 1)) != '%' then
        printLn
        go (j + 1) stop
      else
        printChar '%'
        go (j + 2) stop

/-- §79. Whether the innermost level shown by `showContext` is a file. Then its name goes to `f`. -/
private def shownFile : Proc StrNumber := proc do
  let level ← filePtr.get
  if level > 0 then inputStack.get (5 * level + 4) else return 0

/-- §87. Makes sure that a fatal error is printed wherever it can be. -/
def normalizeSelector : Proc Unit := proc do
  selector.set (if ← logOpened.get then termAndLog else termOnly)
  if (← jobName.get) == 0 then openLogFile
  if (← interaction.get) == batchMode then selector.decr

mutual

/-- §77. Completes an error message, shows where the error was, and lets the user respond. -/
partial def error : Proc Unit := proc do
  if (← history.get) < errorMessageIssued then history.set errorMessageIssued
  printChar '.'
  showContext
  if (← interaction.get) == errorStopMode then return ← getAdvice
  errorCount.incr
  if (← errorCount.get) == 100 then
    printNl "(That makes 100 errors; please try again.)"
    history.set fatalErrorStop
    jumpOut
  explainInLog

/-- §86. Puts the help message on the transcript file. -/
partial def explainInLog : Proc Unit := proc do
  if (← interaction.get) > batchMode then selector.decr
  if ← useErrHelp.get then
    printNl ""
    printErrHelp
  else giveHelp (← (← env).helpLine.get) printNl
  printLn
  if (← interaction.get) > batchMode then selector.incr
  printLn

/-- §78. Does what the user asks until it is time to go on. -/
partial def getAdvice : Proc Unit := proc do
  if (← interaction.get) != errorStopMode then return
  clearForErrorPrompt
  promptInput "? "
  let first_ ← first.get
  if (← last.get) == first_ then return
  let c ← buffer.get first_
  let c := if c >= 'a' then c + 'A' - 'a' else c
  if c >= '0' && c <= '9' && (← deletionsAllowed.get) then
    deleteTokens c
    getAdvice
  else if c == 'E' && (← shownFile) >= 256 then
    printNl "You want to edit file "
    slowPrint (← shownFile)
    print " at line "
    printInt (← line.get)
    interaction.set scrollMode
    jumpOut
  else if c == 'H' then
    explain
    getAdvice
  else if c == 'I' then insertText
  else if c == 'Q' || c == 'R' || c == 'S' then changeInteraction c
  else if c == 'X' then
    interaction.set scrollMode
    jumpOut
  else
    printMenu
    getAdvice

/-- §83. Deletes the one or two digits' worth of tokens that the user asked for. -/
partial def deleteTokens (c : Int32) : Proc Unit := proc do
  let savedCmd ← curCmd.get
  let savedMod ← curMod.get
  let savedSym ← curSym.get
  let first_ ← first.get
  let d ← buffer.get (first_ + 1)
  let count := if (← last.get) > first_ + 1 && d >= '0' && d <= '9' then c * 10 + d - '0' * 11 else c - '0'
  for _ in upTo 1 count do
    getNext
    if (← curCmd.get) == stringTokenCmd then deleteStrRef (← curMod.get)
  curCmd.set savedCmd
  curMod.set savedMod
  curSym.set savedSym
  help #["I have just deleted some text, as you asked.",
    "You can now delete more, or insert, or whatever."]
  showContext

/-- §84. Prints the help information on the terminal. -/
partial def explain : Proc Unit := proc do
  if ← useErrHelp.get then
    printErrHelp
    useErrHelp.set false
  else
    let lines ← (← env).helpLine.get
    let lines := if lines.isEmpty then #["Sorry, I don't know how to help in this situation.",
      "Maybe you should try asking a human?"] else lines
    giveHelp lines fun line => proc do print line; printLn
  help #["Sorry, I already gave what help I could...",
    "Maybe you should try asking a human?",
    "An error might have occurred before I noticed any problems.",
    "``If all else fails, read the instructions.''"]

/-- §82. Makes Metafont read what the user types next, before the rest of its input. -/
partial def insertText : Proc Unit := proc do
  beginFileReading
  let first_ ← first.get
  if (← last.get) > first_ + 1 then
    loc.set (first_ + 1)
    buffer.set first_ ' '
  else
    promptInput "insert>"
    loc.set first_
  let last_ ← last.get
  first.set (last_ + 1)
  limit.set last_

/-- §81. Changes the level of interaction as asked by `Q`, `R` or `S`. -/
partial def changeInteraction (c : Int32) : Proc Unit := proc do
  errorCount.set 0
  interaction.set (batchMode + c - 'Q')
  print "OK, entering "
  if c == 'Q' then
    print "batchmode"
    selector.decr
  else if c == 'R' then print "nonstopmode"
  else print "scrollmode"
  print "..."
  printLn
  updateTerminal

/-- §80. Tells the user what the possible responses are. -/
partial def printMenu : Proc Unit := proc do
  print "Type <return> to proceed, S to scroll future error messages,"
  printNl "R to run without stopping, Q to run quietly,"
  printNl "I to insert something, "
  if (← shownFile) >= 256 then print "E to edit your file,"
  if ← deletionsAllowed.get then printNl "1 or ... or 9 to ignore the next 1 to 9 tokens of input,"
  printNl "H for help, X to quit."

/-- §66. Reads a line from the terminal, and echoes it to the transcript. -/
partial def termInput : Proc Unit := proc do
  updateTerminal
  match ← (← env).terminal.readLine with
  | none => fatalError "End of file on the terminal!"
  | some line => storeLine line 0 line.size
  termOffset.set 0
  selector.decr
  for k in upTo (← first.get) ((← last.get) - 1) do printStr (← buffer.get k)
  printLn
  buffer.set (← last.get) '%'
  selector.incr

/-- §66. Asks the user for a line. -/
partial def promptInput (prompt : String) : Proc Unit := proc do
  print prompt
  termInput

/-- §88. Reports an error that is the end of the job. -/
partial def succumb : Proc Unit := proc do
  if (← interaction.get) == errorStopMode then interaction.set scrollMode
  if ← logOpened.get then error
  history.set fatalErrorStop
  jumpOut

/-- §88 -/
partial def fatalError (reason : String) : Proc Unit := proc do
  normalizeSelector
  printErr "Emergency stop"
  help #[reason]
  succumb

end

set_option compiler.ignoreBorrowAnnotation true in
/-- §89 -/
@[export leanmf_overflow] def overflowImpl (what : String) (n : Int32) : Proc Unit := proc do
  normalizeSelector
  printErr "METAFONT capacity exceeded, sorry ["
  print what
  printChar '='
  printInt n
  printChar ']'
  help #["If you really absolutely need more capacity,", "you can ask a wizard to enlarge me."]
  succumb

/-- §90. Stops because something impossible happened at `place`. -/
def confusion (place : String) : Proc Unit := proc do
  normalizeSelector
  if (← history.get) < errorMessageIssued then
    printErr "This can't happen ("
    print place
    printChar ')'
    help #["I'm broken. Please show this to someone who can fix can fix"]
  else
    printErr "I can't go on meeting you like this"
    help #["One of your faux pas seems to have wounded me deeply...",
      "in fact, I'm barely conscious. Please fix it and try again."]
  succumb

end Mf
