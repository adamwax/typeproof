import Tex.Engine.Arithmetic
import Tex.Engine.Lines

/-!
# Reporting errors (§72–§98)

TeX has no way to be interrupted from outside, so `check_interrupt` and `pause_for_instructions` are left out.
-/

namespace Tex.Engine

/-- §73. Starts an error message. -/
def printErr (message : String) : Proc Unit := proc do
  printNl "! "
  print message

/-- §79. Says what to print if the next error leaves the user wondering. -/
def help (lines : Array String) : Proc Unit := proc do (← env).helpLine.set lines

/-- Prints the help for the current error and forgets it, starting each line with `start` and ending it with `stop`. -/
private def giveHelp (lines : Array String) (printLine : String → Proc Unit) : Proc Unit := proc do
  for line in lines do printLine line
  help #[]

/-- §83–§89. The name of the file that the innermost level shown by `showContext` comes from. -/
private def shownFile : Proc StrNumber := proc do
  let level ← basePtr.get
  if level > 0 then inputStack.get (8 * level + 5) else return 0

/-- §92. Makes sure that a fatal error is printed wherever it can be. -/
def normalizeSelector : Proc Unit := proc do
  selector.set (if ← logOpened.get then termAndLog else termOnly)
  if (← jobName.get) == 0 then openLogFile
  if (← interaction.get) == batchMode then selector.decr

/-- Where the job is in some of its files, as far as they are from the project. Only a process that stays knows that. -/
def openFiles (files : Array TextFile) : TexM (Array OpenFile) := do
  let some knowledge := (← env).knowledge? | return #[]
  let { readings, .. } ← knowledge.dealings.get
  return files.filterMap fun { reading, next, .. } => do
    guard (reading > 0)
    let { path, version, .. } ← readings[reading - 1]?
    return { path, version, next }

/-- Notes the error whose message has just been printed, for a process that stays. -/
private def noteError : Proc Unit := proc do
  let { knowledge?, termOut, logFile, inputFile, errorNotes, .. } ← env
  if knowledge?.isNone then return
  let printed ← if ← logOpened.get then logFile.get else termOut.get
  let mut start := printed.size
  while start > 1 && !(printed[start - 2]! == '\n'.toUInt8 && printed[start - 1]! == '!'.toUInt8) do start := start - 1
  -- Some messages have the number of a line in them, which changes all the time.
  let look := printed.foldl (init := (0 : UInt64)) (start := start) fun look byte =>
    if byte == '\n'.toUInt8 || '0'.toUInt8 ≤ byte && byte ≤ '9'.toUInt8 then look else mixHash look byte.toUInt64
  -- Where a page ends says nothing about what is wrong with its head.
  let file? ← if ← outputActive.get then pure none else pure (← openFiles (← inputFile.get)).back?
  errorNotes.modify (·.push { look, file? })

mutual

/-- §82. Completes an error message, shows where the error was, and lets the user respond. -/
partial def error : Proc Unit := proc do
  if (← history.get) < errorMessageIssued then history.set errorMessageIssued
  noteError
  printChar '.'
  showContext
  if ← config (·.haltsOnError) then
    history.set fatalErrorStop
    jumpOut
  if (← interaction.get) == errorStopMode then return ← getAdvice
  errorCount.incr
  if (← errorCount.get) == 100 then
    printNl "(That makes 100 errors; please try again.)"
    history.set fatalErrorStop
    jumpOut
  explainInLog

/-- §90. Puts the help message on the transcript file. -/
partial def explainInLog : Proc Unit := proc do
  if (← interaction.get) > batchMode then selector.decr
  if ← useErrHelp.get then
    printLn
    giveErrHelp
  else giveHelp (← (← env).helpLine.get) printNl
  printLn
  if (← interaction.get) > batchMode then selector.incr
  printLn

/-- §83. Does what the user asks until it is time to go on. -/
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

/-- §88. Deletes the one or two digits' worth of tokens that the user asked for. -/
partial def deleteTokens (c : Int32) : Proc Unit := proc do
  let savedTok ← curTok.get
  let savedCmd ← curCmd.get
  let savedChr ← curChr.get
  let savedAlign ← alignState.get
  alignState.set 1000000
  let first_ ← first.get
  let d ← buffer.get (first_ + 1)
  let count := if (← last.get) > first_ + 1 && d >= '0' && d <= '9' then c * 10 + d - '0' * 11 else c - '0'
  for _ in upTo 1 count do getToken
  curTok.set savedTok
  curCmd.set savedCmd
  curChr.set savedChr
  alignState.set savedAlign
  help #["I have just deleted some text, as you asked.",
    "You can now delete more, or insert, or whatever."]
  showContext

/-- §89. Prints the help information on the terminal. -/
partial def explain : Proc Unit := proc do
  if ← useErrHelp.get then
    giveErrHelp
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

/-- §87. Makes TeX read what the user types next, before the rest of its input. -/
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
  first.set last_
  limit.set (last_ - 1)

/-- §86. Changes the level of interaction as asked by `Q`, `R` or `S`. -/
partial def changeInteraction (c : Int32) : Proc Unit := proc do
  errorCount.set 0
  interaction.set (batchMode + c - 'Q')
  print "OK, entering "
  if c == 'Q' then
    printEsc "batchmode"
    selector.decr
  else if c == 'R' then printEsc "nonstopmode"
  else printEsc "scrollmode"
  print "..."
  printLn
  updateTerminal

/-- §85. Tells the user what the possible responses are. -/
partial def printMenu : Proc Unit := proc do
  print "Type <return> to proceed, S to scroll future error messages,"
  printNl "R to run without stopping, Q to run quietly,"
  printNl "I to insert something, "
  if (← shownFile) >= 256 then print "E to edit your file,"
  if ← deletionsAllowed.get then printNl "1 or ... or 9 to ignore the next 1 to 9 tokens of input,"
  printNl "H for help, X to quit."

/-- §71. Reads a line from the terminal, and echoes it to the transcript. -/
partial def termInput : Proc Unit := proc do
  updateTerminal
  match ← (← env).terminal.readLine with
  | none => fatalError "End of file on the terminal!"
  | some line => storeLine line 0 line.size
  termOffset.set 0
  selector.decr
  for k in upTo (← first.get) ((← last.get) - 1) do printCharacter (← buffer.get k)
  printLn
  selector.incr

/-- §71. Asks the user for a line. -/
partial def promptInput (prompt : String) : Proc Unit := proc do
  print prompt
  termInput

/-- §93. Reports an error that is the end of the job. -/
partial def succumb : Proc Unit := proc do
  if (← interaction.get) == errorStopMode then interaction.set scrollMode
  if ← logOpened.get then error
  history.set fatalErrorStop
  jumpOut

/-- §93 -/
partial def fatalError (reason : String) : Proc Unit := proc do
  normalizeSelector
  printErr "Emergency stop"
  help #[reason]
  succumb

end

set_option compiler.ignoreBorrowAnnotation true in
/-- §94 -/
@[export leantex_overflow] def overflowImpl (what : String) (n : Int32) : Proc Unit := proc do
  normalizeSelector
  printErr "TeX capacity exceeded, sorry ["
  print what
  printChar '='
  printInt n
  printChar ']'
  help #["If you really absolutely need more capacity,", "you can ask a wizard to enlarge me."]
  succumb

/-- §95. Stops because something impossible happened at `place`. -/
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

/-- §91. Completes an error message about the number `n`. -/
def intError (n : Int32) : Proc Unit := proc do
  print " ("
  printInt n
  printChar ')'
  error

end Tex.Engine
