import Tex.Engine.Expand

/-!
# Commands in the wrong mode (§1047–§1051)
-/

namespace Tex.Engine

/-- §1047. Inserts a `$` before the current command, which belongs on the other side of one. -/
def insertDollarSign : Proc Unit := proc do
  backInput
  curTok.set (mathShiftToken + '$')
  printErr "Missing $ inserted"
  help #["I've inserted a begin-math/end-math symbol since I think", "you left one out. Proceed, with fingers crossed."]
  insError

/-- §1049 -/
def youCant : Proc Unit := proc do
  printErr "You can't use `"
  printCmdChr (← curCmd.get) (← curChr.get)
  print "' in "
  printMode (← mode.get)

/-- §1050 -/
def reportIllegalCase : Proc Unit := proc do
  youCant
  help #["Sorry, but I'm not programmed to handle this case;",
    "I'll just pretend that you didn't ask for it.",
    "If you're in the wrong mode, you might be able to",
    "return to the right one by typing `I}' or `I$' or `I\\par'."]
  error

/-- §1051. Whether the mode is one that a paragraph or a display can be in; it is an error if not. -/
def privileged : Proc Bool := proc do
  if (← mode.get) > 0 then return true
  reportIllegalCase
  return false

end Tex.Engine
