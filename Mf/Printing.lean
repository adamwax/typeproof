import Mf.Strings

/-!
# Printing (§54–§66)

`print` takes one of Metafont's own messages as a Lean `String`. `printStr` takes the number of a string, which for a
single character is its code, and spells out a character that is unprintable; it is `print` in `mf.web`.
-/

namespace Mf

open Tex

/-- §56. Writes to the terminal without regard to `selector` or the length of lines. -/
def wterm (s : String) : Proc Unit := proc do (← env).termOut.modify (· ++ s.toUTF8)
def wtermLn (s : String) : Proc Unit := wterm (s ++ "\n")
/-- §56. Writes to the transcript without regard to `selector` or the length of lines. -/
def wlog (s : String) : Proc Unit := proc do (← env).logFile.modify (· ++ s.toUTF8)
def wlogLn (s : String) : Proc Unit := wlog (s ++ "\n")

/-- §33. Shows the user what has been printed so far. -/
def updateTerminal : Proc Unit := proc do
  let env ← env
  env.terminal.write (← env.termOut.swap .empty)

/-- §57. Ends the current line wherever printing goes. -/
def printLn : Proc Unit := proc do
  let setting ← selector.get
  if setting == termAndLog then
    wterm "\n"
    wlog "\n"
    termOffset.set 0
    fileOffset.set 0
  else if setting == logOnly then
    wlog "\n"
    fileOffset.set 0
  else if setting == termOnly then
    wterm "\n"
    termOffset.set 0

/-- §58. Prints one character. -/
def printChar (c : Int32) : Proc Unit := proc do
  let setting ← selector.get
  let byte := c.toUInt32.toUInt8
  if setting == termAndLog then
    (← env).termOut.modify (·.push byte)
    (← env).logFile.modify (·.push byte)
    termOffset.incr
    fileOffset.incr
    if (← termOffset.get) == (← config (·.maxPrintLine)) then
      wterm "\n"
      termOffset.set 0
    if (← fileOffset.get) == (← config (·.maxPrintLine)) then
      wlog "\n"
      fileOffset.set 0
  else if setting == logOnly then
    (← env).logFile.modify (·.push byte)
    fileOffset.incr
    if (← fileOffset.get) == (← config (·.maxPrintLine)) then printLn
  else if setting == termOnly then
    (← env).termOut.modify (·.push byte)
    termOffset.incr
    if (← termOffset.get) == (← config (·.maxPrintLine)) then printLn
  else if setting == pseudo then
    let tally ← tally.get
    if tally < (← trickCount.get) then trickBuf.set (tally % (← config (·.errorLine))) c
  else if setting == newString then
    if (← poolPtr.get) < (← poolSize) then appendChar c
  tally.incr

/-- Prints one of Metafont's own messages. -/
def print (s : String) : Proc Unit := proc do
  for byte in s.toUTF8 do printChar ⟨byte.toUInt32⟩

/-- §59. Prints string `s`. -/
def printStr (s : StrNumber) : Proc Unit := proc do
  if s < 0 || s >= (← strPtr.get) then print "???"
  else if s < 256 && (← selector.get) > pseudo then printChar s
  else for j in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do printChar (← poolChar j)

/-- §60. Prints string `s`, spelling out each unprintable character in it. -/
def slowPrint (s : StrNumber) : Proc Unit := proc do
  if s < 0 || s >= (← strPtr.get) then print "???"
  else if s < 256 && (← selector.get) > pseudo then printChar s
  else for j in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do printStr (← poolChar j)

/-- §62. Prints `s` at the beginning of a line. -/
def printNl (s : String) : Proc Unit := proc do
  let setting ← selector.get
  if (← termOffset.get) > 0 && odd setting || (← fileOffset.get) > 0 && setting >= logOnly then printLn
  print s

/-- §64 -/
def printInt (n : Int32) : Proc Unit := print (toString n)

/-- §65. Prints the last two digits of a number. -/
def printTwoDigits (n : Int32) : Proc Unit := proc do
  let n := abs n % 100
  printChar ('0' + n / 10)
  printChar ('0' + n % 10)

/-- §103. Prints a scaled number, with just enough decimals to recover it. -/
partial def printScaled (s : Scaled) : Proc Unit := proc do
  if s < 0 then printChar '-'
  let s := abs s
  printInt (s / unity)
  let s := 10 * (s % unity) + 5
  if s != 5 then
    printChar '.'
    decimals s 10
where
  decimals (s delta : Scaled) : Proc Unit := proc do
    let s := if delta > unity then s + 0x8000 - delta / 2 else s
    printChar ('0' + s / unity)
    let s := 10 * (s % unity)
    if s > delta * 10 then decimals s (delta * 10)

/-- §104. Prints two scaled numbers as a pair. -/
def printTwo (x y : Scaled) : Proc Unit := proc do
  printChar '('
  printScaled x
  printChar ','
  printScaled y
  printChar ')'

/-! ## Names of types and operations (§187, §189) -/

/-- §187. The names of the types from `vacuousType` on. -/
private def typeNames : Array String :=
  #["vacuous", "boolean", "unknown boolean", "string", "unknown string", "pen", "unknown pen", "future pen", "path",
    "unknown path", "picture", "unknown picture", "transform", "pair", "numeric", "known numeric", "dependent",
    "proto-dependent", "independent", "token list", "structured", "unsuffixed macro", "suffixed macro"]

example : typeNames.size = suffixedMacroType.toNatClampNeg := by decide

/-- §187 -/
def printType (t : Int32) : Proc Unit := print <|
  if t < vacuousType then "undefined" else typeNames.getD (t - vacuousType).toNatClampNeg "undefined"

/-- §189. The names of the operations from `trueOp` on. -/
private def opNames : Array String :=
  #["true", "false", "nullpicture", "nullpen", "jobname", "readstring", "pencircle", "normaldeviate", "odd", "known",
    "unknown", "not", "decimal", "reverse", "makepath", "makepen", "totalweight", "oct", "hex", "ASCII", "char", "length",
    "turningnumber", "xpart", "ypart", "xxpart", "xypart", "yxpart", "yypart", "sqrt", "mexp", "mlog", "sind", "cosd",
    "floor", "uniformdeviate", "charexists", "angle", "cycle", "+", "-", "*", "/", "++", "+-+", "or", "and", "<", "<=",
    ">", ">=", "=", "<>", "&", "rotated", "slanted", "scaled", "shifted", "transformed", "xscaled", "yscaled", "zscaled",
    "intersectiontimes", "..", "substring", "subpath", "directiontime", "point", "precontrol", "postcontrol",
    "penoffset"]

example : opNames.size = (penOffsetOp - trueOp + 1).toNatClampNeg := by decide

/-- §189 -/
def printOp (c : Int32) : Proc Unit :=
  if c <= numericType then printType c else print (opNames.getD (c - trueOp).toNatClampNeg "..")

/-! ## Traces (§195, §197) -/

/-- §195. Starts a trace, which the terminal shows only if `tracingonline` is positive. -/
def beginDiagnostic : Proc Unit := proc do
  let setting ← selector.get
  oldSetting.set setting
  if (← tracingOnline.get) <= 0 && setting == termAndLog then
    selector.set (setting - 1)
    if (← history.get) == spotless then history.set warningIssued

/-- §195 -/
def endDiagnostic (blankLine : Bool) : Proc Unit := proc do
  printNl ""
  if blankLine then printLn
  selector.set (← oldSetting.get)

/-- §197. Starts a trace of something that was made at the current line. -/
def printDiagnostic (what comment : String) (startsLine : Bool) : Proc Unit := proc do
  beginDiagnostic
  if startsLine then printNl what else print what
  print " at line "
  printInt (← line.get)
  print comment
  printChar ':'

end Mf
