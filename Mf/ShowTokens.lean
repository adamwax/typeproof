import Mf.Functions

/-!
# Showing token lists (§217–§225, §665)
-/

namespace Mf

open Tex

/-- §220. Prints a number between other tokens. A negative one gets brackets, because it can only be a subscript. -/
private def showNumber (v : Scaled) (previous : Int32) : Proc Int32 := proc do
  if previous == digitClass then printChar ' '
  if v >= 0 then
    printScaled v
    return digitClass
  if previous == leftBracketClass then printChar ' '
  printChar '['
  printScaled v
  printChar ']'
  return rightBracketClass

/-- §219. Prints a token that takes two words. -/
private def showLargeToken (p : Pointer) (previous : Int32) : Proc Int32 := proc do
  let t ← type p
  let kind ← nameType p
  if kind == tokenName then
    if t == knownType then return ← showNumber (← value p) previous
    if t == stringType then
      printChar '"'
      slowPrint (← value p)
      printChar '"'
      return stringClass
  else if kind == capsuleName && t >= vacuousType && t <= independentType then
    printChar '('
    printExp p 0
    printChar ')'
    return rightParenClass
  print " BAD"
  return letterClass

/-- §222. Prints the number of a parameter. -/
private def showParameter (r : Int32) : Proc Int32 := proc do
  let suffixes ← suffixBase
  let texts ← textBase
  if r < suffixes then
    print "(EXPR"
    printInt (r - (← exprBase))
  else if r < texts then
    print "(SUFFIX"
    printInt (r - suffixes)
  else
    print "(TEXT"
    printInt (r - texts)
  printChar ')'
  return rightParenClass

/-- §223. Prints the symbolic token named by string `r`, with a space or a period before it if it would run into the
previous token. -/
private def showSymbol (r : StrNumber) (previous : Int32) : Proc Int32 := proc do
  if r < 0 || r >= (← strPtr.get) then
    print " NONEXISTENT"
    return letterClass
  let c := charClass (← poolChar (← strStart.get r))
  if c == previous && !isIsolatedClass c then printChar (if c == letterClass then '.' else ' ')
  slowPrint r
  return c

/-- §218. Prints token `p` after one of class `previous`, and returns its class, or -1 if there is no such token. -/
private def showToken (p : Pointer) (previous : Int32) : Proc Int32 := proc do
  if p < memMin || p > (← memEnd.get) then
    print " CLOBBERED"
    return -1
  if p < (← hiMemMin.get) then return ← showLargeToken p previous
  let r ← info p
  if r >= (← exprBase) then showParameter r
  else if r > 0 then showSymbol (← text r) previous
  else if r < 0 then
    print " IMPOSSIBLE"
    return letterClass
  else
    if previous == leftBracketClass then printChar ' '
    print "[]"
    return rightBracketClass

/-- §320. Remembers in `firstCount` where the tokens begin that have not been read, for `showContext`. -/
def setTrickCount : Proc Unit := proc do
  let tally ← tally.get
  let errorLine ← config (·.errorLine)
  firstCount.set tally
  trickCount.set (max (tally + 1 + errorLine - (← config (·.halfErrorLine))) errorLine)

/-- §217. Prints the token list `p` until `limit` characters are printed, of which `start` count already. The token `q` is
the next one that will be read. -/
partial def showTokenList (p q : Pointer) (limit start : Int32) : Proc Unit := proc do
  tally.set start
  go p percentClass
where
  go (p : Pointer) (previous : Int32) : Proc Unit := proc do
    if p == null then return
    if (← tally.get) >= limit then
      print " ETC."
      return
    if p == q then setTrickCount
    let c ← showToken p previous
    if c >= 0 then go (← link p) c

/-- §665. Shows the text that ran away while a definition, or something else that needs all of the tokens up to its end, was
being read. -/
def runaway : Proc Unit := proc do
  let status ← scannerStatus.get
  if status > flushing then
    printNl "Runaway "
    print (if status == absorbing then "text?" else if status == loopDefining then "loop?" else "definition?")
    printLn
    showTokenList (← link (← holdHead)) null ((← config (·.errorLine)) - 10) 0

end Mf
