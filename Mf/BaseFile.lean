import Mf.GfFile
import Tex.Machine.Dump

/-!
# Base files (§1183–§1201)

INIMF saves its state in a base file, and other jobs start from there.
-/

namespace Mf

open Tex

/-- §1190. The first number of every base file, which has to change when the layout of the file or of a table does. -/
private def baseVersion : Int32 := 0x424D4601

/-- §1190. What the capacities have to be for a base to fit. -/
private def constants : MfM (List Int32) :=
  return [baseVersion, memMin, ← config (·.memTop), ← config (·.hashSize), ← config (·.hashPrime), ← config (·.maxInOpen)]

/-! ## Dumping -/

/-- Writes the words of `mem` from `p` to `q`. -/
private def dumpWords (out : Dump Env) (p q : Pointer) : Proc Unit :=
  out.cells (memAt + 2 * p.toUInt32) (memAt + 2 * (q + 1).toUInt32)

/-- §1192 -/
private def dumpStrings (out : Dump Env) : Proc Unit := proc do
  let pool ← poolPtr.get
  let strings ← strPtr.get
  out.int pool
  out.int strings
  out.table strStart 1 0 strings
  out.table strPool 1 0 (pool / 4)
  printLn
  printInt strings
  print " strings of total length "
  printInt pool

/-- §1194. Writes the words in use, and takes stock of them. -/
private partial def dumpMemory (out : Dump Env) : Proc Unit := proc do
  sortAvail
  varUsed.set 0
  let hiMin ← hiMemMin.get
  let last ← memEnd.get
  out.int (← loMemMax.get)
  out.int (← rover.get)
  let count ← low memMin (← rover.get) 0
  dynUsed.set (last + 1 - hiMin - (← freeCount (← avail.get) 0))
  out.int hiMin
  out.int (← avail.get)
  dumpWords out hiMin last
  out.int (← varUsed.get)
  out.int (← dynUsed.get)
  printLn
  printInt (count + last + 1 - hiMin)
  print " memory locations dumped; current usage is "
  printInt (← varUsed.get)
  printChar '&'
  printInt (← dynUsed.get)
where
  /-- Writes the words below `hiMemMin` from `p` on, but of a free node, of which `q` is the first, only two. -/
  low (p q : Pointer) (count : Int32) : Proc Int32 := proc do
    dumpWords out p (q + 1)
    varUsed.modify (· + q - p)
    let count := count + q + 2 - p
    let p := q + (← nodeSize q)
    let q ← rlink q
    if q != (← rover.get) then return ← low p q count
    let loMax ← loMemMax.get
    varUsed.modify (· + loMax - p)
    dumpWords out p loMax
    return count + loMax + 1 - p
  freeCount (p : Pointer) (n : Int32) : Proc Int32 := proc do
    if p == null then return n else freeCount (← link p) (n + 1)

/-- §1196. Writes the symbolic tokens: after the location of each one up to `hashUsed` comes the token, and after them 0. -/
private def dumpSymbols (out : Dump Env) : Proc Unit := proc do
  let used ← hashUsed.get
  out.int used
  stCount.set ((← frozenInaccessible) - 1 - used)
  for p in upTo 1 used do
    if (← text p) != 0 then
      out.int p
      out.table hash 2 p p
      out.table eqtb 2 p p
      stCount.incr
  out.int 0
  out.table hash 2 (used + 1) (← hashEnd)
  out.table eqtb 2 (used + 1) (← hashEnd)
  out.int (← stCount.get)
  printLn
  printInt (← stCount.get)
  print " symbolic tokens"

/-- §1200. Names the base after the job and the date, and chooses the file for it, whose name this returns. -/
private def beginDump : MfM String := do
  selector.set newString
  print " (preloaded base="
  printStr (← jobName.get)
  printChar ' '
  printInt (roundUnscaled (← year.get))
  printChar '.'
  printInt (roundUnscaled (← month.get))
  printChar '.'
  printInt (roundUnscaled (← day.get))
  printChar ')'
  selector.set (if (← interaction.get) == batchMode then logOnly else termAndLog)
  strRoom 1
  let ident ← makeString
  baseIdent.set ident
  strRef.set ident maxStrRef
  packJobName baseExtension
  let name ← openForOutput "base file name" baseExtension
  printNl "Beginning to dump on file "
  slowPrint name
  let file := decode (← stringBytes name)
  flushString name
  printNl ""
  slowPrint ident
  return file

/-- §1186. Writes the base file. -/
def storeBaseFile : Proc Unit := proc do
  let file ← beginDump
  let out : Dump Env ← Dump.new (ε := Env)
  for x in ← constants do out.int x
  dumpStrings out
  dumpMemory out
  dumpSymbols out
  let count ← intPtr.get
  out.int count
  out.table internals 1 1 count
  out.table intNames 1 1 count
  for x in [← startSym.get, ← interaction.get, ← baseIdent.get, ← bgLoc.get, ← egLoc.get, ← serialNo.get, baseVersion] do
    out.int x
  tracingStats.set 0
  discard (writeBytes file (← out.bytes))

/-! ## Undumping -/

/-- Reads the words of `mem` from `p` to `q`. -/
private def undumpWords (input : Undump Env) (p q : Pointer) : OptionT MfM Unit :=
  input.cells (memAt + 2 * p.toUInt32) (memAt + 2 * (q + 1).toUInt32)

/-- §1189. Reads a size, and says what has to be increased if it is above `high`. -/
private def undumpSize (input : Undump Env) (high : Int32) (what : String) : OptionT MfM Int32 := do
  let x ← input.int 0 maxHalfword
  if x > high then
    wtermLn s!"---! Must increase the {what}"
    failure
  return x

/-- §1193 -/
private def undumpStrings (input : Undump Env) : OptionT MfM Unit := do
  let pool ← undumpSize input (4 * Int32.ofNat strPool.size - (← config (·.poolSize))) "string pool size"
  let strings ← undumpSize input (Int32.ofNat strStart.size - 1 - (← config (·.maxStrings))) "max strings"
  input.table strStart 1 0 strings
  input.table strPool 1 0 (pool / 4)
  for s in upTo 0 strings do strRef.set s maxStrRef
  poolPtr.set pool
  strPtr.set strings

/-- §1195 -/
private partial def undumpMemory (input : Undump Env) : OptionT MfM Unit := do
  let hiStat ← hiMemStatMin
  let top ← config (·.memTop)
  let loMax ← input.int (loMemStatMax + 1000) (hiStat - 1)
  let first ← input.int (loMemStatMax + 1) loMax
  loMemMax.set loMax
  rover.set first
  low loMax first memMin first
  let hiMin ← input.int (loMax + 1) hiStat
  hiMemMin.set hiMin
  avail.set (← input.int null top)
  memEnd.set top
  undumpWords input hiMin top
  varUsed.set (← input.int 0 top)
  dynUsed.set (← input.int 0 top)
where
  low (loMax first p q : Pointer) : OptionT MfM Unit := do
    undumpWords input p (q + 1)
    let p := q + (← nodeSize q)
    let next ← rlink q
    guard (p <= loMax && (q < next || next == first))
    if next == first then undumpWords input p loMax else low loMax first p next

/-- §1197 -/
private partial def undumpSymbols (input : Undump Env) : OptionT MfM Unit := do
  let used ← input.int 1 (← frozenInaccessible)
  hashUsed.set used
  entries used
  input.table hash 2 (used + 1) (← hashEnd)
  input.table eqtb 2 (used + 1) (← hashEnd)
  stCount.set (← input.int 0 (← hashEnd))
where
  entries (used : Pointer) : OptionT MfM Unit := do
    let p ← input.int 0 used
    if p != 0 then
      input.table hash 2 p p
      input.table eqtb 2 p p
      entries used

/-- §1187. Loads a base into a job whose cells are zero except for what `initializeVariables` sets, and returns whether that worked. -/
def loadBaseFile (bytes : ByteArray) : Proc Bool := proc do
  let input ← Undump.new (ε := Env) bytes
  if (← (load input).run).isSome then return true
  wtermLn "(Fatal base file error; I'm stymied)"
  return false
where
  load (input : Undump Env) : OptionT MfM Unit := do
    for x in ← constants do discard (input.int x x)
    undumpStrings input
    undumpMemory input
    undumpSymbols input
    let count ← input.int maxGivenInternal (← config (·.maxInternal))
    intPtr.set count
    input.table internals 1 1 count
    input.table intNames 1 1 count
    startSym.set (← input.int 0 (← frozenInaccessible))
    interaction.set (← input.int batchMode errorStopMode)
    baseIdent.set (← input.int 0 (← strPtr.get))
    bgLoc.set (← input.int 1 (← hashEnd))
    egLoc.set (← input.int 1 (← hashEnd))
    serialNo.set (← input.int 0 elGordo)
    discard (input.int baseVersion baseVersion)

end Mf
