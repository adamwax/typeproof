import Tex.Engine.Patterns
import Tex.PdfTeX.Stored

/-!
# Format files (§1299–§1329)

INITEX saves its state in a format file, and other jobs start from there. The file is a sequence of 32-bit numbers, the
least significant byte first. Most of them are cells copied as they are.
-/

namespace Tex.Engine

/-- §1307. The first number of every format file, which has to change when the layout of the file or of a table does. -/
private def formatVersion : Int32 := 0x4C54580F

/-! ## Dumping (§1302–§1326) -/

/-- §1305. A format file being written. -/
private abbrev Output := IO.Ref ByteArray

@[inline] private def pushInt (bytes : ByteArray) (x : Int32) : ByteArray :=
  let x := x.toUInt32
  (((bytes.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

/-- §1305 -/
private def dumpInt (out : Output) (x : Int32) : Proc Unit := proc do out.modify (pushInt · x)

/-- Writes the cells from `first` up to `stop`. -/
private partial def dumpCells (out : Output) (first stop : UInt32) : Proc Unit := proc do
  out.set (← go first (← out.swap .empty))
where
  go (cell : UInt32) (bytes : ByteArray) : TexM ByteArray := do
    if cell == stop then return bytes
    go (cell + 1) (pushInt bytes (← readCell cell))

/-- Writes the entries of a table from `first` to `last`, of which each takes `width` cells. -/
private def dumpTable (out : Output) (table : Table) (width : UInt32) (first last : Int32) : Proc Unit :=
  dumpCells out (table.base + width * first.toUInt32) (table.base + width * (last + 1).toUInt32)

/-- Writes the words of `mem` from `p` to `q`. -/
private def dumpWords (out : Output) (p q : Pointer) : Proc Unit :=
  dumpCells out (memAt + 2 * p.toUInt32) (memAt + 2 * (q + 1).toUInt32)

/-- §1309 -/
private def dumpStrings (out : Output) : Proc Unit := proc do
  let pool ← poolPtr.get
  let strings ← strPtr.get
  dumpInt out pool
  dumpInt out strings
  dumpTable out strStart 1 0 strings
  dumpTable out strPool 1 0 (pool / 4)
  printLn
  printInt strings
  print " strings of total length "
  printInt pool

/-- §1311. Writes the words in use, and takes stock of them. -/
private partial def dumpMemory (out : Output) : Proc Unit := proc do
  sortAvail
  varUsed.set 0
  let loMax ← loMemMax.get
  let hiMin ← hiMemMin.get
  let last ← memEnd.get
  dumpInt out loMax
  dumpInt out (← rover.get)
  dumpTable out saRoot 1 intVal interCharVal
  let count ← low memBot (← rover.get) 0
  dyn hiMin last
  dumpInt out hiMin
  dumpInt out (← avail.get)
  dumpWords out hiMin last
  dumpInt out (← varUsed.get)
  dumpInt out (← dynUsed.get)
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
  dyn (hiMin last : Pointer) : Proc Unit := proc do
    dynUsed.set (last + 1 - hiMin - (← freeCount (← avail.get) 0))
  freeCount (p : Pointer) (n : Int32) : Proc Int32 := proc do
    if p == null then return n else freeCount (← link p) (n + 1)

/-- Whether two entries of `eqtb` are the same. -/
private def sameEntry (p q : Pointer) : Proc Bool := proc do
  return (← equiv p) == (← equiv q) && (← eqKind p) == (← eqKind q)

/-- §1315, §1316. Writes `eqtb` from `k` on in pieces: the number of entries up to the first one that is like the next,
those entries, and the number of repetitions of the last of them. -/
private partial def dumpEqtb (out : Output) (k : Pointer) : Proc Unit := proc do
  if k <= eqtbSize then
    let j ← untilRepeated k
    let l ← untilChanged j
    dumpInt out (j + 1 - k)
    dumpTable out eqtb 2 k j
    dumpInt out (l - j)
    dumpEqtb out (l + 1)
where
  untilRepeated (j : Pointer) : Proc Pointer := proc do
    if j == eqtbSize then return j
    if ← sameEntry j (j + 1) then return j else untilRepeated (j + 1)
  untilChanged (j : Pointer) : Proc Pointer := proc do
    if j == eqtbSize then return j
    if ← sameEntry j (j + 1) then untilChanged (j + 1) else return j

/-- §1318. Writes the hash table: after the location of each entry up to `hashUsed` comes the entry, and after them 0. -/
private def dumpHash (out : Output) : Proc Unit := proc do
  let used ← hashUsed.get
  let last := hashBase + (← config (·.hashSize)) - 1
  dumpInt out used
  csCount.set (last - used)
  for p in upTo hashBase used do
    if (← text p) != 0 then
      dumpInt out p
      dumpTable out hash 2 (p - hashBase) (p - hashBase)
      csCount.incr
  dumpInt out 0
  dumpTable out hash 2 (used + 1 - hashBase) (last - hashBase)
  dumpTable out hash 2 (frozenControlSequence - hashBase) (undefinedControlSequence - 1 - hashBase)
  dumpInt out (← csCount.get)
  printLn
  printInt (← csCount.get)
  print " multiletter control sequences"

/-- §1320, §1322 -/
private def dumpFonts (out : Output) : Proc Unit := proc do
  let size ← fmemPtr.get
  let count ← fontPtr.get
  dumpInt out size
  dumpTable out fontInfo 1 0 (size - 1)
  dumpInt out count
  dumpTable out fonts fontCells nullFont count
  let tables ← codeTables.get
  dumpInt out tables
  dumpTable out fontCodes 256 1 tables
  for k in upTo nullFont count do
    printNl "\\font"
    printEscStr (← fontIdText k)
    printChar '='
    printFileName (← fontName.get k) (← fontArea.get k) emptyString
    if ← isOpenType k then
      printErr "Can't \\dump a format with native fonts or font-mappings"
      help #["You really, really don't want to do this.", "It won't work, and only confuses me.",
        "(Load them at runtime, not as part of the format file.)"]
      error
    if (← fontSize.get k) != (← fontDsize.get k) then
      print " at "
      printScaled (← fontSize.get k)
      print "pt"
  printLn
  printInt (size - 7)
  print " words of font info for "
  printInt count
  print " preloaded font"
  if count != 1 then printChar 's'

/-- §1324 -/
private def dumpHyphenation (out : Output) : Proc Unit := proc do
  let count ← hyphCount.get
  dumpInt out count
  for k in upTo 0 (← config (·.hyphSize)) do
    if (← hyphWord.get k) != 0 then
      dumpInt out k
      dumpInt out (← hyphWord.get k)
      dumpInt out (← hyphList.get k)
  printLn
  printInt count
  print " hyphenation exception"
  if count != 1 then printChar 's'
  if ← trieNotReady.get then initTrie
  let size ← trieMax.get
  let ops ← trieOpPtr.get
  dumpInt out size
  dumpInt out (← hyphStart.get)
  dumpInt out (← maxHyphChar.get)
  dumpTable out trie 2 0 size
  dumpInt out ops
  for table in [hyfDistance, hyfNum, hyfNext] do dumpTable out table 1 1 ops
  printNl "Hyphenation trie of length "
  printInt size
  print " has "
  printInt ops
  print " op"
  if ops != 1 then printChar 's'
  print " out of "
  printInt (← config (·.trieOpSize))
  for k in downTo 255 0 do
    let used ← trieUsed.get k
    if used > 0 then
      printNl "  "
      printInt used
      print " for language "
      printInt k
      dumpInt out k
      dumpInt out used

/-- Writes what pdfTeX's primitives have made, after the number of bytes that it takes. -/
private def dumpPdfState (out : Output) : Proc Unit := proc do
  let bytes := (← (← env).pdf.get).toBytes
  dumpInt out (Int32.ofNat bytes.size)
  out.modify (· ++ bytes)

/-- §1328. Names the format after the job and the date, and chooses the file for it. -/
private def beginDump : Proc Unit := proc do
  selector.set newString
  print " (preloaded format="
  printStr (← jobName.get)
  printChar ' '
  printInt (← year.get)
  printChar '.'
  printInt (← month.get)
  printChar '.'
  printInt (← day.get)
  printChar ')'
  selector.set (if (← interaction.get) == batchMode then logOnly else termAndLog)
  strRoom 1
  formatIdent.set (← makeString)
  packJobName formatExtension
  openForOutput "format file name" formatExtension (writeBytes · .empty)
  printNl "Beginning to dump on file "
  slowPrint (← makeNameString)
  flushString
  printNl ""
  slowPrint (← formatIdent.get)

/-- §1302. Writes the format file. -/
def storeFmtFile : Proc Unit := proc do
  if (← savePtr.get) != 0 then
    printErr "You can't dump inside a group"
    help #["`{...\\dump}' is a no-no."]
    succumb
  beginDump
  let file ← currentFile
  let out : Output ← (IO.mkRef ByteArray.empty : BaseIO Output)
  dumpInt out formatVersion
  for x in [memBot, ← config (·.memTop), eqtbSize, ← config (·.hashPrime), ← config (·.hashSize),
      ← config (·.hyphSize)] do dumpInt out x
  for mode in [isXeTeX, eTeXMode] do dumpInt out (if ← mode.get then 1 else 0)
  if !(← isXeTeX.get) then texxetState.set 0
  dumpStrings out
  dumpMemory out
  dumpEqtb out activeBase
  dumpInt out (← parLoc.get)
  dumpInt out (← writeLoc.get)
  dumpHash out
  dumpFonts out
  dumpHyphenation out
  dumpPdfState out
  for x in [← interaction.get, ← formatIdent.get, formatVersion] do dumpInt out x
  tracingStats.set 0
  discard (writeBytes file (← out.get))

/-! ## Undumping (§1303–§1327) -/

/-- §1306. A format file being read, and the position of its next number. -/
private structure Input where
  bytes : ByteArray
  next : IO.Ref Nat

@[inline] private def intAt (bytes : ByteArray) (k : Nat) : Int32 :=
  ⟨(bytes.get! k).toUInt32 ||| (bytes.get! (k + 1)).toUInt32 <<< 8 ||| (bytes.get! (k + 2)).toUInt32 <<< 16
    ||| (bytes.get! (k + 3)).toUInt32 <<< 24⟩

/-- §1306. Reads a number between `low` and `high`, and fails if the next one is not. -/
private def undump (input : Input) (low high : Int32) : OptionT TexM Int32 := do
  let k ← input.next.get
  guard (k + 4 <= input.bytes.size)
  let x := intAt input.bytes k
  guard (x >= low && x <= high)
  input.next.set (k + 4)
  return x

/-- Reads the cells from `first` up to `stop`. -/
private partial def undumpCells (input : Input) (first stop : UInt32) : OptionT TexM Unit := do
  let k ← input.next.get
  let size := 4 * (stop - first).toNat
  guard (k + size <= input.bytes.size)
  input.next.set (k + size)
  go first k
where
  go (cell : UInt32) (k : Nat) : Proc Unit := proc do
    if cell != stop then
      writeCell cell (intAt input.bytes k)
      go (cell + 1) (k + 4)

/-- Reads the entries of a table from `first` to `last`, of which each takes `width` cells. -/
private def undumpTable (input : Input) (table : Table) (width : UInt32) (first last : Int32) : OptionT TexM Unit :=
  undumpCells input (table.base + width * first.toUInt32) (table.base + width * (last + 1).toUInt32)

/-- Reads the words of `mem` from `p` to `q`. -/
private def undumpWords (input : Input) (p q : Pointer) : OptionT TexM Unit :=
  undumpCells input (memAt + 2 * p.toUInt32) (memAt + 2 * (q + 1).toUInt32)

/-- §1306. Reads a size of at least `low`, and says what has to be increased if it is above `high`. -/
private def undumpSize (input : Input) (low high : Int32) (what : String) : OptionT TexM Int32 := do
  let x ← undump input low infinity
  if x > high then
    wtermLn s!"---! Must increase the {what}"
    failure
  return x

/-- §1310 -/
private def undumpStrings (input : Input) : OptionT TexM Unit := do
  let pool ← undumpSize input 0 (4 * Int32.ofNat strPool.size - (← config (·.poolSize))) "string pool size"
  let strings ← undumpSize input 0 (Int32.ofNat strStart.size - 1 - (← config (·.maxStrings))) "max strings"
  undumpTable input strStart 1 0 strings
  undumpTable input strPool 1 0 (pool / 4)
  poolPtr.set pool
  strPtr.set strings
  initPoolPtr.set pool
  initStrPtr.set strings

/-- §1312 -/
private partial def undumpMemory (input : Input) : OptionT TexM Unit := do
  let hiStat ← hiMemStatMin
  let top ← config (·.memTop)
  let loMax ← undump input (loMemStatMax + 1000) (hiStat - 1)
  let first ← undump input (loMemStatMax + 1) loMax
  loMemMax.set loMax
  rover.set first
  undumpTable input saRoot 1 intVal interCharVal
  low loMax first memBot first
  let hiMin ← undump input (loMax + 1) hiStat
  hiMemMin.set hiMin
  avail.set (← undump input null top)
  memEnd.set top
  undumpWords input hiMin top
  varUsed.set (← undump input 0 top)
  dynUsed.set (← undump input 0 top)
where
  low (loMax first p q : Pointer) : OptionT TexM Unit := do
    undumpWords input p (q + 1)
    let p := q + (← nodeSize q)
    let next ← rlink q
    guard (p <= loMax && (q < next || next == first))
    if next == first then undumpWords input p loMax else low loMax first p next

/-- §1317. Reads `eqtb` from `k` on. Repeated entries that are zero have this value already. -/
private partial def undumpEqtb (input : Input) (k : Pointer) : OptionT TexM Unit := do
  if k <= eqtbSize then
    let count ← undump input 1 (eqtbSize + 1 - k)
    undumpTable input eqtb 2 k (k + count - 1)
    let k := k + count
    let repetitions ← undump input 0 (eqtbSize + 1 - k)
    if (← equiv (k - 1)) != 0 || (← eqKind (k - 1)) != 0 then
      for j in upTo k (k + repetitions - 1) do copyEqtb j (k - 1)
    undumpEqtb input (k + repetitions)

/-- §1319 -/
private partial def undumpHash (input : Input) : OptionT TexM Unit := do
  let last := hashBase + (← config (·.hashSize)) - 1
  let used ← undump input hashBase (last + 1)
  hashUsed.set used
  entries used
  undumpTable input hash 2 (used + 1 - hashBase) (last - hashBase)
  undumpTable input hash 2 (frozenControlSequence - hashBase) (undefinedControlSequence - 1 - hashBase)
  csCount.set (← undump input 0 (last + 1))
where
  entries (used : Pointer) : OptionT TexM Unit := do
    let p ← undump input 0 used
    if p != 0 then
      guard (p >= hashBase)
      undumpTable input hash 2 (p - hashBase) (p - hashBase)
      entries used

/-- §1321, §1323 -/
private def undumpFonts (input : Input) : OptionT TexM Unit := do
  let size ← undumpSize input 7 (← config (·.fontMemSize)) "font mem size"
  undumpTable input fontInfo 1 0 (size - 1)
  fmemPtr.set size
  let count ← undumpSize input nullFont (← config (·.fontMax)) "font max"
  undumpTable input fonts fontCells nullFont count
  let tables ← undump input 0 (Int32.ofNat fontCodes.size / 256 - 1)
  undumpTable input fontCodes 256 1 tables
  codeTables.set tables
  fontPtr.set count
  for k in upTo nullFont count do fontUsed.set k 0

/-- §1325 -/
private def undumpHyphenation (input : Input) : OptionT TexM Unit := do
  let count ← undump input 0 (← config (·.hyphSize))
  hyphCount.set count
  for _ in upTo 1 count do
    let k ← undump input 0 (← config (·.hyphSize))
    hyphWord.set k (← undump input 0 (← strPtr.get))
    hyphList.set k (← undump input 0 maxHalfword)
  let size ← undumpSize input 0 (← config (·.trieSize)) "trie size"
  hyphStart.set (← undump input 0 size)
  maxHyphChar.set (← undump input 256 0x10000)
  undumpTable input trie 2 0 size
  trieMax.set size
  let ops ← undumpSize input 0 (← config (·.trieOpSize)) "trie op size"
  for table in [hyfDistance, hyfNum, hyfNext] do undumpTable input table 1 1 ops
  trieOpPtr.set ops
  languages ops 256
  trieNotReady.set false
where
  /-- Reads how many operations each language below `k` has, until there are none left of the first `j`. -/
  languages (j k : Int32) : OptionT TexM Unit := do
    let mut j := j
    let mut k := k
    while j > 0 do
      k := ← undump input 0 (k - 1)
      let used ← undump input 1 j
      trieUsed.set k used
      j := j - used
      opStart.set k j

private def undumpPdfState (input : Input) : OptionT TexM Unit := do
  let size := (← undump input 0 infinity).toNatClampNeg
  let k ← input.next.get
  let state ← OptionT.mk (pure (PdfTex.State.ofBytes? (input.bytes.extract k (k + size))))
  input.next.set (k + size)
  (← env).pdf.set state

/-- §1303. Loads a format into a job whose cells are zero except for what `initializeVariables` sets, and returns whether
that worked. -/
def loadFmtFile (bytes : ByteArray) : Proc Bool := proc do
  let input := { bytes, next := ← (IO.mkRef 0 : BaseIO (IO.Ref Nat)) }
  if (← (load input).run).isSome then return true
  wtermLn "(Fatal format file error; I'm stymied)"
  return false
where
  load (input : Input) : OptionT TexM Unit := do
    for x in [formatVersion, memBot, ← config (·.memTop), eqtbSize, ← config (·.hashPrime), ← config (·.hashSize),
        ← config (·.hyphSize)] do discard (undump input x x)
    for mode in [isXeTeX, eTeXMode] do mode.set ((← undump input 0 1) == 1)
    undumpStrings input
    undumpMemory input
    undumpEqtb input activeBase
    let par ← undump input hashBase frozenControlSequence
    parLoc.set par
    parToken.set (csTokenFlag + par)
    writeLoc.set (← undump input hashBase frozenControlSequence)
    undumpHash input
    undumpFonts input
    undumpHyphenation input
    undumpPdfState input
    interaction.set (← undump input batchMode errorStopMode)
    formatIdent.set (← undump input 0 (← strPtr.get))
    discard (undump input formatVersion formatVersion)

end Tex.Engine
