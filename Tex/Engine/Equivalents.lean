import Tex.ETeX.Groups
import Tex.ETeX.SparseArrays

/-!
# The hash table, `eqtb` and the save stack (§220–§288)
-/

namespace Tex.Engine

/-! ## The hash table (§256–§264) -/

/-- §261. The hash code of the characters of `buffer` from `k` up to `stop`. -/
private partial def hashCode (k stop prime h : Int32) : Proc Int32 := proc do
  if k == stop then return h
  hashCode (k + 1) stop prime ((h + h + (← buffer.get k)) % prime)

/-- §259. The location of the control sequence named by the `l` characters of `buffer` from `j` on. -/
partial def idLookup (j l : Int32) : Proc Pointer := proc do
  let size ← if ← isXeTeX.get then sizeInPool j (j + l) 0 else pure l
  search size (hashBase + (← hashCode j (j + l) (← config (·.hashPrime)) 0))
where
  /-- How many bytes the name takes in the pool from character `k` on, added to `size`. -/
  sizeInPool (k stop size : Int32) : Proc Int32 := proc do
    if k == stop then return size
    sizeInPool (k + 1) stop (size + (← poolSizeOf (← buffer.get k)))
  search (size p : Int32) : Proc Pointer := proc do
    let s ← text p
    if s > 0 then
      if (← length s) == size then
        if ← strEqBuf s j then return p
    let q ← next p
    if q != 0 then search size q
    else if ← noNewControlSequence.get then return undefinedControlSequence
    else insertAfter size p
  /-- §260. Adds the name to the end of the list that `p` is in. -/
  insertAfter (size p : Int32) : Proc Pointer := proc do
    let mut p := p
    if (← text p) > 0 then
      let free ← freeSlot
      setNext p free
      p := free
    strRoom size
    let d ← curLength
    let pool ← poolPtr.get
    for k in downTo (pool - 1) (pool - d) do setPoolChar (k + size) (← poolChar k)
    poolPtr.set (pool - d)
    for k in upTo j (j + l - 1) do appendCharacter (← buffer.get k)
    setText p (← makeString)
    poolPtr.modify (· + d)
    csCount.incr
    return p
  freeSlot : Proc Pointer := proc do
    if (← hashUsed.get) == hashBase then overflow "hash size" (← config (·.hashSize))
    hashUsed.decr
    let p ← hashUsed.get
    if (← text p) == 0 then return p
    freeSlot

/-- Where the control sequence with a name is, if the job has met it. The name has at least two characters, all from ASCII. Unlike
`idLookup`, this leaves everything as it is. -/
partial def knownName? (name : String) : TexM (Option Pointer) := do
  let prime ← config (·.hashPrime)
  search name.toUTF8 (hashBase + name.foldl (init := 0) fun h c => (h + h + Int32.ofNat c.toNat) % prime)
where
  search (name : ByteArray) (p : Pointer) : TexM (Option Pointer) := do
    let s ← text p
    if s > 0 && (← stringBytes s) == name then return some p
    let q ← next p
    if q == 0 then return none
    search name q

/-- §264. Puts a primitive into the hash table, and returns its location. -/
def definePrimitive (primitive : Primitive) : Proc Pointer := proc do
  let name := primitive.name.toUTF8
  let start ← first.get
  let l := Int32.ofNat name.size
  if start + l > (← config (·.bufSize)) + 1 then overflow "buffer size" (← config (·.bufSize))
  let mut k := start
  for c in name do
    buffer.set k ⟨c.toUInt32⟩
    k := k + 1
  let p ← if l == 1 then pure (singleBase + (← buffer.get start)) else idLookup start l
  setEqKind p primitive.cmd levelOne
  setEquiv p primitive.chr
  return p

/-! ## Showing an equivalent (§223–§252) -/

/-- §252. Prints an entry of `eqtb` in symbolic form. -/
def showEqtb (n : Pointer) : Proc Unit := proc do
  if n < activeBase || n > eqtbSize then printChar '?'
  else if n < glueBase then
    let value ← equiv n
    sprintCs n
    printChar '='
    printCmdChr (← eqType n) value
    if (← eqType n) >= callCmd then
      printChar ':'
      showTokenList (← link value) null 32
  else if n < localBase then
    let isMu := n >= muSkipBase || n >= thinMuSkip.loc && n < xeTeXGlueBase
    printCmdChr (if isMu then assignMuGlueCmd else assignGlueCmd) n
    printChar '='
    printSpec (← equiv n) (if isMu then "mu" else "pt")
  else if n < intBase then showCode
  else if n < dimenBase then
    if n < delCodeBase then printCmdChr assignIntCmd n else indexed "delcode" delCodeBase
    printChar '='
    printInt (← equiv n)
  else
    printCmdChr assignDimenCmd n
    printChar '='
    printScaled (← equiv n)
    print "pt"
where
  indexed (name : String) (base : Pointer) : Proc Unit := proc do
    printEsc name
    printInt (n - base)
  /-- §233–§235. An entry in region 4. -/
  showCode : Proc Unit := proc do
    let value ← equiv n
    if n == parShapePtr.loc || n >= eTeXPenaltiesBase && n < boxBase then
      printCmdChr setShapeCmd n
      printChar '='
      if value == null then printChar '0'
      else if n == parShapePtr.loc then printInt (← info value)
      else
        printInt (← penalty value)
        printChar ' '
        printInt (← penalty (value + 1))
        if (← penalty value) > 1 then printEsc "ETC."
    else if n < boxBase then
      printCmdChr assignToksCmd n
      printChar '='
      if value != null then showTokenList (← link value) null 32
    else if n < curFontLoc then
      indexed "box" boxBase
      printChar '='
      if value == null then print "void"
      else
        depthThreshold.set 0
        breadthMax.set 1
        showNodeList value
    else if n < catCodeBase then
      if n == curFontLoc then print "current font"
      else if n < mathFontBase + scriptSize then indexed "textfont" mathFontBase
      else if n < mathFontBase + scriptScriptSize then indexed "scriptfont" (mathFontBase + scriptSize)
      else indexed "scriptscriptfont" (mathFontBase + scriptScriptSize)
      printChar '='
      printEscStr (← fontIdText value)
    else
      if n < lcCodeBase then indexed "catcode" catCodeBase
      else if n < ucCodeBase then indexed "lccode" lcCodeBase
      else if n < sfCodeBase then indexed "uccode" ucCodeBase
      else if n < mathCodeBase then indexed "sfcode" sfCodeBase
      else indexed "mathcode" mathCodeBase
      printChar '='
      printInt (if n < mathCodeBase || (← isXeTeX.get) then value else mathNumber value)

/-! ## Saving and restoring (§268–§283) -/

/-- §273 -/
@[inline] def checkFullSaveStack : TexM Unit := do
  let used ← savePtr.get
  if used > (← maxSaveStack.get) then
    maxSaveStack.set used
    if used > (← config (·.saveSize)) - 7 then overflow "save size" (← config (·.saveSize))

/-- §274. Begins a group. In extended mode, the line where it starts comes before its boundary. -/
def newSaveLevel (c : Int32) : Proc Unit := proc do
  checkFullSaveStack
  if ← eTeXMode.get then
    setSaved 0 (← line.get)
    savePtr.incr
  let p ← savePtr.get
  setSave p levelBoundary (← curGroup.get) (← curBoundary.get)
  if (← curLevel.get) == maxQuarterword then overflow "grouping levels" maxQuarterword
  curBoundary.set p
  curGroup.set c
  if (← tracingGroups.get) > 0 then groupTrace false
  curLevel.incr
  savePtr.set (p + 1)

/-- §275. Lets go of what an entry with the given type and value refers to. -/
def eqDestroy (type value : Int32) : Proc Unit := proc do
  if type >= callCmd then
    if type <= longOuterCallCmd then deleteTokenRef value
    else if type == glueRefCmd then deleteGlueRef value
    else if type == shapeRefCmd then
      if value != null then
        let n ← info value
        freeNode value (n + n + 1)
    else if type == boxRefCmd then flushNodeList value
  else if (type == registerCmd || type == toksRegisterCmd) && isElement value then deleteSaRef value

/-- §276. Saves an entry whose level is `l`. -/
def eqSave (p : Pointer) (l : Int32) : Proc Unit := proc do
  checkFullSaveStack
  let k ← savePtr.get
  if l == levelZero then
    setSave k restoreZero l p
    savePtr.set (k + 1)
  else
    saveStack.set (2 * k) (← equiv p)
    saveStack.set (2 * k + 1) (← eqKind p)
    setSave (k + 1) restoreOldValue l p
    savePtr.set (k + 2)

/-- §284. Traces what an assignment or the end of a group did to an entry. -/
private def restoreTrace (p : Pointer) (what : String) : Proc Unit := proc do
  beginDiagnostic
  printChar '{'
  print what
  printChar ' '
  showEqtb p
  printChar '}'
  endDiagnostic false

@[inline] private def assignTrace (p : Pointer) (what : String) : TexM Unit := do
  if (← tracingAssigns.get) > 0 then restoreTrace p what

/-- §277. Gives an entry a new type and value until the end of the group. -/
def eqDefine (p : Pointer) (type value : Int32) : Proc Unit := proc do
  let kind ← eqKind p
  if upper kind == type && (← equiv p) == value && (← eTeXMode.get) then
    assignTrace p "reassigning"
    return ← eqDestroy type value
  assignTrace p "changing"
  let level ← curLevel.get
  if lower kind == level then eqDestroy (upper kind) (← equiv p)
  else if level > levelOne then eqSave p (lower kind)
  setEqKind p type level
  setEquiv p value
  assignTrace p "into"

/-- §278. Gives an integer or dimension a new value until the end of the group. -/
def eqWordDefine (p : Pointer) (value : Int32) : Proc Unit := proc do
  if (← equiv p) == value && (← eTeXMode.get) then return ← assignTrace p "reassigning"
  assignTrace p "changing"
  let saved ← wordLevel p
  let level ← curLevel.get
  if saved != level then
    eqSave p saved
    setWordLevel p level
  setEquiv p value
  assignTrace p "into"

/-- §279. Gives an entry a new type and value in all groups. -/
def geqDefine (p : Pointer) (type value : Int32) : Proc Unit := proc do
  assignTrace p "globally changing"
  eqDestroy (← eqType p) (← equiv p)
  setEqKind p type levelOne
  setEquiv p value
  assignTrace p "into"

/-- §279. Gives an integer or dimension a new value in all groups. -/
def geqWordDefine (p : Pointer) (value : Int32) : Proc Unit := proc do
  assignTrace p "globally changing"
  setEquiv p value
  setWordLevel p levelOne
  assignTrace p "into"

/-- §280. Saves a token to be read after the current group. -/
def saveForAfter (t : Int32) : Proc Unit := proc do
  if (← curLevel.get) > levelOne then
    checkFullSaveStack
    let k ← savePtr.get
    setSave k insertToken levelZero t
    savePtr.set (k + 1)

/-- §281. Ends a group: undoes its local assignments and reads the tokens saved for after it. -/
partial def unsave : Proc Unit := proc do
  if (← curLevel.get) > levelOne then
    curLevel.decr
    popSaved false
  else confusion "curlevel"
where
  /-- §282. `hasToken` is whether the input starts with a list of the tokens found so far, which only extended mode
  makes. -/
  popSaved (hasToken : Bool) : Proc Unit := proc do
    savePtr.decr
    let k ← savePtr.get
    let type ← saveType k
    let p ← saveIndex k
    if type == levelBoundary then
      if (← tracingGroups.get) > 0 then groupTrace true
      if (← grpStack.get (← inOpen.get)) == (← curBoundary.get) then groupWarning
      curGroup.set (← saveLevel k)
      curBoundary.set p
      if ← eTeXMode.get then savePtr.decr
    else if type == insertToken then
      if hasToken then prependToken p
      else
        let t ← curTok.get
        curTok.set p
        backInput
        curTok.set t
      popSaved (← eTeXMode.get)
    else if type == restoreOldValue then
      savePtr.set (k - 1)
      restore p (← saveLevel k) (← saveStack.get (2 * k - 2)) (← saveStack.get (2 * k - 1))
      popSaved hasToken
    else if type == restoreSa then
      saRestore
      saChain.set p
      saLevel.set (← saveLevel k)
      popSaved hasToken
    else
      restore p levelZero (← equiv undefinedControlSequence) (← eqKind undefinedControlSequence)
      popSaved hasToken
  /-- §326. Puts the token `t` in front of the list that the input starts with. -/
  prependToken (t : Int32) : Proc Unit := proc do
    let p ← getAvail
    setInfo p t
    setLink p (← loc.get)
    loc.set p
    start.set p
    if t < rightBraceLimit then
      if t < leftBraceLimit then alignState.decr else alignState.incr
  /-- §283. Gives `p` its saved value, unless it has a global one. -/
  restore (p : Pointer) (level value kind : Int32) : Proc Unit := proc do
    if p < intBase then
      if (← eqLevel p) == levelOne then
        eqDestroy (upper kind) value
        trace p "retaining"
      else
        eqDestroy (← eqType p) (← equiv p)
        setEquiv p value
        eqtb.set (2 * p + 1) kind
        trace p "restoring"
    else if (← wordLevel p) != levelOne then
      setEquiv p value
      setWordLevel p level
      trace p "restoring"
    else trace p "retaining"
  trace (p : Pointer) (what : String) : Proc Unit := proc do
    if (← tracingRestores.get) > 0 then restoreTrace p what

/-- §288. Fixes the magnification for the rest of the job. -/
def prepareMag : Proc Unit := proc do
  let previous ← magSet.get
  if previous > 0 && (← mag.get) != previous then
    printErr "Incompatible magnification ("
    printInt (← mag.get)
    print ");"
    printNl " the previous value will be retained"
    help #["I can handle only one magnification ratio per job. So I've",
      "reverted to the magnification you used earlier on this run."]
    intError previous
    geqWordDefine mag.loc previous
  if (← mag.get) <= 0 || (← mag.get) > 32768 then
    printErr "Illegal magnification has been changed to 1000"
    help #["The magnification ratio must be between 1 and 32768."]
    intError (← mag.get)
    geqWordDefine mag.loc 1000
  magSet.set (← mag.get)

end Tex.Engine
