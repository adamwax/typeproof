import Tex.Engine.HyphenPositions

/-!
# Initializing the hyphenation tables (§942–§966)

INITEX collects patterns in a linked trie. When the first paragraph is about to be hyphenated or a format is dumped,
`initTrie` merges the subtries that are the same and packs the rest into `trie`.
-/

namespace Tex.Engine

/-! ## The tables of INITEX (§947, §950) -/

/-- §947, §950. One of six tables with entries from 0 to `trieSize`. They come after `mem`, and entries with the same
number are next to each other. -/
structure InitexTable where
  offset : UInt32

/-- The number of cells that the tables of INITEX take after the last word of `mem`. -/
def initexCells (config : Config) : Nat := 6 * (config.trieSize.toUInt32.toNat + 1)

namespace InitexTable
@[always_inline, inline] private def cell (t : InitexTable) (p : Int32) : TexM UInt32 :=
  config fun c => memAt + 2 * (c.memMax.toUInt32 + 1) + 6 * p.toUInt32 + t.offset
@[always_inline, inline] def get (t : InitexTable) (p : Int32) : TexM Int32 := do readCell (← t.cell p)
@[always_inline, inline] def set (t : InitexTable) (p v : Int32) : TexM Unit := do writeCell (← t.cell p) v
end InitexTable

/-- §947. The character and the operation of a node in the linked trie, its first child and its next sibling. -/
abbrev trieC : InitexTable := ⟨0⟩
abbrev trieO : InitexTable := ⟨1⟩
abbrev trieL : InitexTable := ⟨2⟩
abbrev trieR : InitexTable := ⟨3⟩
/-- §947. Finds equal nodes. -/
abbrev trieHash : InitexTable := ⟨4⟩
/-- §950. Where in `trie` the family that starts at a node goes. -/
abbrev trieRef : InitexTable := trieHash
/-- §950. Nonzero if a family goes there. -/
abbrev trieTaken : InitexTable := ⟨5⟩

/-! ## Operations (§943–§945) -/

/-- §943. The most operations that one language can have. `tex.web` allows 255, too few for the patterns of today. -/
private def maxTrieOp : Int32 := 65535

/-- §943. `trie_op_hash[k]`, where `k` may be negative. -/
private def opHash (k : Int32) : Proc Int32 := proc do trieOpHash.get (k + (← config (·.trieOpSize)))
private def setOpHash (k v : Int32) : Proc Unit := proc do trieOpHash.set (k + (← config (·.trieOpSize))) v

/-- §944. The code in the current language for the level `n` at `d` letters before the end, followed by the program
`v`. -/
private partial def newTrieOp (d n v : Int32) : Proc Int32 := proc do
  let lang ← curLang.get
  let size ← config (·.trieOpSize)
  search lang size ((n + 313 * d + 361 * v + 1009 * lang) % (size + size) - size)
where
  search (lang size h : Int32) : Proc Int32 := proc do
    let l ← opHash h
    if l == 0 then return ← addOp lang size h
    let isSame := (← hyfDistance.get l) == d && (← hyfNum.get l) == n && (← hyfNext.get l) == v
    if isSame && (← trieOpLang.get l) == lang then return ← trieOpVal.get l
    search lang size (if h > -size then h - 1 else size)
  addOp (lang size h : Int32) : Proc Int32 := proc do
    if (← trieOpPtr.get) == size then overflow "pattern memory ops" size
    let used ← trieUsed.get lang
    if used == maxTrieOp then overflow "pattern memory ops per language" maxTrieOp
    trieOpPtr.incr
    let l ← trieOpPtr.get
    let u := used + 1
    trieUsed.set lang u
    hyfDistance.set l d
    hyfNum.set l n
    hyfNext.set l v
    trieOpLang.set l lang
    setOpHash h l
    trieOpVal.set l u
    return u

/-- §945. Brings the operation that belongs at `j` there, and those in its way to their places. -/
private partial def placeOp (j : Int32) : Proc Unit := proc do
  let k ← opHash j
  if k > j then
    for table in [hyfDistance, hyfNum, hyfNext] do
      let t ← table.get k
      table.set k (← table.get j)
      table.set j t
    setOpHash j (← opHash k)
    setOpHash k k
    placeOp j

/-- §945. Sorts the operations by language and code. -/
private def sortOps : Proc Unit := proc do
  opStart.set 0 0
  for j in upTo 1 255 do opStart.set j ((← opStart.get (j - 1)) + (← trieUsed.get (j - 1)))
  let last ← trieOpPtr.get
  for j in upTo 1 last do setOpHash j ((← opStart.get (← trieOpLang.get j)) + (← trieOpVal.get j))
  for j in upTo 1 last do placeOp j

/-! ## Reading patterns (§960–§965) -/

/-- §964. Makes a node for the character `c`, with the next sibling `p`. -/
private def newTrieNode (c p : Int32) : Proc Int32 := proc do
  let size ← config (·.trieSize)
  if (← triePtr.get) == size then overflow "pattern memory" size
  triePtr.incr
  let q ← triePtr.get
  trieR.set q p
  trieL.set q 0
  trieC.set q c
  trieO.set q 0
  return q

/-- §963. The child of node `q` for the character `c`, which is made if there is none. -/
private partial def childFor (q c : Int32) : Proc Int32 := proc do
  let p ← trieL.get q
  if p == 0 || c < (← trieC.get p) then
    let child ← newTrieNode c p
    trieL.set q child
    return child
  siblingFor p
where
  siblingFor (q : Int32) : Proc Int32 := proc do
    if c == (← trieC.get q) then return q
    let p ← trieR.get q
    if p == 0 || c < (← trieC.get p) then
      let sibling ← newTrieNode c p
      trieR.set q sibling
      return sibling
    siblingFor p

/-- §963, §965. Puts the pattern `hc[1..k]` with the levels `hyf[0..k]` into the linked trie. -/
private def insertPattern (k : Int32) : Proc Unit := proc do
  if (← hc.get 1) == 0 then hyf.set 0 0
  if (← hc.get k) == 0 then hyf.set k 0
  let mut v := 0
  for l in downTo k 0 do
    let level ← hyf.get l
    if level != 0 then v := ← newTrieOp (k - l) level v
  hc.set 0 (← curLang.get)
  let mut q := 0
  for l in upTo 0 k do q := ← childFor q (← hc.get l)
  if (← trieO.get q) != 0 then
    printErr "Duplicate pattern"
    help #["(See Appendix H.)"]
    error
  trieO.set q v

/-! ## Hyphenation codes

With `\savinghyphcodes` positive, the `\lccode` of each character is kept in the linked trie next to the patterns of the
language. The sibling of node 0 starts the list of the languages that have such codes, and the children of a language are
the characters. -/

/-- The sibling of node `q` for the language `c`, or of one that comes after it, which is made if there is none. -/
private partial def nodeForLanguage (q c : Int32) : Proc Int32 := proc do
  let p ← trieR.get q
  if p != 0 && c > (← trieC.get p) then return ← nodeForLanguage p c
  if p != 0 && c == (← trieC.get p) then return p
  let new ← newTrieNode c p
  trieR.set q new
  return new

/-- Stores the codes of all characters for the current language, in place of those that were there before. There is at
least one, so that the language can be found. -/
private partial def storeHyphenationCodes : Proc Unit := proc do
  let language ← nodeForLanguage 0 (← curLang.get)
  store language 0 true (← trieL.get language)
where
  /-- Goes on with the character `c`, after node `q`, whose child or sibling `p` can be used again. -/
  store (q c : Int32) (isFirst : Bool) (p : Int32) : Proc Unit := proc do
    let place := if isFirst then trieL else trieR
    if c > 255 then return ← place.set q 0
    let code ← lcCode c
    if code == 0 && !(c == 255 && isFirst) then return ← store q (c + 1) isFirst p
    let p ← if p == 0 then newTrieNode c 0 else pure p
    place.set q p
    trieC.set p c
    trieO.set p code
    store p (c + 1) false (← trieR.get p)

/-- §960. Reads the patterns after `\patterns` into the linked trie. -/
partial def newPatterns : Proc Unit := proc do
  if ← trieNotReady.get then
    setCurLang
    scanLeftBrace
    startPattern
    if (← savingHyphCodes.get) > 0 then storeHyphenationCodes
  else
    printErr "Too late for "
    printEsc "patterns"
    help #["All patterns must be given before typesetting begins."]
    error
    setLink (← garbage) (← scanToks false false)
    flushList (← defRef.get)
where
  startPattern : Proc Unit := proc do
    hyf.set 0 0
    readPattern 0 false
  /-- §961. Goes on after `k` letters. If the last token was a level, a digit that comes next is a letter. -/
  readPattern (k : Int32) (digitSensed : Bool) : Proc Unit := proc do
    getXToken
    let cmd ← curCmd.get
    if cmd == letterCmd || cmd == otherCharCmd then
      let c ← curChr.get
      if digitSensed || c < '0' || c > '9' then readLetter k digitSensed c
      else if k < (← longestWord) then
        hyf.set k (c - '0')
        readPattern k true
      else readPattern k digitSensed
    else if cmd == spacerCmd || cmd == rightBraceCmd then
      if k > 0 then insertPattern k
      if (← curCmd.get) != rightBraceCmd then startPattern
    else
      printErr "Bad "
      printEsc "patterns"
      help #["(See Appendix H.)"]
      error
      readPattern k digitSensed
  /-- §962. Appends the letter `c`, or 0 for a period, which stands for the edge of a word. Of a letter's number, XeTeX keeps
  the lowest 16 bits, so patterns with letters from U+10000 on fit no word. -/
  readLetter (k : Int32) (digitSensed : Bool) (c : Int32) : Proc Unit := proc do
    let letter ← if c == '.' then pure 0 else lcCode c
    curChr.set letter
    if c != '.' && letter == 0 then
      printErr "Nonletter"
      help #["(See Appendix H.)"]
      error
    let letter := letter % 0x10000
    if letter > (← maxHyphChar.get) then maxHyphChar.set letter
    if k < (← longestWord) then
      hc.set (k + 1) letter
      hyf.set (k + 1) 0
      readPattern (k + 1) false
    else readPattern k digitSensed

/-! ## Compressing the trie (§948, §949) -/

/-- §948. The first node seen that is the same as `p`, which may be `p` itself. -/
private partial def trieNode (p : Int32) : Proc Int32 := proc do
  let c ← trieC.get p
  let o ← trieO.get p
  let l ← trieL.get p
  let r ← trieR.get p
  let size ← config (·.trieSize)
  search c o l r size ⟨(c + 1009 * o + 2718 * l + 3142 * r).toUInt32 % size.toUInt32⟩
where
  search (c o l r size h : Int32) : Proc Int32 := proc do
    let q ← trieHash.get h
    if q == 0 then
      trieHash.set h p
      return p
    if (← trieC.get q) == c && (← trieO.get q) == o && (← trieL.get q) == l && (← trieR.get q) == r then return q
    search c o l r size (if h > 0 then h - 1 else size)

/-- §949. Merges the subtries of `p` that are the same, and returns the node that takes the place of `p`. -/
private partial def compressTrie (p : Int32) : Proc Int32 := proc do
  if p == 0 then return 0
  trieL.set p (← compressTrie (← trieL.get p))
  trieR.set p (← compressTrie (← trieR.get p))
  trieNode p

/-! ## Packing the trie (§950–§959, §966)

Until all families have their places, the holes in `trie` form a list that `trieLink` and `trieBack` go through in both
directions. An entry in use has the link 0, and a hole after it as the link back. In TeX, `trie_min` has the first hole after
each character instead, which takes long to keep up with the characters of Unicode.
-/

/-- §950 -/
@[always_inline, inline] private def trieBack (z : Int32) : TexM Int32 := trie.get (2 * z + 1)
@[always_inline, inline] private def setTrieBack (z v : Int32) : TexM Unit := trie.set (2 * z + 1) v

/-- §954. Makes sure that the list of holes goes on after the last place that a family at `h` can take. -/
private def ensureHoles (h : Int32) : Proc Unit := proc do
  let last := h + (← maxHyphChar.get)
  let first := (← trieMax.get) + 1
  if first <= last then
    let size ← config (·.trieSize)
    if size <= last then overflow "pattern memory" size
    for z in upTo first last do
      trieTaken.set z 0
      setTrieLink z (z + 1)
      setTrieBack z (z - 1)
    trieMax.set last

/-- The first hole that is not before `z`. The way there becomes shorter for the next time. -/
private partial def holeFrom (z : Int32) : Proc Int32 := proc do
  if (← trieLink z) != 0 then return z
  let next ← trieBack z
  if (← trieLink next) != 0 then return next
  let further ← trieBack next
  setTrieBack z further
  holeFrom further

/-- §955. Whether there are holes for node `q` and its next siblings in a family at `h`. -/
private partial def fits (h q : Int32) : Proc Bool := proc do
  if q == 0 then return true
  if (← trieLink (h + (← trieC.get q))) == 0 then return false
  fits h (← trieR.get q)

/-- §956. Takes the holes for node `q` and its next siblings in a family at `h`. -/
private partial def takeHoles (h q : Int32) : Proc Unit := proc do
  let z := h + (← trieC.get q)
  let l ← trieBack z
  let r ← trieLink z
  setTrieBack r l
  setTrieLink l r
  setTrieLink z 0
  setTrieBack z r
  let next ← trieR.get q
  if next != 0 then takeHoles h next

/-- §953. Puts the family that starts at `p` into the first place where it fits. -/
private partial def firstFit (p : Int32) : Proc Unit := proc do
  let c ← trieC.get p
  search c (← holeFrom (c + 1))
where
  search (c z : Int32) : Proc Unit := proc do
    let h := z - c
    ensureHoles h
    if (← trieTaken.get h) == 0 && (← fits h (← trieR.get p)) then
      trieTaken.set h 1
      trieRef.set p h
      takeHoles h p
    else search c (← trieLink z)

/-- §957. Finds places for the families below node `p` and its next siblings. -/
private partial def triePack (p : Int32) : Proc Unit := proc do
  let q ← trieL.get p
  if q > 0 && (← trieRef.get q) == 0 then
    firstFit q
    triePack q
  let next ← trieR.get p
  if next != 0 then triePack next

/-- §959. Moves node `p` and its next siblings, whose family is at `z`, and all families below them into `trie`. -/
private partial def trieFix (z p : Int32) : Proc Unit := proc do
  let q ← trieL.get p
  let c ← trieC.get p
  let below ← trieRef.get q
  setTrieLink (z + c) below
  setTrieOpChar (z + c) (← trieO.get p) c
  if q > 0 then trieFix below q
  let next ← trieR.get p
  if next != 0 then trieFix z next

/-- §958. Clears the hole at `r` and those after it. -/
private partial def clearHoles (r : Int32) : Proc Unit := proc do
  let next ← trieLink r
  setTrieLink r 0
  setTrieOpChar r 0 0
  if next <= (← trieMax.get) then clearHoles next

/-- §952, §966. Compresses the linked trie and packs it into `trie`. After that, no more patterns can be added. -/
def initTrie : Proc Unit := proc do
  if ← isXeTeX.get then maxHyphChar.incr
  sortOps
  for p in upTo 0 (← config (·.trieSize)) do trieHash.set p 0
  let codeRoot ← compressTrie (← trieR.get 0)
  trieR.set 0 codeRoot
  let root ← compressTrie (← trieL.get 0)
  trieL.set 0 root
  for p in upTo 0 (← triePtr.get) do trieRef.set p 0
  setTrieLink 0 1
  trieMax.set 0
  if root != 0 || codeRoot != 0 then ensureHoles 1
  if root != 0 then
    firstFit root
    triePack root
  if codeRoot != 0 then
    if root == 0 then trieTaken.set 1 1
    firstFit codeRoot
    triePack codeRoot
    hyphStart.set (← trieRef.get codeRoot)
  if (← trieMax.get) == 0 then
    let last ← maxHyphChar.get
    for r in upTo 0 last do
      setTrieLink r 0
      setTrieOpChar r 0 0
    trieMax.set last
  else
    if codeRoot != 0 then trieFix (← trieRef.get codeRoot) codeRoot
    if root != 0 then trieFix (← trieRef.get root) root
    clearHoles 0
  setTrieOpChar 0 0 '?'
  trieNotReady.set false

end Tex.Engine
