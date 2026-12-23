import Tex.Engine.ShipOut

/-!
# Where hyphens may go (§919–§941)

`hc[1..hn]` holds a word in lowercase. Its hyphens come from the exception dictionary, if the word is there, and
otherwise from the patterns of the current language, which `trie` stores in the packed form of §920.
-/

namespace Tex.Engine

/-- §921 -/
@[always_inline, inline] def trieLink (z : Int32) : TexM Int32 := trie.get (2 * z)
@[always_inline, inline] def setTrieLink (z v : Int32) : TexM Unit := trie.set (2 * z) v
@[always_inline, inline] def trieOp (z : Int32) : TexM Int32 := return upper (← trie.get (2 * z + 1))
@[always_inline, inline] def trieChar (z : Int32) : TexM Int32 := return lower (← trie.get (2 * z + 1))
/-- §921. Sets `trie_op(z)` and `trie_char(z)` together. -/
@[always_inline, inline] def setTrieOpChar (z op c : Int32) : TexM Unit := trie.set (2 * z + 1) (pack op c)

/-- §891. Finds the hyphenation codes of the current language, which `\savinghyphcodes` put into the trie next to its
patterns. -/
def setHyphIndex : Proc Unit := proc do
  let lang ← curLang.get
  let place := (← hyphStart.get) + lang
  hyphIndex.set (← if (← trieChar place) == lang then trieLink place else pure 0)

/-- §891. What the character `c` counts as in patterns and exceptions: its hyphenation code in the current language, or
its `\lccode` if the language has none of its own. -/
@[inline] def hyphenationCode (c : Int32) : TexM Int32 := do
  let start ← hyphIndex.get
  if start == 0 || c > 255 then lcCode c
  else if (← trieChar (start + c)) == c then trieOp (start + c)
  else return 0

/-! ## The exception dictionary (§925–§941)

The word at `hyphWord h` is a string that ends with the code of its language, and `hyphList h` lists the positions of
its hyphens. The table is searched from the hash code of a word downwards, and the words met there never increase.
-/

/-- How many letters a word can have to be hyphenated. -/
def longestWord : TexM Int32 := do
  if ← isXeTeX.get then return min (← xeTeXHyphenatableLength.get) 4095 else return 63

/-- §931. Compares the string at `u` in the pool with `hc[j..n]`. -/
private partial def compareWord (u j n : Int32) : TexM Ordering := do
  if j > n then return .eq
  let c ← poolCharacter u
  let d ← hc.get j
  if c < d then return .lt
  if c > d then return .gt
  compareWord (u + (← poolSizeOf c)) (j + 1) n

/-- §932. Sets `hyf` at the positions in the list `s`. -/
private partial def markHyphens (s : Pointer) : Proc Unit := proc do
  if s != null then
    hyf.set (← info s) 1
    markHyphens (← link s)

/-- §930. Looks for the word in the exception dictionary, and if it is there, puts its hyphens into `hyf`. -/
private partial def lookUpException : Proc Bool := proc do
  let n := (← hn.get) + 1
  hc.set n (← curLang.get)
  let size ← config (·.hyphSize)
  let mut h ← hc.get 1
  let mut stored ← poolSizeOf h
  for j in upTo 2 n do
    let c ← hc.get j
    h := (h + h + c) % size
    stored := stored + (← poolSizeOf c)
  search n stored size h
where
  /-- Goes on at `h`. The word would take `stored` bytes in the pool. -/
  search (n stored size h : Int32) : Proc Bool := proc do
    let k ← hyphWord.get h
    if k == 0 then return false
    let l ← length k
    if l < stored then return false
    let order ← if l == stored then compareWord (← strStart.get k) 1 n else pure .gt
    if order.isEq then
      markHyphens (← hyphList.get h)
      return true
    if order.isLT then return false
    search n stored size (if h > 0 then h - 1 else size)

/-- §941. Compares two strings, of which a shorter one comes first. -/
private def compareStrings (k s : StrNumber) : TexM Ordering := do
  let l ← length k
  let m ← length s
  if l != m then return compare l m
  let u ← strStart.get k
  let v ← strStart.get s
  for i in upTo 0 (l - 1) do
    let c ← poolChar (u + i)
    let d ← poolChar (v + i)
    if c != d then return compare c d
  return compare l m

/-- §940. Puts the word `s` with the hyphens in the list `p` into a table of the given size, at `h` or below. In TeX Live a word
that is there already gets new hyphens. -/
private partial def insertException (size h : Int32) (s : StrNumber) (p : Pointer) : Proc Unit := proc do
  let k ← hyphWord.get h
  if k == 0 then
    hyphWord.set h s
    hyphList.set h p
  else
    let below := if h > 0 then h - 1 else size
    let order ← compareStrings k s
    if order.isEq && (← config (·.isTexLive)) then
      hyphCount.decr
      hyphList.set h p
    else if order.isLE then
      let q ← hyphList.get h
      hyphList.set h p
      hyphWord.set h s
      insertException size below k q
    else insertException size below s p

/-- §939. Enters the exception whose `n` letters are in `hc` and whose hyphens are in the list `p`. -/
private def enterException (n : Int32) (p : Pointer) : Proc Unit := proc do
  let n := n + 1
  hc.set n (← curLang.get)
  strRoom (4 * n)
  let size ← config (·.hyphSize)
  let mut h := 0
  for j in upTo 1 n do
    let c ← hc.get j
    h := (h + h + c) % size
    appendCharacter c
  let s ← makeString
  if (← hyphCount.get) == size then overflow "exception dictionary" size
  hyphCount.incr
  insertException size h s p

/-- §934. Reads the words after `\hyphenation`, and enters them into the exception dictionary. -/
partial def newHyphExceptions : Proc Unit := proc do
  scanLeftBrace
  setCurLang
  if ← trieNotReady.get then hyphIndex.set 0 else setHyphIndex
  readWords 0 null
where
  /-- §935. Goes on after `n` letters of a word, whose hyphens so far are in the list `p`. -/
  readWords (n : Int32) (p : Pointer) : Proc Unit := proc do
    getXToken
    if (← curCmd.get) == charNumCmd then
      scanCharNum
      curChr.set (← curVal.get)
      curCmd.set charGivenCmd
    let cmd ← curCmd.get
    if cmd == letterCmd || cmd == otherCharCmd || cmd == charGivenCmd then readCharacter n p (← curChr.get)
    else if cmd == spacerCmd || cmd == rightBraceCmd then
      if n > 1 then enterException n p
      if (← curCmd.get) != rightBraceCmd then readWords 0 null
    else
      printErr "Improper "
      printEsc "hyphenation"
      print " will be flushed"
      help #["Hyphenation exceptions must contain only letters", "and hyphens. But continue; I'll forgive and forget."]
      error
      readWords n p
  /-- §937, §938. Adds a letter to the word, or a hyphen to the list. -/
  readCharacter (n : Int32) (p : Pointer) (c : Int32) : Proc Unit := proc do
    if c == '-' then
      if n < (← longestWord) then
        let q ← getAvail
        setLink q p
        setInfo q n
        readWords n q
      else readWords n p
    else
      let lowerCase ← hyphenationCode c
      if lowerCase == 0 then
        printErr "Not a letter"
        help #["Letters in \\hyphenation words must have \\lccode>0.",
          "Proceed; I'll ignore the character I just read."]
        error
        readWords n p
      else if n < (← longestWord) then
        hc.set (n + 1) lowerCase
        readWords (n + 1) p
      else readWords n p

/-! ## Patterns (§919–§924) -/

/-- §924. Raises the values in `hyf` as the pattern program `v` says, whose letters end at `hc[l]`. -/
private partial def raiseLevels (start l v : Int32) : Proc Unit := proc do
  let v := v + start
  let i := l - (← hyfDistance.get v)
  let level ← hyfNum.get v
  if level > (← hyf.get i) then hyf.set i level
  let next ← hyfNext.get v
  if next != 0 then raiseLevels start l next

/-- §923. Applies the patterns that match from some letter on; `z` is where the trie leads with `c`, which is `hc[l]`. No
letter in the patterns is above `limit`. -/
private partial def matchPatterns (start limit l z c : Int32) : Proc Unit := proc do
  if c <= limit && c == (← trieChar z) then
    let v ← trieOp z
    if v != 0 then raiseLevels start l v
    let c ← hc.get (l + 1)
    matchPatterns start limit (l + 1) ((← trieLink z) + c) c

/-- §923. Finds where the word may be hyphenated, and makes `hyf` odd there. Returns `false` if the current language
has no patterns. -/
def findHyphens : Proc Bool := proc do
  let n ← hn.get
  for j in upTo 0 n do hyf.set j 0
  if !(← lookUpException) then
    let lang ← curLang.get
    if (← trieChar (lang + 1)) != lang then return false
    let limit ← maxHyphChar.get
    hc.set 0 0
    hc.set (n + 1) 0
    hc.set (n + 2) limit
    let root ← trieLink (lang + 1)
    let start ← opStart.get lang
    for j in upTo 0 (n - (← rHyf.get) + 1) do
      let c ← hc.get j
      matchPatterns start limit j (root + c) c
  for j in upTo 0 ((← lHyf.get) - 1) do hyf.set j 0
  for j in upTo 0 ((← rHyf.get) - 1) do hyf.set (n - j) 0
  return true

end Tex.Engine
