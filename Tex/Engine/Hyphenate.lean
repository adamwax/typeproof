import Tex.Engine.BreakNodes
import Tex.Engine.Characters
import Tex.Engine.HyphenPositions
import Tex.Engine.Patterns
import Tex.Engine.Reconstitute

/-!
# Hyphenating a word of a paragraph (§891–§904, §912–§918)

On its second pass, the line breaker stops at each glue node outside formulas and tries to hyphenate the word after it.
The letters of the word go into `hu`, and in lowercase into `hc`. Its nodes, from the one after `ha` to `hb`, are then
made anew with discretionary hyphens in between.
-/

namespace Tex.Engine

/-- §1341. Fields of a node that changes the language: its number, and the smallest fragments of its words. -/
field whatLang := right 1
field whatLhm := b0 1
field whatRhm := b1 1

/-- §1362. Notes what a whatsit node says about hyphenation. -/
def advPast (p : Pointer) : Proc Unit := proc do
  if (← subtype p) == languageNode then
    curLang.set (← whatLang p)
    lHyf.set (← whatLhm p)
    rHyf.set (← whatRhm p)
    setHyphIndex

/-- §891. Gets ready to hyphenate the words of a paragraph. -/
def initializeHyphenation : Proc Unit := proc do
  if ← trieNotReady.get then initTrie
  curLang.set (← initCurLang.get)
  lHyf.set (← initLHyf.get)
  rHyf.set (← initRHyf.get)
  setHyphIndex

/-! ## Discretionary hyphens (§912–§918) -/

/-- §915. Returns the translation of `hu[l..i]`, which is to come before a hyphen and a break. It is appended to the
list from `first` to `last`. -/
private partial def translateBeforeBreak (l i : Int32) (first last : Pointer) : Proc Pointer := proc do
  if l > i then return first
  let m ← reconstitute l i (← fontBchar.get (← hf.get)) nonChar
  let text ← link (← holdHead)
  if text == null then translateBeforeBreak (m + 1) i first last
  else if first == null then translateBeforeBreak (m + 1) i text (← lastNode text)
  else
    setLink last text
    translateBeforeBreak (m + 1) i first (← lastNode text)

/-- §915. Returns the translation of `hu[l..i]` followed by the font's hyphen, if it has one. -/
private def translateWithHyphen (l i : Int32) : Proc Pointer := proc do
  let hyphen ← hyfChar.get
  let node ← newCharacter (← hf.get) hyphen (isWritten := false)
  if node == null then return ← translateBeforeBreak l i null null
  let c ← hu.get (i + 1)
  hu.set (i + 1) hyphen
  freeAvail node
  let text ← translateBeforeBreak l (i + 1) null null
  hu.set (i + 1) c
  return text

/-- §916. Appends the translation at `holdHead` to the text of `r` for after the break, whose last node is `last`, and
returns the new last node. -/
private def appendAfterBreak (r last : Pointer) : Proc Pointer := proc do
  let text ← link (← holdHead)
  if text == null then return last
  if last == null then setPostBreak r text else setLink last text
  lastNode text

/-- §916, §917. Translates the characters from `l` on for after the break at `r`, and those from `j` on for the
unbroken word, until both end at the same place. The lists so far end at `minorTail` and `majorTail`. Returns that
place and the last node of the unbroken word. -/
private partial def synchronize (bchar : Int32) (r minorTail majorTail : Pointer) (l j : Int32) :
    TexM (Int32 × Pointer) := do
  if l < j then
    let m ← reconstitute l (← hn.get) bchar nonChar
    synchronize bchar r (← appendAfterBreak r minorTail) majorTail (m + 1) j
  else if l > j then
    let m ← reconstitute j (← hn.get) bchar nonChar
    setLink majorTail (← link (← holdHead))
    synchronize bchar r minorTail (← lastNode majorTail) l (m + 1)
  else return (j, majorTail)

/-- §916. Starts the text for after the break at `r` with the characters from `l` on, and a left boundary before them
if the font has a program for that. Returns what `synchronize` does. -/
private def translateAfterBreak (bchar : Int32) (r majorTail : Pointer) (l j : Int32) : TexM (Int32 × Pointer) := do
  setPostBreak r null
  if (← bcharLabel.get (← hf.get)) == nonAddress then synchronize bchar r null majorTail l j
  else
    let c ← hu.get (l - 1)
    hu.set (l - 1) nonChar
    let m ← reconstitute (l - 1) (← hn.get) bchar nonChar
    hu.set (l - 1) c
    synchronize bchar r (← appendAfterBreak r null) majorTail (m + 1) j

/-- The number of nodes in a list. -/
private partial def listLength (p : Pointer) (n : Int32 := 0) : Proc Int32 := proc do
  if p == null then return n
  listLength (← link p) (n + 1)

/-- §914. Appends discretionary nodes after node `s` for the hyphen at `hyphenPassed` and those that follow at once,
and the translation of the unbroken word after each. The word is in hand from `hu[l]` on, and its translation at
`holdHead` goes up to `hu[j-1]`. Returns the position after the translation, and its last node. -/
private partial def appendDiscretionaries (bchar : Int32) (s : Pointer) (l j : Int32) : TexM (Int32 × Pointer) := do
  let r ← getNode smallNodeSize
  setLink r (← link (← holdHead))
  setType r discNode
  let majorTail ← lastNode r
  let i ← hyphenPassed.get
  hyf.set i 0
  setPreBreak r (← translateWithHyphen l i)
  let (j, majorTail) ← translateAfterBreak bchar r majorTail (i + 1) j
  let replaced ← listLength (← link r)
  if replaced > 127 then
    setLink s (← link r)
    setLink r null
    flushNodeList r
  else
    setLink s r
    setReplaceCount r replaced
  hyphenPassed.set (j - 1)
  setLink (← holdHead) null
  if odd (← hyf.get (j - 1)) then appendDiscretionaries bchar majorTail j j
  else return (j, majorTail)

/-- §913. Appends the translation of the word from `hu[j]` on after node `s`, and returns its last node. -/
private partial def appendWord (bchar : Int32) (s : Pointer) (j : Int32) : Proc Pointer := proc do
  let n ← hn.get
  if j > n then return s
  let next := (← reconstitute j n bchar (← hyfChar.get)) + 1
  if (← hyphenPassed.get) != 0 then
    let (next, last) ← appendDiscretionaries bchar s j next
    appendWord bchar last next
  else
    setLink s (← link (← holdHead))
    let last ← lastNode s
    if odd (← hyf.get (next - 1)) then
      hyphenPassed.set (next - 1)
      setLink (← holdHead) null
      let (next, last) ← appendDiscretionaries bchar last next next
      appendWord bchar last next
    else appendWord bchar last next

/-! ## Replacing the word (§895, §902, §903) -/

/-- §903. The node that links to `target` in the list from `s` on. -/
private partial def nodeBefore (s target : Pointer) : Proc Pointer := proc do
  let next ← link s
  if next == target then return s
  nodeBefore next target

/-- §903. Whether node `r` is a ligature that involves the left boundary of its word. -/
private def startsAtBoundary (r : Pointer) : Proc Bool := proc do
  if ← isCharNode r then return false
  return (← type r) == ligatureNode && (← subtype r) > 1

/-- §903. Prepares `hu[0]`, `initList`, `initLig` and `initLft` for what comes before the word, whose old nodes start
at `r`. Returns the node after which the new ones go, and the position in `hu` they start with. -/
private def prepareLeftContext (r : Pointer) : TexM (Pointer × Int32) := do
  let a ← ha.get
  let f ← hf.get
  if ← isCharNode a then
    if (← font a) == f then
      initList.set a
      initLig.set false
      hu.set 0 (← character a)
      return (← nodeBefore (← curP.get) a, 0)
  else if (← type a) == ligatureNode then
    if (← font (ligChar a)) == f then
      let characters ← ligPtr a
      let isLeftHit := (← subtype a) > 1
      initList.set characters
      initLig.set true
      initLft.set isLeftHit
      hu.set 0 (← character (ligChar a))
      if characters == null && isLeftHit then
        hu.set 0 nonChar
        initLig.set false
      freeNode a smallNodeSize
      return (← nodeBefore (← curP.get) a, 0)
  else if !(← startsAtBoundary r) then
    initList.set null
    return (a, 1)
  hu.set 0 nonChar
  initLig.set false
  initList.set null
  return (a, 0)

/-- §895. Hyphenates the word `hc[1..hn]`, whose nodes follow `ha` and end with `hb`. -/
private def hyphenate : Proc Unit := proc do
  if ← findHyphens then
    if ← hasHyphen (← lHyf.get) ((← hn.get) - (← rHyf.get)) then
      let b ← hb.get
      let rest ← link b
      setLink b null
      let a ← ha.get
      let r ← link a
      setLink a null
      let (s, j) ← prepareLeftContext r
      flushNodeList r
      setLink (← appendWord (← hyfBchar.get) s j) rest
      flushList (← initList.get)
where
  /-- §902 -/
  hasHyphen (first last : Int32) : Proc Bool := proc do
    for j in upTo first last do
      if odd (← hyf.get j) then return true
    return false

/-! ## Finding the word (§894–§899) -/

/-- The first letter in the word at `s`, or 0 if it has none. -/
private def firstLetter (s : Pointer) : Proc Int32 := proc do
  for char in (← wordAt s).text do
    if (← lcCode ⟨char⟩) != 0 then return ⟨char⟩
  return 0

/-- §896. The node before the first letter after node `prevS`, whose font goes into `hf`, or null if there is no word
to hyphenate. In an OpenType font, it is the word that the letter is in. -/
private partial def nodeBeforeWord (prevS : Pointer) : Proc Pointer := proc do
  let s ← link prevS
  let q ← if ← isCharNode s then pure s
    else do
      let t ← type s
      if t == ligatureNode then ligPtr s
      else if t == kernNode && (← subtype s) == normal then pure null
      else if t == mathNode && (← subtype s) >= lCode then pure null
      else if ← isWord s then do
        let c ← firstLetter s
        if c != 0 then
          hf.set (← wordFont s)
          return if (← lcCode c) == c || (← ucHyph.get) > 0 then s else null
        pure null
      else if t == whatsitNode then do
        advPast s
        pure null
      else return null
  if q != null then
    let c ← character q
    hf.set (← font q)
    let letter ← hyphenationCode c
    if letter != 0 then return if letter == c || (← ucHyph.get) > 0 then prevS else null
  nodeBeforeWord s

/-- Keeps where `hu[k]` was read, which is the character in word `q`. -/
private def keepPlace (k : Int32) (q : Pointer) : TexM Unit := do
  if ← marksSources.get then huPlaces.set k (← places.get q)

/-- §898. Adds the characters that the ligature node `s` was made from to the word. Returns `false` if they are not all
letters of its font, or are too many. -/
private partial def addLigature (s : Pointer) : Proc Bool := proc do
  let f ← hf.get
  if (← font (ligChar s)) != f then return false
  let characters ← ligPtr s
  if characters != null then hyfBchar.set (← character characters)
  let some n ← addCharacters characters (← hn.get) | return false
  hb.set s
  hn.set n
  hyfBchar.set (← if odd (← subtype s) then fontBchar.get f else pure nonChar)
  return true
where
  addCharacters (q : Pointer) (j : Int32) : TexM (Option Int32) := do
    if q == null then return some j
    let c ← character q
    let letter ← hyphenationCode c
    if letter == 0 || letter > (← maxHyphChar.get) || j == (← longestWord) then return none
    hu.set (j + 1) c
    hc.set (j + 1) letter
    keepPlace (j + 1) q
    addCharacters (← link q) (j + 1)

/-- §897. Adds the letters from node `s` on to the word, and returns the node after its last. -/
private partial def addLetters (s : Pointer) : Proc Pointer := proc do
  let f ← hf.get
  if ← isCharNode s then
    if (← font s) != f then return s
    let c ← character s
    hyfBchar.set c
    let letter ← hyphenationCode c
    let n ← hn.get
    if letter == 0 || letter > (← maxHyphChar.get) || n == (← longestWord) then return s
    hb.set s
    hn.set (n + 1)
    hu.set (n + 1) c
    hc.set (n + 1) letter
    keepPlace (n + 1) s
    hyfBchar.set nonChar
  else
    let t ← type s
    if t == ligatureNode then
      if !(← addLigature s) then return s
    else if t == kernNode && (← subtype s) == normal then
      hb.set s
      hyfBchar.set (← fontBchar.get f)
    else return s
  addLetters (← link s)

/-- §899. Whether the nodes from `s` on, which follow a word, permit its hyphenation. For a word in an OpenType font, XeTeX does
not permit it before a change of the text's direction. -/
private partial def permitsHyphenation (s : Pointer) (isOpenType : Bool := false) : Proc Bool := proc do
  if !(← isCharNode s) then
    let t ← type s
    if t == kernNode then
      if (← subtype s) != normal then return true
    else if t != ligatureNode then
      return t == whatsitNode || t == glueNode || t == penaltyNode || t == insNode || t == adjustNode || t == markNode
        || t == mathNode && !isOpenType && (← subtype s) >= lCode
  permitsHyphenation (← link s) isOpenType

/-! ## Words in OpenType fonts -/

/-- Makes the letters in the word at `p` a word of their own, so that nothing else is in the way of the patterns, and puts them
into `hu` and `hc`. Returns that word. -/
private def isolateLetters (p : Pointer) : Proc Pointer := proc do
  let { text, .. } ← wordAt p
  let limit ← longestWord
  let mut start := 0
  let mut stop := 0
  let mut isSplit := false
  hn.set 0
  for char in text do
    let letter ← hyphenationCode ⟨char⟩
    let n ← hn.get
    if letter != 0 then
      if n == limit then break
      hn.set (n + 1)
      hu.set (n + 1) ⟨char⟩
      hc.set (n + 1) letter
    else if n > 0 then
      isSplit := true
      break
    else start := start + 1
    stop := stop + 1
  if start == text.size then return p
  let word ← if start > 0 then splitWord p start else pure p
  if isSplit then discard (splitWord word (stop - start))
  return word

/-- Puts hyphens into the word at `p`, where `findHyphens` has found them. -/
private def hyphenatePieces (p : Pointer) : Proc Unit := proc do
  let f ← hf.get
  let mut last ← nodeBefore (← curP.get) p
  let mut start := 0
  for j in upTo (← lHyf.get) ((← hn.get) - (← rHyf.get)) do
    if odd (← hyf.get j) then
      let piece ← partOfWord p start j.toNatClampNeg
      let disc ← newDisc
      setPreBreak disc (← newCharacter f (← hyfChar.get))
      setLink last piece
      setLink piece disc
      last := disc
      start := j.toNatClampNeg
  if start == 0 then return
  let piece ← partOfWord p start (← wordAt p).text.size
  setLink last piece
  setLink piece (← link p)
  setLink p null
  flushNodeList p

/-- Hyphenates the word at `p` if it has at least so many letters. -/
private def hyphenateWord (p : Pointer) (shortest : Int32) : Proc Unit := proc do
  if !(← permitsHyphenation (← link p) (isOpenType := true)) then return
  let word ← isolateLetters p
  if (← hn.get) < shortest then return
  if ← findHyphens then hyphenatePieces word

/-- §894. Tries to hyphenate the word that follows the glue node `curP`. If a word in an OpenType font has no letters, XeTeX does
not hyphenate letters of TeX's own fonts right after it. -/
def hyphenateNextWord : Proc Unit := proc do
  let glue ← curP.get
  if (← link glue) == null then return
  let start ← nodeBeforeWord glue
  if start == null then return
  let hyphen ← hyphenChar.get (← hf.get)
  hyfChar.set hyphen
  if hyphen < 0 || hyphen > (← maxShortChar) then return
  ha.set start
  let shortest := (← lHyf.get) + (← rHyf.get)
  if shortest > (← longestWord) then return
  if !(← isCharNode start) then if ← isWord start then return ← hyphenateWord start shortest
  hn.set 0
  let rest ← addLetters (← link start)
  if (← hn.get) < shortest then return
  if ← permitsHyphenation rest then hyphenate

end Tex.Engine
