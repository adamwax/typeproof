import Tex.Engine.Layout

/-!
# Words of memory (§110–§159)

A `memory_word` takes two cells. The right one holds `rh`, or the whole word when it is an `int`, an `sc` or a
`qqqq`; the left one holds `lh`, or `b0` and `b1` packed into its upper and lower 16 bits. A glue ratio is a
64-bit float spread over both.

The fields below read and write the word some distance from the start of a node, so `width p` is `width(p)` in
`tex.web` and `setWidth p w` is `width(p):=w`.
-/

namespace Tex.Engine

/-- §113. The `rh`, `int`, `sc` or `qqqq` of a word. -/
@[always_inline, inline] def right (p : Pointer) : TexM Int32 := readCell (memAt + 2 * p.toUInt32)
@[always_inline, inline] def setRight (p : Pointer) (v : Int32) : TexM Unit := writeCell (memAt + 2 * p.toUInt32) v
/-- §113. The `lh` of a word. -/
@[always_inline, inline] def left (p : Pointer) : TexM Int32 := readCell (memAt + 2 * p.toUInt32 + 1)
@[always_inline, inline] def setLeft (p : Pointer) (v : Int32) : TexM Unit :=
  writeCell (memAt + 2 * p.toUInt32 + 1) v
/-- §113. The `b0` of a word. -/
@[always_inline, inline] def b0 (p : Pointer) : TexM Int32 := return upper (← left p)
@[always_inline, inline] def setB0 (p : Pointer) (v : Int32) : TexM Unit := do setLeft p (pack v (lower (← left p)))
/-- §113. The `b1` of a word. -/
@[always_inline, inline] def b1 (p : Pointer) : TexM Int32 := return lower (← left p)
@[always_inline, inline] def setB1 (p : Pointer) (v : Int32) : TexM Unit := do setLeft p (pack (upper (← left p)) v)

/-- `mem[p]:=mem[q]` -/
@[always_inline, inline] def copyWord (p q : Pointer) : TexM Unit := do
  setRight p (← right q)
  setLeft p (← left q)

/-- §109. The glue ratio in a word. -/
def ratio (p : Pointer) : TexM Float := do
  return Float.ofBits ((← left p).toUInt32.toUInt64 <<< 32 ||| (← right p).toUInt32.toUInt64)
def setRatio (p : Pointer) (r : Float) : Proc Unit := proc do
  setRight p ⟨r.toBits.toUInt32⟩
  setLeft p ⟨(r.toBits >>> 32).toUInt32⟩

/-- §118 -/
field link := right 0
field info := left 0
/-- §133 -/
field type := b0 0
field subtype := b1 0
/-- Sets `type(p)` and `subtype(p)` together. -/
@[always_inline, inline] def setKind (p : Pointer) (type subtype : Int32) : TexM Unit := setLeft p (pack type subtype)

/-- §124. Neighbours in the ring of free nodes. -/
field llink := left 1
field rlink := right 1
/-- §124. The size of a free node, and the mark that it is free. -/
field nodeSize := left 0
abbrev emptyFlag : Pointer := maxHalfword
@[always_inline, inline] def isEmpty (p : Pointer) : TexM Bool := return (← link p) == emptyFlag

/-- §134 -/
@[always_inline, inline] def isCharNode (p : Pointer) : TexM Bool := return p >= (← hiMemMin.get)
field font := b0 0
field character := b1 0

/-- §135 -/
field width := right 1
field depth := right 2
field height := right 3
field shiftAmount := right 4
field listPtr := right 5
field glueSign := b0 5
field glueOrder := b1 5
field glueSet := ratio 6

/-- §138 -/
@[always_inline, inline] def isRunning (dimension : Scaled) : Bool := dimension == nullFlag

/-- §140 -/
field floatCost := right 1
field insPtr := left 4
field splitTopPtr := right 4

/-- §141, §142 -/
field markPtr := right 1
field markClass := left 1
field adjustPtr := right 1

/-- §143. The word of a ligature node that looks like a character node. -/
@[always_inline, inline] def ligChar (p : Pointer) : Pointer := p + 1
field ligPtr := right 1

/-- §145 -/
field replaceCount := b1 0
field preBreak := left 1
field postBreak := right 1

/-- §149 -/
field gluePtr := left 1
field leaderPtr := right 1

/-- §150. Fields of a glue specification; its `width` is as for a box. -/
field glueRefCount := right 0
field stretch := right 2
field shrink := right 3
field stretchOrder := b0 0
field shrinkOrder := b1 0

/-- §157 -/
field penalty := right 1

/-- §159 -/
field glueStretch := right 6
field glueShrink := right 4
field spanCount := b1 0

/-- §769. The templates of an alignment entry, before and after the `#`, and the token that ended the entry. -/
field uPart := right 3
field vPart := right 2
field extraInfo := left 5

/-- §489 -/
field ifLineField := right 1

/-- §200. The number of references to a token list beyond the first. -/
field tokenRefCount := left 0

/-! ## Places in the source

A job can keep where the things in `mem` come from. That is in `places`, and not in the nodes as in TeX Live, so that nodes are
no larger than in `tex.web` and the transcript has the same numbers about memory.

For SyncTeX, `places` has the file and the line that TeX was reading when it made a node, for the first and the second word
of the node.

For `Mark.source`, it has the `SourcePlace` of each token and each character. That of an image, a form or a `\write` is for the
second word of its node, and that of a rule for the third. A token takes its place along from list to list, so a footnote or
a title leads to its own letters. Tokens from outside of the project have no place, and neither have those in the definition
of a macro that the author named. What comes from them counts as read where the macro was called: `\R` leads to where it is
used, and not to its definition. So does what comes from a class or a package of the project, but its tokens keep the negative
places that they have.

Some packages write a part of the document to a file and read it from there, as beamer does with a frame that is `fragile`.
So a file that the job writes keeps the places of the tokens in it, and gives them back to what is read from the file. A
token that has none gets that of the `\write`. -/

/-- The number of the file that the node `p` comes from, or 0 if it comes from none. -/
@[always_inline, inline] def nodeFile (p : Pointer) : TexM Int32 := places.get p
/-- The line that the node `p` comes from. -/
@[always_inline, inline] def nodeLine (p : Pointer) : TexM Int32 := places.get (p + 1)
@[always_inline, inline] def setNodeSource (p : Pointer) (file line : Int32) : TexM Unit := do
  places.set p file
  places.set (p + 1) line

/-- What `curSource` is for a file that the job has written. -/
abbrev ownSource : SourcePlace := -1

/-- Where what comes from the last token counts as read: at its place or, if the author has not written it, at that of its input level. -/
@[inline] def currentPlace : TexM SourcePlace := do
  let own ← places.get (← lastToken.get)
  if own > 0 then return own else levelPlaces.get (← inputPtr.get)

/-- Notes that something that counts as read at a place was read in a package. -/
def notePackagePlace (place own : SourcePlace) : Proc Unit := proc do
  (← env).packagePlaces.modify (·.alter place fun known? => some ((known?.getD {}).insert own))

/-- The place of something for the page that comes from the last token. -/
@[inline] def placeOnPage : TexM SourcePlace := do
  let place ← currentPlace
  let own ← places.get (← lastToken.get)
  if own < 0 then notePackagePlace place own
  return place

/-- Gives word `p` the place that `placeOnPage` has. Every call of a macro comes by here, and that function would create an object each time. -/
private def setToCurrentPlace (p : Pointer) : Proc Unit := proc do
  let own ← places.get (← lastToken.get)
  if own > 0 then places.set p own
  else
    let place ← levelPlaces.get (← inputPtr.get)
    places.set p place
    if own < 0 then notePackagePlace place own

/-- Notes that word `p` has something for the page that comes from the last token. -/
@[inline] def notePlace (p : Pointer) : TexM Unit := do if ← marksSources.get then setToCurrentPlace p

/-- Notes that word `p` has something that ends where the last token from a file was read, or counts as read where the last
token does if that file is not in the project. -/
@[inline] def noteEnd (p : Pointer) : TexM Unit := do
  if ← marksSources.get then
    let last ← places.get null
    if last > 0 then places.set p last else setToCurrentPlace p

/-- Notes that word `p` has the last token now, or one that comes from it. -/
@[inline] def takePlace (p : Pointer) : TexM Unit := do
  if ← marksSources.get then places.set p (← places.get (← lastToken.get))

/-- Notes that what word `p` has was read where that in word `q` was. -/
@[inline] def copyPlace (p q : Pointer) : TexM Unit := do
  if ← marksSources.get then places.set p (← places.get q)

/-- Whether the author wrote the last token here. -/
@[inline] def isPlaced : TexM Bool := do
  if ← marksSources.get then return (← places.get (← lastToken.get)) > 0 else return false

/-- `mem[p]:=mem[q]` for a word with a character. -/
@[inline] def copyCharacter (p q : Pointer) : TexM Unit := do
  copyWord p q
  copyPlace p q

/-! ## Statically allocated words (§162) -/

abbrev zeroGlue : Pointer := memBot
abbrev filGlue : Pointer := zeroGlue + glueSpecSize
abbrev fillGlue : Pointer := filGlue + glueSpecSize
abbrev ssGlue : Pointer := fillGlue + glueSpecSize
abbrev filNegGlue : Pointer := ssGlue + glueSpecSize
abbrev loMemStatMax : Pointer := filNegGlue + glueSpecSize - 1

/-- §162. A word that every format keeps at a fixed distance from the top of memory. -/
@[always_inline, inline] private def fromTop (distance : Int32) : TexM Pointer := config (·.memTop - distance)

@[always_inline, inline] def pageInsHead : TexM Pointer := fromTop 0
@[always_inline, inline] def contribHead : TexM Pointer := fromTop 1
@[always_inline, inline] def pageHead : TexM Pointer := fromTop 2
@[always_inline, inline] def tempHead : TexM Pointer := fromTop 3
@[always_inline, inline] def holdHead : TexM Pointer := fromTop 4
@[always_inline, inline] def adjustHead : TexM Pointer := fromTop 5
@[always_inline, inline] def activeHead : TexM Pointer := fromTop 7
@[always_inline, inline] def alignHead : TexM Pointer := fromTop 8
@[always_inline, inline] def endSpan : TexM Pointer := fromTop 9
@[always_inline, inline] def omitTemplate : TexM Pointer := fromTop 10
@[always_inline, inline] def nullList : TexM Pointer := fromTop 11
@[always_inline, inline] def ligTrick : TexM Pointer := fromTop 12
@[always_inline, inline] def garbage : TexM Pointer := fromTop 12
@[always_inline, inline] def backupHead : TexM Pointer := fromTop 13
@[always_inline, inline] def hiMemStatMin : TexM Pointer := fromTop 13
abbrev hiMemStatUsage : Int32 := 14

/-! ## Entries of the other tables that are words -/

/-- §221. An entry's type and level, packed. -/
@[always_inline, inline] def eqKind (p : Pointer) : TexM Int32 := readCell (eqtb.base + 2 * p.toUInt32 + 1)
@[always_inline, inline] def setEqKind (p : Pointer) (type level : Int32) : TexM Unit :=
  writeCell (eqtb.base + 2 * p.toUInt32 + 1) (pack type level)
@[always_inline, inline] def eqType (p : Pointer) : TexM Int32 := return upper (← eqKind p)
@[always_inline, inline] def eqLevel (p : Pointer) : TexM Int32 := return lower (← eqKind p)

/-- §253. The level of an entry that is an integer or a dimension. -/
@[always_inline, inline] def wordLevel (p : Pointer) : TexM Int32 := return (← xeqLevel.get (p - intBase)) + levelOne
@[always_inline, inline] def setWordLevel (p : Pointer) (level : Int32) : TexM Unit :=
  xeqLevel.set (p - intBase) (level - levelOne)

/-- `eqtb[p]:=eqtb[q]` -/
@[inline] def copyEqtb (p q : Pointer) : TexM Unit := do
  setEquiv p (← equiv q)
  eqtb.set (2 * p + 1) (← eqKind q)

/-- §256 -/
@[always_inline, inline] def text (p : Pointer) : TexM StrNumber := hash.get (2 * (p - hashBase))
@[always_inline, inline] def setText (p : Pointer) (s : StrNumber) : TexM Unit := hash.set (2 * (p - hashBase)) s
@[always_inline, inline] def next (p : Pointer) : TexM Pointer := hash.get (2 * (p - hashBase) + 1)
@[always_inline, inline] def setNext (p q : Pointer) : TexM Unit := hash.set (2 * (p - hashBase) + 1) q
@[always_inline, inline] def fontIdText (f : Int32) : TexM StrNumber := text (fontIdBase + f)
@[always_inline, inline] def setFontIdText (f : Int32) (s : StrNumber) : TexM Unit := setText (fontIdBase + f) s

/-- §224, §230, §236, §247. Numbered registers and the tables of codes for characters. -/
@[always_inline, inline] def skip (n : Int32) : TexM Pointer := equiv (skipBase + n)
@[always_inline, inline] def muSkip (n : Int32) : TexM Pointer := equiv (muSkipBase + n)
@[always_inline, inline] def toks (n : Int32) : TexM Pointer := equiv (toksBase + n)
@[always_inline, inline] def box (n : Int32) : TexM Pointer := equiv (boxBase + n)
@[always_inline, inline] def setBox (n : Int32) (p : Pointer) : TexM Unit := setEquiv (boxBase + n) p
@[always_inline, inline] def famFnt (n : Int32) : TexM Int32 := equiv (mathFontBase + n)
@[always_inline, inline] def catCode (c : Int32) : TexM Int32 := equiv (catCodeBase + c)
@[always_inline, inline] def lcCode (c : Int32) : TexM Int32 := equiv (lcCodeBase + c)
@[always_inline, inline] def ucCode (c : Int32) : TexM Int32 := equiv (ucCodeBase + c)
@[always_inline, inline] def sfCode (c : Int32) : TexM Int32 := return lower (← equiv (sfCodeBase + c))
@[always_inline, inline] def charClass (c : Int32) : TexM Int32 := return upper (← equiv (sfCodeBase + c))
@[always_inline, inline] def mathCode (c : Int32) : TexM Int32 := equiv (mathCodeBase + c)
@[always_inline, inline] def delCode (c : Int32) : TexM Int32 := equiv (delCodeBase + c)
@[always_inline, inline] def count (n : Int32) : TexM Int32 := equiv (countBase + n)
@[always_inline, inline] def setCount (n v : Int32) : TexM Unit := setEquiv (countBase + n) v
@[always_inline, inline] def dimen (n : Int32) : TexM Scaled := equiv (scaledBase + n)

/-- §268 -/
@[always_inline, inline] def saveIndex (p : Int32) : TexM Int32 := saveStack.get (2 * p)
@[always_inline, inline] def saveType (p : Int32) : TexM Int32 := return upper (← saveStack.get (2 * p + 1))
@[always_inline, inline] def saveLevel (p : Int32) : TexM Int32 := return lower (← saveStack.get (2 * p + 1))
/-- Fills in all three fields of an entry of the save stack. -/
@[always_inline, inline] def setSave (p type level index : Int32) : TexM Unit := do
  saveStack.set (2 * p) index
  saveStack.set (2 * p + 1) (pack type level)
/-- §274. An integer kept near the top of the save stack. It has a type that no saved value has. -/
@[always_inline, inline] def saved (k : Int32) : TexM Int32 := do saveIndex ((← savePtr.get) + k)
@[always_inline, inline] def setSaved (k v : Int32) : TexM Unit := do setSave ((← savePtr.get) + k) insertToken 0 v

/-! ## Names for `aux` (§213) -/

/-- §213. `aux` in vertical mode, `clang` in horizontal mode and `incompleat_noad` in math mode are one cell. -/
abbrev prevDepth : Global := auxRight
abbrev clang : Global := auxRight
abbrev incompleatNoad : Global := auxRight
abbrev spaceFactor : Global := auxLeft

end Tex.Engine
