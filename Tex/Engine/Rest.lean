import Tex.ETeX.SparseArrays
import Tex.PdfTeX.Shipping

/-!
# What is left to do when a page is done

TeX has read on when it ships a page out. What comes after the page break waits for later pages, and so do floats and long footnotes, and
some macros have only done a part of their work. If all of that is as it was in an earlier pass, and the job goes on at the same places of
its files, then later pages are as they were, too, apart from numbers.
-/

namespace Tex.Engine

/-! ## Numbers that stand for many values -/

/-- Takes one more value into a number that stands for several. -/
@[inline] def mixBits (look value : UInt64) : UInt64 :=
  let product := (look ^^^ value) * 0x9E3779B97F4A7C15
  product ^^^ (product >>> 32)

@[inline] def mix {α : Type} [Hashable α] (look : UInt64) (value : α) : UInt64 := mixBits look (Hashable.hash value)

@[inline] private def mixCell (look : UInt64) (cell : Int32) : UInt64 := mixBits look cell.toUInt32.toUInt64

/-- A number for a font, whatever number TeX has for it. -/
def lookOfFont (f : Int32) : TexM UInt64 := do
  return mix (mix (mix 1 (← stringBytes (← fontName.get f))) (← fontSize.get f)) (← expansion.get f)

/-! ## The way through everything -/

/-- What the way through all that is left needs to know, and what it finds. -/
private structure Walk where
  /-- Numbers for the fonts that have come up, or else 0. -/
  fonts : IO.Ref (Array UInt64)
  sources : Array SourceFile
  /-- What the last page shows. -/
  shown : Array Mark
  /-- What it looks for: places from the first one up to the second. -/
  wanted : Array (SourcePlace × SourcePlace)
  isFound : IO.Ref Bool
  /-- Whether the last page shows everything that can be seen in the present box, in the same order. Nobody knows that before the first such
  thing has come. -/
  isShown? : IO.Ref (Option Bool)
  /-- How many of the marks come before the next such thing, and its place unless one of the others says so. -/
  passed : IO.Ref Nat
  place : IO.Ref SourcePlace

namespace Walk

private def new (wanted : Array (SourcePlace × SourcePlace)) : TexM Walk := do
  let { sources, pages, .. } ← env
  return {
    fonts := ← IO.mkRef (.replicate ((← fontPtr.get).toNatClampNeg + 1) 0), sources := ← sources.get
    shown := (← pages.get).back?.elim #[] (·.marks), wanted
    isFound := ← IO.mkRef false, isShown? := ← IO.mkRef (some false), passed := ← IO.mkRef 0, place := ← IO.mkRef 0 }

variable (walk : Walk)

private def pass (place : SourcePlace) : BaseIO Unit := do
  if walk.wanted.any fun (first, stop) => first ≤ place && place < stop then walk.isFound.set true

/-- Notes where what word `p` has was read. -/
@[inline] private def visit (p : Pointer) : TexM Unit := do walk.pass (← places.get p)

/-- Whether a mark can show what somebody sees of a node, given its character, its first glyph, its width or its object. -/
private def shows (mark : Mark) (sight : Int32) : Bool := match mark with
  | .glyph _ code .. => code.toUInt32.toInt32 == sight
  | .word _ _ _ { glyphs, .. } => glyphs[0]?.any (·.id.toInt32 == sight)
  | .rule _ _ width _ => Int32.ofInt width == sight
  | .image object .. | .form object .. => Int32.ofNat object == sight
  | _ => false

/-- Goes on to the next mark that shows something from a place. Returns whether there is one. -/
private partial def reach (place : SourcePlace) (sight : Int32) : BaseIO Bool := do go (← walk.passed.get) (← walk.place.get)
where
  go (k : Nat) (next : SourcePlace) : BaseIO Bool := do
    let some mark := walk.shown[k]? | return false
    if let .source file line column := mark then
      return ← go (k + 1) (if line == 0 then 0 else walk.sources[file]!.placeOf line column)
    let after := if next == 0 then 0 else next + Int32.ofNat mark.sourceSize
    if next != place || !shows mark sight then return ← go (k + 1) after
    walk.passed.set (k + 1)
    walk.place.set after
    return true

/-- Does the same as `visit` for something that can be seen on a page. -/
private def see (p : Pointer) (sight : Int32) : TexM Unit := do
  let place ← places.get p
  walk.pass place
  if (← walk.isShown?.get) != some false then walk.isShown?.set (some (← walk.reach place sight))

/-- Takes something in that a page does not show, or not always. -/
private def takeHidden (look : UInt64) (take : UInt64 → TexM UInt64) : TexM UInt64 := do
  let isShown? ← walk.isShown?.get
  walk.isShown?.set (some false)
  let look ← take look
  walk.isShown?.set isShown?
  return look

/-- Takes a box into the number unless it is a copy of what the last page shows. LaTeX keeps one of each page. That does not count, because nobody
may use it again. -/
private def takeUnlessShown (look : UInt64) (take : UInt64 → TexM UInt64) : TexM UInt64 := do
  let isFound ← walk.isFound.get
  walk.isShown?.set none
  walk.passed.set 0
  walk.place.set 0
  let new ← take look
  let isShown? ← walk.isShown?.get
  walk.isShown?.set (some false)
  if isShown? != some true then return new
  walk.isFound.set isFound
  return look

private def font (look : UInt64) (f : Int32) : TexM UInt64 := do
  let number := f.toNatClampNeg
  let known := (← walk.fonts.get).getD number 0
  if known != 0 then return mixBits look known
  let new ← lookOfFont f
  walk.fonts.modify (·.setIfInBounds number new)
  return mixBits look new

private partial def tokens (look : UInt64) (p : Pointer) : TexM UInt64 := do
  if p == null then return mixCell look (-1)
  walk.visit p
  tokens (mixCell look (← info p)) (← link p)

/-- Does the same with the rest of a macro. Its arguments count where that uses them, and the first one is at `base` in `paramStack`. -/
private partial def body (look : UInt64) (p : Pointer) (base : Int32) : TexM UInt64 := do
  if p == null then return mixCell look (-1)
  walk.visit p
  let t ← info p
  let mut look := mixCell look t
  if outParamToken ≤ t && t < macParamToken then look ← walk.tokens look (← paramStack.get (base + tokenChr t - 1))
  body look (← link p) base

/-- Does the same with a token list that has a reference count, or that is null. -/
private def countedTokens (look : UInt64) (p : Pointer) : TexM UInt64 := do walk.tokens look (← if p == null then pure p else link p)

private def character (look : UInt64) (p : Pointer) : TexM UInt64 := do
  let c ← Engine.character p
  walk.see p c
  return mixCell (← walk.font look (← Engine.font p)) c

/-- The dimensions that are in the first words of many kinds of nodes. -/
private def dimensions (look : UInt64) (p : Pointer) : TexM UInt64 := do
  return mixCell (mixCell (mixCell look (← width p)) (← depth p)) (← height p)

private def whatsit (look : UInt64) (p : Pointer) (kind : Int32) : TexM UInt64 := do
  -- The others have no place. Their word can still have that of what was there before.
  if kind == writeNode then walk.visit (p + 1)
  if kind == wordNode then walk.see (p + 1) ((← wordAt p).glyphs[0]?.elim 0 (·.id.toInt32))
  if kind == glyphNode then walk.see (p + 1) (← glyphNumber p)
  if kind == pdfRefXformNode || kind == pdfRefXimageNode then walk.see (p + 1) (← pdfObject p)
  if kind == writeNode || kind == specialNode then return ← walk.countedTokens (mixCell look (← writeStream p)) (← writeTokens p)
  if kind == pdfSetmatrixNode then return ← walk.countedTokens look (← pdfText p)
  if kind == pdfLiteralNode || kind == pdfColorstackNode then return ← walk.countedTokens (mixCell look (← left (p + 1))) (← pdfText p)
  if !hasSize kind then return look
  let look ← dimensions look p
  if kind == wordNode then
    return (← wordAt p).glyphs.foldl (init := ← walk.font look (← wordFont p)) fun look { id, x, y, .. } => mix (mix (mix look id) x) y
  if kind == glyphNode then return mixCell (← walk.font look (← wordFont p)) (← glyphNumber p)
  return look

mutual

private partial def nodes (look : UInt64) (p : Pointer) : TexM UInt64 := do
  if p == null then return mixCell look (-1)
  let look ← node look p
  nodes look (← link p)

/-- Formulas that are not complete are nowhere when a page is done, so those are left out. -/
private partial def node (look : UInt64) (p : Pointer) : TexM UInt64 := do
  if ← isCharNode p then return ← walk.character look p
  let t ← type p
  let look := mixCell look (← left p)
  if t == unsetNode then return ← nodes (← dimensions look p) (← listPtr p)
  if t == hlistNode || t == vlistNode then
    let look := mixCell (mixCell (← dimensions look p) (← shiftAmount p)) (← left (p + 5))
    return ← nodes (mix look (← glueSet p).toBits) (← listPtr p)
  if t == glueNode then
    let spec ← gluePtr p
    let look := mixCell (mixCell (mixCell (mixCell look (← left spec)) (← width spec)) (← stretch spec)) (← shrink spec)
    let leader ← leaderPtr p
    return ← if leader == null then pure look else walk.takeHidden look fun look => nodes look leader
  if t == kernNode || t == mathNode || t == penaltyNode || t == marginKernNode then return mixCell look (← width p)
  if t == ligatureNode then return ← walk.character look (ligChar p)
  if t == discNode then return ← walk.takeHidden look fun look => do nodes (← nodes look (← preBreak p)) (← postBreak p)
  if t == ruleNode then
    let width ← width p
    if 0 < width && 0 < (← height p) + (← depth p) then walk.see (p + 2) width else walk.visit (p + 2)
    return ← dimensions look p
  if t == insNode then return ← walk.takeHidden (← dimensions look p) fun look => do nodes look (← insPtr p)
  if t == markNode then return ← walk.countedTokens (mixCell look (← markClass p)) (← markPtr p)
  if t == adjustNode then return ← walk.takeHidden look fun look => do nodes look (← adjustPtr p)
  if t == whatsitNode then return ← walk.whatsit look p (← subtype p)
  return look

end

/-- Goes through the elements of a sparse array, whose nodes are `level` levels below `q`. -/
private partial def elements (visit : UInt64 → Pointer → TexM UInt64) (level : Nat) (look : UInt64) (q : Pointer) : TexM UInt64 := do
  if q == null then return look
  let level + 1 := level | return ← visit look q
  let mut look := look
  for i in upTo 0 15 do
    let p ← saEntry q i
    if p != null then look ← elements visit level (mixCell look i) p
  return look

/-- The boxes that registers get back when groups end. The rows of a long table wait in box 0, for instance, and the output routine can need that
register, too. -/
private def savedBoxes (look : UInt64) : TexM UInt64 := do
  let mut look := look
  let mut k := (← savePtr.get) - 1
  while 0 < k do
    if (← saveType k) == restoreOldValue then
      let n := (← saveIndex k) - boxBase
      k := k - 1
      let p ← saveIndex k
      if 0 ≤ n && n < 256 && p != null then look ← walk.takeUnlessShown look fun look => do walk.node (mixCell look n) p
    k := k - 1
  return look

/-- The boxes in all registers. Floats wait in some of them. -/
private def boxes (look : UInt64) : TexM UInt64 := do
  let mut look ← walk.savedBoxes look
  for n in upTo 0 255 do
    let p ← box n
    if p != null then look ← walk.takeUnlessShown look fun look => do walk.node (mixCell look n) p
  elements (fun look q => do walk.takeUnlessShown look fun look => do walk.node look (← saPtr q)) 4 look (← saRoot.get boxVal)

/-- The last marks, which the head of the next page can show. -/
private def marks (look : UInt64) : TexM UInt64 := do
  let look ← walk.countedTokens look (← curMark.get botMarkCode)
  elements (fun look q => do walk.countedTokens look (← saEntry q botMarkCode)) 4 look (← saRoot.get markVal)

/-- The lists that TeX is putting together, from the outermost one on, which is what the page builder has not taken yet. -/
private def lists (look : UInt64) : TexM UInt64 := do
  let mut look ← walk.nodes look (← link (← pageHead))
  let last ← nestPtr.get
  for level in upTo 0 last do look ← walk.nodes look (← link (← if level == last then head.get else nest.get (8 * level + 1)))
  return look

/-- What macros and the present lines still have. -/
private def input (look : UInt64) : TexM UInt64 := do
  let last ← inputPtr.get
  let mut look := look
  let mut isInLine := false
  for level in upTo 0 last do
    let isLast := level == last
    let next ← if isLast then loc.get else inputStack.get (8 * level + 3)
    let stop ← if isLast then limit.get else inputStack.get (8 * level + 4)
    if (← if isLast then state.get else inputStack.get (8 * level)) == tokenList then look ← walk.body look next stop
    else
      isInLine := next < stop
      for k in upTo next stop do look := mixCell look (← buffer.get k)
  if isInLine then walk.pass (← curSource.get)
  return look

/-- Goes to everything that later pages have once. -/
private def text : TexM UInt64 := do walk.input (← walk.boxes (← walk.lists 0))

end Walk

/-- A number for all that is left. It does not say where that was read. -/
def lookOfRest : TexM UInt64 := do
  let walk ← Walk.new #[]
  walk.marks (← walk.text)

/-- Whether something of what is left was read at some places, which go from the first one up to the second: in text that is still to come, and
in what the heads of pages can show again and again. -/
def isLeft (wanted : Array (SourcePlace × SourcePlace)) : TexM (Bool × Bool) := do
  let walk ← Walk.new wanted
  discard walk.text
  let isInText ← walk.isFound.get
  walk.isFound.set false
  discard <| walk.marks 0
  return (isInText, ← walk.isFound.get)

end Tex.Engine

