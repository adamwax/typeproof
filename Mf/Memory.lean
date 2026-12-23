import Mf.Layout

/-!
# Words of memory (§153–§175)

A `memory_word` takes two cells. The right one holds `rh`, or the whole word when it is an `int`, an `sc` or a `qqqq`; the
left one holds `lh`, or `b0` and `b1` packed into its upper and lower 16 bits.

The fields below read and write the word some distance from the start of a node, so `value p` is `value(p)` in `mf.web` and
`setValue p v` is `value(p):=v`.
-/

namespace Mf

open Tex

/-- §156. The `rh`, `int`, `sc` or `qqqq` of a word. -/
@[always_inline, inline] def right (p : Pointer) : MfM Int32 := readCell (memAt + 2 * p.toUInt32)
@[always_inline, inline] def setRight (p : Pointer) (v : Int32) : MfM Unit := writeCell (memAt + 2 * p.toUInt32) v
/-- §156. The `lh` of a word. -/
@[always_inline, inline] def left (p : Pointer) : MfM Int32 := readCell (memAt + 2 * p.toUInt32 + 1)
@[always_inline, inline] def setLeft (p : Pointer) (v : Int32) : MfM Unit := writeCell (memAt + 2 * p.toUInt32 + 1) v
/-- §156. The `b0` of a word. -/
@[always_inline, inline] def b0 (p : Pointer) : MfM Int32 := return upper (← left p)
@[always_inline, inline] def setB0 (p : Pointer) (v : Int32) : MfM Unit := do setLeft p (pack v (lower (← left p)))
/-- §156. The `b1` of a word. -/
@[always_inline, inline] def b1 (p : Pointer) : MfM Int32 := return lower (← left p)
@[always_inline, inline] def setB1 (p : Pointer) (v : Int32) : MfM Unit := do setLeft p (pack (upper (← left p)) v)

/-- `mem[p]:=mem[q]` -/
@[always_inline, inline] def copyWord (p q : Pointer) : MfM Unit := do
  setRight p (← right q)
  setLeft p (← left q)

/-- §161 -/
field link := right 0
field info := left 0

/-- §166. Neighbours in the ring of free nodes. -/
field llink := left 1
field rlink := right 1
/-- §166. The size of a free node, and the mark that it is free. -/
field nodeSize := left 0
abbrev emptyFlag : Pointer := maxHalfword
@[always_inline, inline] def isEmpty (p : Pointer) : MfM Bool := return (← link p) == emptyFlag

/-! ## Words that never move (§175) -/

/-- §175. A word that every base keeps at a fixed distance from the top of memory. -/
@[always_inline, inline] private def fromTop (distance : Int32) : MfM Pointer := config (·.memTop - distance)

@[always_inline, inline] def sentinel : MfM Pointer := fromTop 0
@[always_inline, inline] def tempHead : MfM Pointer := fromTop 1
@[always_inline, inline] def holdHead : MfM Pointer := fromTop 2
@[always_inline, inline] def hiMemStatMin : MfM Pointer := fromTop 2

/-! ## Values (§188, §214, §228–§230) -/

/-- §214 -/
field type := b0 0
field nameType := b1 0
field value := right 1
/-- Sets `type(p)` and `name_type(p)` together. -/
@[always_inline, inline] def setKind (p : Pointer) (type nameType : Int32) : MfM Unit := setLeft p (pack type nameType)

/-- §587. The dependency list of a dependent variable, and the end of the list before it. -/
field depList := right 1
field prevDep := left 1

/-- §226. The number of references to a macro or a pen beyond the first. -/
field refCount := left 0

/-- §228 -/
field attrHead := left 1
field subscrHead := right 1
/-- §228. The word whose `link` is `subscrHead`. -/
@[always_inline, inline] def subscrHeadLoc (p : Pointer) : Pointer := p + 1
/-- §229 -/
field attrLoc := left 2
field parent := right 2
field subscript := right 2

/-- §230. The parts of a pair or a transform. -/
@[always_inline, inline] def xPartLoc (p : Pointer) : Pointer := p
@[always_inline, inline] def yPartLoc (p : Pointer) : Pointer := p + 2
@[always_inline, inline] def xxPartLoc (p : Pointer) : Pointer := p + 4
@[always_inline, inline] def xyPartLoc (p : Pointer) : Pointer := p + 6
@[always_inline, inline] def yxPartLoc (p : Pointer) : Pointer := p + 8
@[always_inline, inline] def yyPartLoc (p : Pointer) : Pointer := p + 10

/-! ## Knots (§255, §256) -/

/-- §255 -/
field leftType := b0 0
field rightType := b1 0
field xCoord := right 1
field yCoord := right 2
field leftX := right 3
field leftY := right 4
field rightX := right 5
field rightY := right 6

/-- §256. What the words for control points hold before these are known. -/
field leftCurl := right 3
field leftGiven := right 3
field leftTension := right 4
field rightCurl := right 5
field rightGiven := right 5
field rightTension := right 6

/-! The same coordinates by their axis, which is 0 for x and 1 for y. -/

@[always_inline, inline] def coord (axis : Int32) (p : Pointer) : MfM Scaled := right (p + 1 + axis)
@[always_inline, inline] def setCoord (axis : Int32) (p : Pointer) (v : Scaled) : MfM Unit := setRight (p + 1 + axis) v
@[always_inline, inline] def leftCoord (axis : Int32) (p : Pointer) : MfM Scaled := right (p + 3 + axis)
@[always_inline, inline] def setLeftCoord (axis : Int32) (p : Pointer) (v : Scaled) : MfM Unit := setRight (p + 3 + axis) v
@[always_inline, inline] def rightCoord (axis : Int32) (p : Pointer) : MfM Scaled := right (p + 5 + axis)
@[always_inline, inline] def setRightCoord (axis : Int32) (p : Pointer) (v : Scaled) : MfM Unit := setRight (p + 5 + axis) v

/-- §393. At the boundary between two octants, these take the place of the control points. -/
field leftOctant := right 3
field rightOctant := right 5
field leftTransition := right 4
field rightTransition := right 6

/-! ## Pens (§472, §528) -/

/-- §472. The largest coordinate of a pen. -/
field maxOffset := right 9

/-- §528. In an ellipse that is being made, a knot has the direction of the next line and of the last one, the class of the next
line, and the length of the last one. -/
field leftV := right 3
field leftLength := right 4
field rightU := right 5
field rightClass := right 6

/-! ## Edge structures (§325, §326) -/

/-- §325. The previous row, where `link` is the next one. -/
field knil := left 0
/-- §325. The edges of a row. The list `unsorted` ends with `void` or null, and `sorted` with `sentinel`. -/
field sorted := right 1
field unsorted := left 1
@[always_inline, inline] def sortedLoc (p : Pointer) : Pointer := p + 1

/-- §326. In the header: the first and the last row and column, plus `zeroField`. -/
field nMin := left 1
field nMax := right 1
field mMin := left 2
field mMax := right 2
/-- §326. What has to be subtracted from the columns of all edges. -/
field mOffset := left 3
/-- §326. The window that last showed these edges, and when. -/
field lastWindow := right 3
field lastWindowTime := right 4
/-- §326. A row used recently, and its number plus `zeroField`. -/
field nPos := left 5
field nRover := right 5

/-! ## The tables of symbolic tokens (§200) -/

/-- §200. The string that names a token, and the next token that hashes to the same place. -/
@[always_inline, inline] def text (p : Pointer) : MfM StrNumber := hash.get (2 * p)
@[always_inline, inline] def setText (p : Pointer) (s : StrNumber) : MfM Unit := hash.set (2 * p) s
@[always_inline, inline] def next (p : Pointer) : MfM Pointer := hash.get (2 * p + 1)
@[always_inline, inline] def setNext (p q : Pointer) : MfM Unit := hash.set (2 * p + 1) q
/-- §200. The current meaning of a token: a command code, and an operand. -/
@[always_inline, inline] def eqType (p : Pointer) : MfM Int32 := eqtb.get (2 * p + 1)
@[always_inline, inline] def setEqType (p : Pointer) (t : Int32) : MfM Unit := eqtb.set (2 * p + 1) t
@[always_inline, inline] def equiv (p : Pointer) : MfM Int32 := eqtb.get (2 * p)
@[always_inline, inline] def setEquiv (p : Pointer) (v : Int32) : MfM Unit := eqtb.set (2 * p) v

/-- `eqtb[p]:=eqtb[q]` -/
@[inline] def copyEqtb (p q : Pointer) : MfM Unit := do
  setEquiv p (← equiv q)
  setEqType p (← eqType q)

end Mf
