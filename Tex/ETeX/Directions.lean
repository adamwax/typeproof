import Tex.Engine.Expand

/-!
# The stack of text directions

With `\TeXXeTstate` positive, a horizontal list may mix directions: math nodes with subtypes from `lCode` on mark where
text in one direction starts and ends. A procedure that goes through such a list keeps the stack of the ends that must
still come, as the subtypes of the nodes for them. It also covers formulas, whose ends `beginMCode` and `endMCode` stand
for when a line break has discarded the nodes `before` and `after` them.
-/

namespace Tex.Engine

/-- The stack for the paragraph that is being broken into lines, in vertical mode. -/
abbrev lrSave : Global := eTeXAux
/-- The prototype of the box around a display, in display math mode. -/
abbrev lrBox : Global := eTeXAux

/-- Whether lists may mix text directions. -/
@[inline] def mixesDirections : TexM Bool := return (← texxetState.get) > 0

/-- The subtype of the node that ends what a math node of the given subtype starts or ends. -/
@[inline] def endOf (subtype : Int32) : Int32 := 4 * (subtype / 4) + 3
/-- The subtype of the node that starts what one of the given subtype ends. -/
@[inline] def beginOf (subtype : Int32) : Int32 := subtype - 1

/-- Puts `code` on the stack at `stack`, and returns the new stack. -/
@[inline] def pushEnd (stack : Pointer) (code : Int32) : TexM Pointer := do
  let p ← getAvail
  setInfo p code
  setLink p stack
  return p

/-- Takes the top off the stack at `stack`, and returns the rest. -/
@[inline] def popEnd (stack : Pointer) : TexM Pointer := do
  let rest ← link stack
  freeAvail stack
  return rest

/-- Whether the innermost thing that has started is what the node `p` ends. -/
@[inline] def matchesTop (stack p : Pointer) : TexM Bool := return (← info stack) == endOf (← subtype p)

/-! ## Reversing lists

Right-to-left text is set by turning its list around. Edge nodes, which share their number with `styleNode`, mark where
the direction changes in the result. -/

/-- The direction in which a list goes, as `curDir` and the subtypes of edge nodes give it. -/
codes 0 leftToRight rightToLeft

abbrev edgeNode : Int32 := styleNode
/-- How far the left edge for the leaders after an edge node is from the point behind that node. -/
field edgeDist := right 2

/-- An edge node of width `w`, after which the text goes in the given direction. -/
def newEdge (direction : Int32) (w : Scaled) : Proc Pointer := proc do
  let p ← getNode styleNodeSize
  setKind p edgeNode direction
  setWidth p w
  setEdgeDist p 0
  return p

/-- The opposite of the current direction. -/
@[inline] def reflected : TexM Int32 := return 1 - (← curDir.get)

/-- How many directions and formulas have started and not ended yet in the list that is being reversed. -/
structure Unmatched where
  /-- Those that go the way of the whole list, whose math nodes become kerns. -/
  along : Nat := 0
  /-- Those that go against it, and all that they contain; their starts and ends trade places. -/
  against : Nat := 0

/-- Changes the math node `p` for a list that is being reversed. Returns `none` if the part to reverse ends there. -/
def turnMathNode (p : Pointer) (unmatched : Unmatched) : TexM (Option Unmatched) := do
  let { along, against } := unmatched
  let kind ← subtype p
  if odd kind then
    if !(← matchesTop (← lrPtr.get) p) then
      setType p kernNode
      lrProblems.incr
      return some unmatched
    lrPtr.set (← popEnd (← lrPtr.get))
    if against > 0 then
      setSubtype p (beginOf kind)
      return some { along, against := against - 1 }
    setType p kernNode
    return if along > 0 then some { along := along - 1, against } else none
  lrPtr.set (← pushEnd (← lrPtr.get) (endOf kind))
  if against > 0 || kind / rCode != (← curDir.get) then
    setSubtype p (kind + 1)
    return some { along, against := against + 1 }
  setType p kernNode
  return some { along := along + 1, against }

/-! ## Problems -/

/-- Reports the ends of text directions that were missing or extra. -/
def reportDirections : Proc Unit := proc do
  let problems ← lrProblems.get
  printLn
  printNl "\\endL or \\endR problem ("
  printInt (problems / 10000)
  print " missing, "
  printInt (problems % 10000)
  print " extra"
  lrProblems.set 0

end Tex.Engine
