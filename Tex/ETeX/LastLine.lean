import Tex.Engine.BreakNodes
import Tex.ETeX.Expressions

/-!
# How well a line fits, and `\lastlinefit` (§851–§855, §863)

With `\lastlinefit` positive, the last line of a paragraph stretches or shrinks like the line before it, or by that many
thousandths as much, if nothing but `\parfillskip` would otherwise fill it.
-/

namespace Tex.Engine

/-- §852, §853. The badness of a line that is `shortfall` too short; one that cannot shrink enough gets `infBad + 1`.
-/
@[inline] def lineBadness (shortfall : Scaled) : TexM Int32 := do
  if shortfall > 0 then
    if (← curActiveWidth.get 3) != 0 || (← curActiveWidth.get 4) != 0 || (← curActiveWidth.get 5) != 0 then return 0
    let stretch ← curActiveWidth.get 2
    if shortfall > 7230584 && stretch < 1663497 then return infBad
    return badness shortfall stretch
  else
    let shrink ← curActiveWidth.get 6
    if -shortfall > shrink then return infBad + 1
    return badness (-shortfall) shrink

/-- §852, §853. The fitness class of a line that is `shortfall` too short and has badness `b`. -/
@[inline] def fitnessClass (shortfall : Scaled) (b : Int32) : Int32 :=
  if shortfall > 0 then if b > 99 then veryLooseFit else if b > 12 then looseFit else decentFit
  else if b > 12 then tightFit else decentFit

/-- How a line fits, with what goes into `activeShort` and `activeGlue`. -/
structure Fit where
  badness : Int32
  fitClass : Int32
  short : Scaled
  glue : Scaled

/-- §827. Finds out whether to adjust the last line. That needs infinite stretch from `\parfillskip`, and none from the
glue at both sides of the lines. -/
def checkLastLine : Proc Unit := proc do
  doLastLineFit.set false
  activeSize.set activeNodeSize
  if (← lastLineFit.get) > 0 then
    let q ← gluePtr (← lastLineFill.get)
    let order ← stretchOrder q
    if (← stretch q) > 0 && order > normal && (← background.get 3) == 0 && (← background.get 4) == 0
        && (← background.get 5) == 0 then
      doLastLineFit.set true
      activeSize.set (activeNodeSize + 2)
      for k in upTo 0 2 do fillWidth.set k 0
      fillWidth.set (order - 1) (← stretch q)

/-- How the last line fits if it is adjusted like the line that ends at the active node `r`, or `none` if it is not. -/
private def adjustedFit? (r : Pointer) (shortfall : Scaled) : TexM (Option Fit) := do
  let short ← activeShort r
  let glue ← activeGlue r
  if short == 0 || glue <= 0 then return none
  for k in upTo 0 2 do
    if (← curActiveWidth.get (k + 3)) != (← fillWidth.get k) then return none
  let available ← curActiveWidth.get (if short > 0 then 2 else 6)
  if available <= 0 then return none
  let part ← lastLineFit.get
  let wanted? := do
    let g ← scaleBy available short glue maxDimen
    if part < 1000 then scaleBy g part 1000 maxDimen else some g
  let wanted := wanted?.getD (if short > 0 then maxDimen else -maxDimen)
  if wanted == 0 then return none
  let g := if wanted > 0 then min wanted shortfall else max wanted (-available)
  let b := if g > 7230584 && available < 1663497 then infBad else badness (abs g) available
  return some { badness := b, fitClass := fitnessClass wanted b, short := shortfall, glue := g }

/-- §851, §852. How a line from the active node `r` to the current place fits, which is `shortfall` too short. -/
def fitLine (r : Pointer) (shortfall : Scaled) : TexM (Option Fit) := do
  let isLast := (← curP.get) == null
  let isFilled := shortfall > 0 && ((← curActiveWidth.get 3) != 0 || (← curActiveWidth.get 4) != 0
    || (← curActiveWidth.get 5) != 0)
  if isFilled && isLast then
    if let some fit ← adjustedFit? r shortfall then return some fit
  let b ← lineBadness shortfall
  let short := if isFilled || isLast then 0 else shortfall
  let glue ← if short > 0 then curActiveWidth.get 2 else if short < 0 then curActiveWidth.get 6 else pure 0
  return some { badness := b, fitClass := fitnessClass shortfall b, short, glue }

/-- §846. Traces what the active node `q` says about its line. -/
def printFit (q : Pointer) : Proc Unit := proc do
  print " s="
  printScaled (← activeShort q)
  print (if (← curP.get) == null then " a=" else " g=")
  printScaled (← activeGlue q)

/-- §863. Adjusts the last line, after the breakpoints have been chosen. -/
def adjustLastLine : Proc Unit := proc do
  let best ← bestBet.get
  if (← activeShort best) == 0 then doLastLineFit.set false
  else
    let fill ← lastLineFill.get
    let q ← newSpec (← gluePtr fill)
    deleteGlueRef (← gluePtr fill)
    setWidth q ((← width q) + (← activeShort best) - (← activeGlue best))
    setStretch q 0
    setGluePtr fill q

end Tex.Engine
