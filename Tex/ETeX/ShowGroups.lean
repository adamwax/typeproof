import Tex.ETeX.Groups
import Tex.Engine.Nest

/-!
# Showing the groups and conditionals that have not ended

This is for `\showgroups` and `\showifs`, and for the end of a job that has left groups open.
-/

namespace Tex.Engine

/-- Prints the size that the box of the current group will have, if it was specified. -/
private def showPackaging : Proc Unit := proc do
  let size ← saved (-2)
  if size != 0 then
    printChar ' '
    print (if (← saved (-3)) == exactly then "to" else "spread")
    printScaled size
    print "pt"

/-- Prints what is to happen with the box of the current group, which is part of a list in mode `mode`. -/
private def showBoxContext (mode : Int32) : Proc Unit := proc do
  let context ← saved (-4)
  if context == 0 then return
  else if context < boxFlag then
    printCmdChr (if abs mode == vmode then hmoveCmd else vmoveCmd) (if context > 0 then 0 else 1)
    printScaled (abs context)
    print "pt"
  else if context < shipOutFlag then
    if context >= globalBoxFlag then printEsc "global"
    printEsc "setbox"
    printInt (context - if context >= globalBoxFlag then globalBoxFlag else boxFlag)
    printChar '='
  else printCmdChr leaderShipCmd (context - (leaderFlag - aLeaders))

/-- What the display of the groups knows about alignments. -/
private inductive Alignment where
  /-- The next alignment group is an entry. -/
  | entry
  /-- The next alignment group is the whole alignment. -/
  | whole
  /-- The next alignment group is a row that is over. -/
  | row

/-- Shows every group, from the innermost to the outermost. -/
partial def showSaveGroups : Proc Unit := proc do
  let level ← nestPtr.get
  saveList level
  let ptr ← savePtr.get
  let groupLevel ← curLevel.get
  let group ← curGroup.get
  savePtr.set (← curBoundary.get)
  curLevel.decr
  printNl ""
  printLn
  showGroup level .entry
  savePtr.set ptr
  curLevel.set groupLevel
  curGroup.set group
where
  /-- Shows the current group, whose lists are at level `p` of the nest and below, and then those around it. -/
  showGroup (p : Int32) (alignment : Alignment) : Proc Unit := proc do
    printNl "### "
    printGroup true
    if (← curGroup.get) == bottomLevel then return
    let (p, m) ← outerList p
    print " ("
    let (p, alignment) ← showStart p m alignment
    printChar ')'
    curLevel.decr
    let ptr ← savePtr.get
    curGroup.set (← saveLevel ptr)
    savePtr.set (← saveIndex ptr)
    showGroup p alignment
  /-- The mode of the innermost list from level `p` down that is not a paragraph, and the level below it. -/
  outerList (p : Int32) : TexM (Int32 × Int32) := do
    if p == 0 then return (0, vmode)
    let m ← nest.get (8 * p)
    if m == hmode then outerList (p - 1) else return (p - 1, m)
  /-- Prints the command that started the current group, whose list is in mode `m` and part of the one at level `p`.
  Returns the level that the group around it is at, and what is known about alignments then. -/
  showStart (p m : Int32) (alignment : Alignment) : TexM (Int32 × Alignment) := do
    let group ← curGroup.get
    let box (name : String) : TexM Unit := do
      printEsc name
      showPackaging
      printChar '{'
    let mode ← nest.get (8 * p)
    if group == simpleGroup then
      printChar '{'
      return (p + 1, alignment)
    else if group == hboxGroup || group == adjustedHboxGroup || group == vboxGroup || group == vtopGroup then
      showBoxContext mode
      box (if group == vboxGroup then "vbox" else if group == vtopGroup then "vtop" else "hbox")
    else if group == alignGroup then
      match alignment with
      | .whole =>
        box (if m == -vmode then "halign" else "valign")
        return (p, .entry)
      | .entry =>
        print "align entry"
        return (if p >= 1 then p - 1 else p, .whole)
      | .row =>
        printEsc "cr"
        return (p + 1, .whole)
    else if group == noAlignGroup then
      printEsc "noalign"
      printChar '{'
      return (p + 1, .row)
    else if group == outputGroup then printEsc "output"
    else if group == mathGroup then printChar '{'
    else if group == discGroup || group == mathChoiceGroup then
      printEsc (if group == discGroup then "discretionary" else "mathchoice")
      for i in upTo 1 3 do
        if i <= (← saved (-2)) then print "{}"
      printChar '{'
    else if group == insertGroup then
      let n ← saved (-2)
      if n >= 255 then printEsc "vadjust"
      else
        printEsc "insert"
        printInt n
      printChar '{'
    else if group == vcenterGroup then box "vcenter"
    else if group == semiSimpleGroup then
      printEsc "begingroup"
      return (p + 1, alignment)
    else if group == mathShiftGroup then
      if m != mmode && mode == mmode then printCmdChr eqNoCmd (← saved (-2))
      else print (if m == mmode then "$$" else "$")
    else if group == mathLeftGroup then
      printEsc (if (← type (← nest.get (8 * (p + 1) + 7))) == leftNoad then "left" else "middle")
    return (p, alignment)

/-- Shows every conditional, from the innermost to the outermost. -/
partial def showConditions : Proc Unit := proc do
  printNl ""
  printLn
  let p ← condPtr.get
  if p == null then
    printNl "### "
    print "no active conditionals"
  else showCondition p (← count p) (← curIf.get) (← ifLine.get) (← ifLimit.get)
where
  count (p : Pointer) : Proc Int32 := proc do
    if p == null then return 0 else return (← count (← link p)) + 1
  /-- Shows conditional number `n`; `p` has what there is to know about the one around it. -/
  showCondition (p : Pointer) (n test line limit : Int32) : Proc Unit := proc do
    printNl "### level "
    printInt n
    print ": "
    printCmdChr ifTestCmd test
    if limit == fiCode then printEsc "else"
    printIfLine line
    let next ← link p
    if next != null then showCondition next (n - 1) (← subtype p) (← ifLineField p) (← type p)

end Tex.Engine
