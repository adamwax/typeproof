import Tex.Engine.GetNext

/-!
# The semantic nest (§211–§219)

`cur_list` is the eight globals from `mode` to `eTeXAux`. The last one is a stack of text directions in vertical mode,
the prototype for the box around a display in display math mode, and the latest `\left` or `\middle` in a formula.
-/

namespace Tex.Engine

/-- §216. Puts `cur_list` in its place in the nest, at the given level. -/
def saveList (level : Int32) : Proc Unit := proc do
  nest.set (8 * level) (← mode.get)
  nest.set (8 * level + 1) (← head.get)
  nest.set (8 * level + 2) (← tail.get)
  nest.set (8 * level + 3) (← prevGraf.get)
  nest.set (8 * level + 4) (← modeLine.get)
  nest.set (8 * level + 5) (← auxRight.get)
  nest.set (8 * level + 6) (← auxLeft.get)
  nest.set (8 * level + 7) (← eTeXAux.get)

/-- §214. Appends a node to the current list. -/
@[inline] def tailAppend (p : Pointer) : TexM Unit := do
  setLink (← tail.get) p
  tail.set p

/-- §1034. Sets the space factor for the character `c`. -/
@[inline] def adjustSpaceFactor (c : Int32) : TexM Unit := do
  let s ← sfCode c
  if s == 1000 then spaceFactor.set 1000
  else if s < 1000 then
    if s > 0 then spaceFactor.set s
  else if (← spaceFactor.get) < 1000 then spaceFactor.set 1000
  else spaceFactor.set s

/-- Appends the nodes that `list` keeps to the current list, and empties it. -/
def appendKept (list : Table) : Proc Unit := proc do
  let first ← list.get 0
  if first != null then
    setLink (← tail.get) first
    tail.set (← list.get 1)
    list.set 0 null
    list.set 1 null

/-- Adds the nodes from `first` to `last` to those that `list` keeps. -/
def keepNodes (list : Table) (first last : Pointer) : Proc Unit := proc do
  if first != null then
    if (← list.get 0) == null then list.set 0 first else setLink (← list.get 1) first
    list.set 1 last

/-- §424. The last node of the current list, not counting the end of a formula that was discarded at a line break. -/
def effectiveTail : Proc Pointer := proc do
  let last ← tail.get
  if (← isCharNode last) || (← type last) != mathNode || (← subtype last) != endMCode then return last
  let mut p ← head.get
  repeat
    let next ← link p
    if next == last then break
    p := next
  return p

/-- §216. Enters a new semantic level, in the same mode and with an empty list. -/
def pushNest : Proc Unit := proc do
  let level ← nestPtr.get
  if level > (← maxNestStack.get) then
    maxNestStack.set level
    if level == (← config (·.nestSize)) then overflow "semantic nest size" (← config (·.nestSize))
  saveList level
  nestPtr.set (level + 1)
  let p ← getAvail
  head.set p
  tail.set p
  prevGraf.set 0
  modeLine.set (← line.get)
  eTeXAux.set null

/-- §217. Returns to the semantic level before. -/
def popNest : Proc Unit := proc do
  freeAvail (← head.get)
  nestPtr.decr
  let level ← nestPtr.get
  mode.set (← nest.get (8 * level))
  head.set (← nest.get (8 * level + 1))
  tail.set (← nest.get (8 * level + 2))
  prevGraf.set (← nest.get (8 * level + 3))
  modeLine.set (← nest.get (8 * level + 4))
  auxRight.set (← nest.get (8 * level + 5))
  auxLeft.set (← nest.get (8 * level + 6))
  eTeXAux.set (← nest.get (8 * level + 7))

/-- §422, §1244. Saves the current level, and returns the innermost level that is vertical. -/
partial def verticalLevel : Proc Int32 := proc do
  let level ← nestPtr.get
  saveList level
  search level
where
  search (p : Int32) : Proc Int32 := proc do
    if abs (← nest.get (8 * p)) == vmode then return p
    search (p - 1)

/-- §985. Prints the natural size, stretch and shrink of the current page. -/
def printTotals : Proc Unit := proc do
  printScaled (← pageSoFar.get 1)
  for (k, unit) in [(2, ""), (3, "fil"), (4, "fill"), (5, "filll")] do
    if (← pageSoFar.get k) != 0 then
      print " plus "
      printScaled (← pageSoFar.get k)
      print unit
  if (← pageSoFar.get 6) != 0 then
    print " minus "
    printScaled (← pageSoFar.get 6)

/-- §986. Shows the status of the current page. -/
private def showCurrentPage : Proc Unit := proc do
  let start ← pageHead
  if start != (← pageTail.get) then
    printNl "### current page:"
    if ← outputActive.get then print " (held over for next output)"
    showBox (← link start)
    if (← pageContents.get) > empty then
      printNl "total height "
      printTotals
      printNl " goal height "
      printScaled (← pageSoFar.get 0)
      let first ← pageInsHead
      let mut r ← link first
      while r != first do
        printLn
        printEsc "insert"
        let t ← subtype r
        printInt t
        print " adds "
        printScaled (← if (← count t) == 1000 then height r else do pure ((← xOverN (← height r) 1000) * (← count t)))
        if (← type r) == 1 then
          let broken ← left (r + 1)
          let mut q := start
          let mut n := 0
          repeat
            q := ← link q
            if (← type q) == insNode && (← subtype q) == (← subtype r) then n := n + 1
          until q == broken
          print ", #"
          printInt n
          print " might split"
        r := ← link r

/-- §218. Shows every semantic level that is being worked on. -/
def showActivities : Proc Unit := proc do
  saveList (← nestPtr.get)
  printNl ""
  printLn
  for p in downTo (← nestPtr.get) 0 do
    let m ← nest.get (8 * p)
    let paragraph ← nest.get (8 * p + 3)
    let line ← nest.get (8 * p + 4)
    let aux ← nest.get (8 * p + 5)
    printNl "### "
    printMode m
    print " entered at line "
    printInt (abs line)
    if m == hmode && paragraph != 0x830000 then
      print " (language"
      printInt (paragraph % 0x10000)
      print ":hyphenmin"
      printInt (paragraph / 0x400000)
      printChar ','
      printInt (paragraph / 0x10000 % 64)
      printChar ')'
    if line < 0 then print " (\\output routine)"
    if p == 0 then
      showCurrentPage
      if (← link (← contribHead)) != null then printNl "### recent contributions:"
    showBox (← link (← nest.get (8 * p + 1)))
    let kind := abs m / (maxCommand + 1)
    if kind == 0 then
      printNl "prevdepth "
      if aux <= (← pdfIgnoredDimen.get) then print "ignored" else printScaled aux
      if paragraph != 0 then
        print ", prevgraf "
        printInt paragraph
        print " line"
        if paragraph != 1 then printChar 's'
    else if kind == 1 then
      printNl "spacefactor "
      printInt (← nest.get (8 * p + 6))
      if m > 0 && aux > 0 then
        print ", current language "
        printInt aux
    else if aux != null then
      print "this will begin denominator of:"
      showBox aux

end Tex.Engine
