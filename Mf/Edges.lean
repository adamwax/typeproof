import Mf.Moves
import Mf.Variables

/-!
# Edge structures (§323–§385)

A picture is stored as its edges: for each row, the columns in which the weight of the pixels changes, and by how much.
`curEdges` is the picture that most of these procedures work on.
-/

namespace Mf

open Tex

/-- §326. Makes the edge structure `h` empty. -/
def initEdges (h : Pointer) : Proc Unit := proc do
  setKnil h h
  setLink h h
  setNMin h (zeroField + 4095)
  setNMax h (zeroField - 4095)
  setMMin h (zeroField + 4095)
  setMMax h (zeroField - 4095)
  setMOffset h zeroField
  setLastWindow h 0
  setLastWindowTime h 0
  setNRover h h
  setNPos h 0

/-- A new empty edge structure. -/
def newEdges : Proc Pointer := proc do
  let h ← getNode edgeHeaderSize
  initEdges h
  return h

/-- Changes the data of all edges in the lists `p`, `link p` and so on, up to the end of either kind of list. -/
@[specialize] private partial def changeRow (change : Int32 → Int32) (p : Pointer) : Proc Unit := proc do
  if p > void && p != (← sentinel) then
    setInfo p (change (← info p))
    changeRow change (← link p)

/-- Changes the data of all edges in the rows of `h` from `q` on. -/
@[specialize] private partial def changeEdges (change : Int32 → Int32) (h q : Pointer) : Proc Unit := proc do
  if q != h then
    changeRow change (← sorted q)
    changeRow change (← unsorted q)
    changeEdges change h (← link q)

/-! ## Making room (§328–§331) -/

/-- §328. Moves the edges so that `mOffset` becomes 0 again. -/
def fixOffset (h : Pointer) : Proc Unit := proc do
  let delta := 8 * ((← mOffset h) - zeroField)
  setMOffset h zeroField
  changeEdges (· - delta) h (← link h)

/-- A new row without edges between the neighbours `below` and `above`. -/
private def insertRow (below above : Pointer) : Proc Pointer := proc do
  let q ← getNode rowNodeSize
  setSorted q (← sentinel)
  setUnsorted q void
  setLink below q
  setKnil q below
  setLink q above
  setKnil above q
  return q

/-- §329. Makes room in `curEdges` for columns `ml` to `mr` and rows `nl` to `nr - 1`. -/
def edgePrep (ml mr nl nr : Int32) : Proc Unit := proc do
  let h ← curEdges.get
  let ml := ml + zeroField
  let mr := mr + zeroField
  let nl := nl + zeroField
  let nr := nr - 1 + zeroField
  if ml < (← mMin h) then setMMin h ml
  if mr > (← mMax h) then setMMax h mr
  let shift := (← mOffset h) - zeroField
  if !isValid ((← mMin h) + shift) || !isValid ((← mMax h) + shift) then fixOffset h
  if (← link h) == h then
    setNMin h (nr + 1)
    setNMax h nr
  let bottom ← nMin h
  if nl < bottom then
    setNMin h nl
    for _ in upTo nl (bottom - 1) do discard (insertRow h (← link h))
    if (← nRover h) == h then setNPos h (nl - 1)
  let top ← nMax h
  if nr > top then
    setNMax h nr
    for _ in upTo (top + 1) nr do discard (insertRow (← knil h) h)
    if (← nRover h) == h then setNPos h (nr + 1)
where
  @[inline] isValid (m : Int32) : Bool := abs (m - 4096) < 4096

/-! ## Showing edges (§332, §333) -/

/-- §332. Prints `curEdges`, with this much added to all coordinates. -/
partial def printEdges (comment : String) (startsLine : Bool) (xOff yOff : Int32) : Proc Unit := proc do
  printDiagnostic "Edge structure" comment startsLine
  let h ← curEdges.get
  rows h (← mOffset h) (← knil h) ((← nMax h) - zeroField)
  endDiagnostic true
where
  rows (h offset p n : Int32) : Proc Unit := proc do
    if p == h then return
    let q ← unsorted p
    let r ← sorted p
    if q > void || r != (← sentinel) then
      printNl "row "
      printInt (n + yOff)
      printChar ':'
      edges offset q
      print " |"
      edges offset r
    rows h offset (← knil p) (n - 1)
  edges (offset q : Int32) : Proc Unit := proc do
    if q > void && q != (← sentinel) then
      let d ← info q
      if (← fileOffset.get) > (← config (·.maxPrintLine)) - 9 then printNl " " else printChar ' '
      printInt (d / 8 - offset + xOff)
      let w := d % 8 - zeroW
      for _ in upTo 1 w do printChar '+'
      for _ in upTo 1 (-w) do printChar '-'
      edges offset (← link q)

/-! ## Copying and transforming (§334–§345) -/

/-- Copies the edges from `r` on after the node `rr`, up to the end of either kind of list. -/
private partial def copyList (r rr : Pointer) : Proc Unit := proc do
  if r <= void || r == (← sentinel) then return ← setLink rr r
  let ss ← getAvail
  setLink rr ss
  setInfo ss (← info r)
  copyList (← link r) ss

/-- §335. Copies the edges of row `p` into the new row `pp`. -/
private def copyRow (p pp : Pointer) : Proc Unit := proc do
  copyList (← sorted p) (sortedLoc pp)
  let head ← tempHead
  copyList (← unsorted p) head
  setUnsorted pp (← link head)

/-- §334 -/
partial def copyEdges (h : Pointer) : Proc Pointer := proc do
  let hh ← getNode edgeHeaderSize
  for k in upTo 1 4 do copyWord (hh + k) (h + k)
  setNPos hh ((← nMax hh) + 1)
  setNRover hh hh
  rows (← link h) hh hh
  return hh
where
  rows (p qq hh : Pointer) : Proc Unit := proc do
    if p == h then
      setLink qq hh
      setKnil hh qq
    else
      let pp ← getNode rowNodeSize
      setLink qq pp
      setKnil pp qq
      copyRow p pp
      rows (← link p) pp hh

/-- §336. Turns `curEdges` upside down. -/
partial def yReflectEdges : Proc Unit := proc do
  let h ← curEdges.get
  let mirror := zeroField + zeroField - 1
  let bottom ← nMin h
  setNMin h (mirror - (← nMax h))
  setNMax h (mirror - bottom)
  setNPos h (mirror - (← nPos h))
  reverse h (← link h) h
  setLastWindowTime h 0
where
  reverse (h p q : Pointer) : Proc Unit := proc do
    let r ← link p
    setLink p q
    setKnil q p
    if p != h then reverse h r p

/-- Reverses the list `q` of sorted edges, putting it in front of `r`. -/
private partial def reverseList (q r : Pointer) : Proc Pointer := proc do
  if q == (← sentinel) then return r
  let s ← link q
  setLink q r
  reverseList s q

/-- §337. Exchanges left and right in `curEdges`. -/
partial def xReflectEdges : Proc Unit := proc do
  let h ← curEdges.get
  let first ← mMin h
  setMMin h (zeroField + zeroField - (← mMax h))
  setMMax h (zeroField + zeroField - first)
  let m := (zeroField + (← mOffset h)) * 8 + zeroW + zeroW
  setMOffset h zeroField
  changeEdges (m - ·) h (← link h)
  rows h (← link h)
  setLastWindowTime h 0
where
  rows (h p : Pointer) : Proc Unit := proc do
    setSorted p (← reverseList (← sorted p) (← sentinel))
    let next ← link p
    if next != h then rows h next

/-- §340, §342. Reports that a picture cannot be made larger. -/
private def scalingError (command : String) : Proc Unit := proc do
  printErr "Scaled picture would be too big"
  help #[s!"I can't {command} the picture as requested---it would", "make some coordinates too large or too small.",
    "Proceed, and I'll omit the transformation."]
  putGetError

/-- §340. Makes `curEdges` `s` times as high. -/
partial def yScaleEdges (s : Int32) : Proc Unit := proc do
  let h ← curEdges.get
  let top := s * ((← nMax h) + 1 - zeroField)
  let bottom := s * ((← nMin h) - zeroField)
  if top >= 4096 || bottom <= -4096 then return ← scalingError "yscale"
  setNMax h (top - 1 + zeroField)
  setNMin h (bottom + zeroField)
  rows h (← link h)
  setLastWindowTime h 0
where
  /-- §341 -/
  rows (h p : Pointer) : Proc Unit := proc do
    for _ in upTo 2 s do copyRow p (← insertRow (← knil p) p)
    let next ← link p
    if next != h then rows h next

/-- §342. Makes `curEdges` `s` times as wide. -/
def xScaleEdges (s : Int32) : Proc Unit := proc do
  let h ← curEdges.get
  let right := (← mMax h) - zeroField
  let left := (← mMin h) - zeroField
  if s * right >= 4096 || s * left <= -4096 then return ← scalingError "xscale"
  if right != 0 || left != 0 then
    setMMax h (s * right + zeroField)
    setMMin h (s * left + zeroField)
    let delta := 8 * (zeroField - s * (← mOffset h))
    setMOffset h zeroField
    changeEdges (fun t => (t - t % 8) * s + t % 8 + delta) h (← link h)
    setLastWindowTime h 0

/-- §345. Sorts edges in the same column by weight again, after a change of sign. The list from `q` to `r` is in the wrong
order, and comes after the node `u`. -/
private partial def reverseColumns (u q r : Pointer) : Proc Unit := proc do
  let s ← link r
  if (← info s) > (← info r) then
    setLink u q
    if s != (← sentinel) then reverseColumns r s s
  else
    setLink r (← link s)
    setLink s q
    reverseColumns u s r

/-- §344. Changes the sign of all weights of the edge structure `h`. -/
partial def negateEdges (h : Pointer) : Proc Unit := proc do
  changeEdges (fun d => 8 - 2 * (d % 8) + d) h (← link h)
  rows (← link h)
  setLastWindowTime h 0
where
  rows (p : Pointer) : Proc Unit := proc do
    if p == h then return
    let q ← sorted p
    if q != (← sentinel) then reverseColumns (sortedLoc p) q q
    rows (← link p)

/-! ## Sorting and culling (§346–§353) -/

/-- The last node of a sorted list from `r` on before one whose data are at least `k`. -/
private partial def lastBelow (k r : Int32) : Proc Pointer := proc do
  let q ← link r
  if k > (← info q) then lastBelow k q else return r

/-- §347. Merges the sorted list `p` into the one after the node `r`. Both end with `sentinel`. -/
private partial def mergeSorted (p r : Pointer) : Proc Unit := proc do
  let r ← lastBelow (← info p) r
  let q ← link r
  setLink r p
  let s ← link p
  setLink p q
  if s != (← sentinel) then mergeSorted s p

/-- §346. Moves the unsorted edges of row `h`, of which there are some, to the sorted ones. -/
partial def sortEdges (h : Pointer) : Proc Unit := proc do
  let r ← unsorted h
  setUnsorted h null
  let p ← link r
  let head ← tempHead
  setLink r (← sentinel)
  setLink head r
  insertAll head p
  mergeSorted (← link head) (sortedLoc h)
where
  insertAll (head p : Pointer) : Proc Unit := proc do
    if p > void then
      let r ← lastBelow (← info p) head
      let next ← link p
      setLink p (← link r)
      setLink r p
      insertAll head next

/-- §349, §350. Replaces the edges from `q` on by those of a row in which the weight is `wIn` where it was between `wLo` and `wHi`,
and `wOut` elsewhere. They go after the node `r`. Returns the last one. Up to column `m`, the old weight is `ww` and the new
one `w`, for which there are edges with the sum `previous`. -/
private partial def cullRow (wLo wHi wOut wIn : Int32) (r q m ww w previous : Int32) : Proc Pointer := proc do
  let isEnd := q == (← sentinel)
  let d ← info q
  let column := d / 8
  let mut last := r
  if column > m && w != previous then
    last := ← getAvail
    setLink r last
    setInfo last (8 * m + zeroW + w - previous)
  if isEnd then
    setLink last q
    return last
  let previous := if column > m then w else previous
  let ww := ww + d % 8 - zeroW
  let next ← link q
  freeAvail q
  cullRow wLo wHi wOut wIn last next column ww (if ww >= wLo && ww <= wHi then wIn else wOut) previous

/-- §353. Removes the rows of `h` from `p` on. -/
private partial def freeRows (h p : Pointer) : Proc Unit := proc do
  if p != h then
    let q ← link p
    freeNode p rowNodeSize
    freeRows h q

/-- §348. Gives the pixels of `curEdges` the weight `wIn` where it was between `wLo` and `wHi`, and `wOut` elsewhere. -/
partial def cullEdges (wLo wHi wOut wIn : Int32) : Proc Unit := proc do
  let h ← curEdges.get
  rows h (← link h) (← nMin h) maxHalfword 0 maxHalfword 0
  setLastWindowTime h 0
where
  rows (h p n firstRow lastRow least greatest : Int32) : Proc Unit := proc do
    if p == h then
      if firstRow > lastRow then
        freeRows h (← link h)
        return ← initEdges h
      return ← trim h firstRow lastRow least greatest
    if (← unsorted p) > void then sortEdges p
    let q ← sorted p
    if q == (← sentinel) then return ← rows h (← link p) (n + 1) firstRow lastRow least greatest
    let head ← tempHead
    let r ← cullRow wLo wHi wOut wIn head q 1000000 0 0 0
    let first ← link head
    setSorted p first
    if r == head then rows h (← link p) (n + 1) firstRow lastRow least greatest
    else rows h (← link p) (n + 1) (min firstRow n) n (min least (← info first)) (max greatest (← info r))
  /-- §352. Deletes empty rows at the top and the bottom. -/
  trim (h firstRow lastRow least greatest : Int32) : Proc Unit := proc do
    for _ in upTo ((← nMin h) + 1) firstRow do
      let p ← link h
      setLink h (← link p)
      setKnil (← link p) h
      freeNode p rowNodeSize
    for _ in upTo (lastRow + 1) (← nMax h) do
      let p ← knil h
      setKnil h (← knil p)
      setLink (← knil p) h
      freeNode p rowNodeSize
    setNMin h firstRow
    setNMax h lastRow
    setNPos h (lastRow + 1)
    setNRover h h
    setMMin h (least / 8 - (← mOffset h) + zeroField)
    setMMax h (greatest / 8 - (← mOffset h) + zeroField)

/-! ## Exchanging rows and columns (§354–§365) -/

/-- §362. Puts edges of weight `w` into the lists `move j` for `j` from `first` to `last - 1`. -/
private def horizontalEdges (first last base w : Int32) : Proc Unit := proc do
  if last >= (← config (·.moveSize)) then confusion "xy"
  let extras := (abs w - 1) / 3
  let extra := if w > 0 then 3 else -3
  for j in upTo first (last - 1) do
    for _ in upTo 1 extras do insert j (base + extra)
    insert j (base + w - extras * extra)
where
  insert (j data : Int32) : Proc Unit := proc do
    let s ← getAvail
    setInfo s data
    setLink s (← move.get j)
    move.set j s

/-- §358. Finds the edges between two rows, whose edges are `p` above and `r` below, and frees the upper ones. To the left of
column `m`, the weight above minus the one below is `w`. -/
private partial def swapRow (mMagic nMagic p r m w : Int32) : Proc Unit := proc do
  let pd ← info p
  let rd ← info r
  let column := min pd rd / 8
  if w != 0 && m != column then horizontalEdges (m - mMagic) (column - mMagic) nMagic w
  if pd < rd then
    let s ← link p
    freeAvail p
    swapRow mMagic nMagic s r column (w + pd % 8 - zeroW)
  else if r != (← sentinel) then swapRow mMagic nMagic p (← link r) column (w - (rd % 8 - zeroW))

/-- §354. Exchanges x and y in `curEdges`. -/
partial def xySwapEdges : Proc Unit := proc do
  let h ← curEdges.get
  let end_ ← sentinel
  let spread := (← mMax h) - (← mMin h)
  if spread > (← config (·.moveSize)) then overflow "move table size" (← config (·.moveSize))
  for j in upTo 0 spread do move.set j end_
  let bottom ← getNode rowNodeSize
  setSorted bottom end_
  setUnsorted bottom null
  setKnil bottom h
  setKnil (← link h) bottom
  let top ← getNode rowNodeSize
  setSorted top end_
  setKnil top (← knil h)
  rows h top ((← mMin h) + (← mOffset h) - zeroField) (8 * (← nMax h) + 8 + zeroW)
  move.set spread 0
  let j ← firstRow end_ 0
  if j == spread then return ← initEdges h
  -- §364
  let column ← mMin h
  setMMin h (← nMin h)
  setMMax h ((← nMax h) + 1)
  setMOffset h zeroField
  let jj ← lastRow end_ (spread - 1)
  setNMin h (j + column)
  setNMax h (jj + column)
  let mut q := h
  for k in upTo j jj do
    let p ← getNode rowNodeSize
    setLink q p
    setKnil p q
    setSorted p (← move.get k)
    setUnsorted p null
    q := p
  setLink q h
  setKnil h q
  setNPos h ((← nMax h) + 1)
  setNRover h h
  setLastWindowTime h 0
where
  rows (h p mMagic nMagic : Int32) : Proc Unit := proc do
    let q ← knil p
    if q == h then return ← freeNode p rowNodeSize
    if (← unsorted q) > void then sortEdges q
    let upper ← sorted p
    freeNode p rowNodeSize
    swapRow mMagic nMagic upper (← sorted q) 0 0
    rows h q mMagic (nMagic - 8)
  firstRow (end_ j : Int32) : Proc Int32 := proc do
    if (← move.get j) == end_ then firstRow end_ (j + 1) else return j
  lastRow (end_ j : Int32) : Proc Int32 := proc do
    if (← move.get j) == end_ then lastRow end_ (j - 1) else return j

/-! ## Adding pictures (§366–§370) -/

/-- §366. Moves the edges of the edge structure `h` into `curEdges`. -/
partial def mergeEdges (h : Pointer) : Proc Unit := proc do
  if (← link h) == h then return
  let to ← curEdges.get
  if (← mMin h) < (← mMin to) || (← mMax h) > (← mMax to) || (← nMin h) < (← nMin to) || (← nMax h) > (← nMax to) then
    edgePrep ((← mMin h) - zeroField) ((← mMax h) - zeroField) ((← nMin h) - zeroField) ((← nMax h) - zeroField + 1)
  let delta := 8 * ((← mOffset to) - (← mOffset h))
  if delta != 0 then changeEdges (· + delta) h (← link h)
  rows (← rowAbove (← link to) ((← nMin h) - (← nMin to))) (← link h)
where
  rowAbove (p n : Int32) : Proc Pointer := proc do
    if n > 0 then rowAbove (← link p) (n - 1) else return p
  rows (p pp : Pointer) : Proc Unit := proc do
    mergeRow p pp
    let next ← link pp
    if next != h then rows (← link p) next
  /-- §368 -/
  mergeRow (p pp : Pointer) : Proc Unit := proc do
    let qq ← unsorted pp
    if qq > void then
      if (← unsorted p) > void then setLink (← lastUnsorted qq) (← unsorted p)
      setUnsorted p qq
    setUnsorted pp null
    let qq ← sorted pp
    if qq != (← sentinel) then
      if (← unsorted p) == void then setUnsorted p null
      setSorted pp (← sentinel)
      if (← sorted p) == (← sentinel) then setSorted p qq else mergeSorted qq (sortedLoc p)
  lastUnsorted (q : Pointer) : Proc Pointer := proc do
    let next ← link q
    if next > void then lastUnsorted next else return q

/-- §369. The sum of the weights of all pixels in the edge structure `h`. -/
partial def totalWeight (h : Pointer) : Proc Int32 := proc do rows (← link h) 0
where
  rows (p n : Int32) : Proc Int32 := proc do
    if p == h then return n
    rows (← link p) (← edges (← unsorted p) (← edges (← sorted p) n))
  edges (q n : Int32) : Proc Int32 := proc do
    if q <= void || q == (← sentinel) then return n
    let d ← info q
    edges (← link q) (n - (d % 8 - zeroW) * (d / 8))

/-- §385. Frees an edge structure. -/
partial def tossEdges (h : Pointer) : Proc Unit := proc do
  rows (← link h)
  freeNode h edgeHeaderSize
where
  rows (q : Pointer) : Proc Unit := proc do
    if q == h then return
    flushList (← sorted q)
    if (← unsorted q) > void then flushList (← unsorted q)
    let next ← link q
    freeNode q rowNodeSize
    rows next

/-! ## Tracing (§371–§373) -/

/-- §372 -/
def beginEdgeTracing : Proc Unit := proc do
  printDiagnostic "Tracing edges" "" true
  print " (weight "
  printInt (← curWt.get)
  printChar ')'
  traceX.set (-4096)

/-- §372 -/
private def traceCorner : Proc Unit := proc do
  if (← fileOffset.get) > (← config (·.maxPrintLine)) - 13 then printNl ""
  printChar '('
  printInt (← traceX.get)
  printChar ','
  printInt (← traceYy.get)
  printChar ')'
  traceY.set (← traceYy.get)

/-- §372 -/
def endEdgeTracing : Proc Unit := proc do
  if (← traceX.get) == -4096 then printNl "(No new edges added.)"
  else
    traceCorner
    printChar '.'
  endDiagnostic true

/-- §373. Traces the new edge `r` in row `n`. -/
private def traceNewEdge (r n : Int32) : Proc Unit := proc do
  let d ← info r
  let m := d / 8 - (← mOffset (← curEdges.get))
  let goesDown := d % 8 - zeroW == (← curWt.get)
  let start := if goesDown then n + 1 else n
  let stop := if goesDown then n else n + 1
  let last ← traceX.get
  if m != last then
    if last == -4096 then
      printNl ""
      traceYy.set start
    else if (← traceYy.get) != start then printChar '?'
    else traceCorner
    traceX.set m
    traceCorner
  else
    if start != (← traceYy.get) then printChar '!'
    let y ← traceY.get
    let yy ← traceYy.get
    if start < stop && y > yy || start > stop && y < yy then traceCorner
  traceYy.set stop

/-! ## New edges (§374–§384) -/

/-- §377. The row number `n` of the edge structure `h`. -/
private partial def findRow (h n : Int32) : Proc Pointer := proc do go ((← nPos h) - zeroField) (← nRover h)
where
  go (k p : Int32) : Proc Pointer := proc do
    if k == n then return p else if k < n then go (k + 1) (← link p) else go (k - 1) (← knil p)

/-- Adds an edge to row `p`, which has number `n`. -/
private def addEdge (p data n : Int32) : Proc Unit := proc do
  let r ← getAvail
  setInfo r data
  setLink r (← unsorted p)
  setUnsorted p r
  if (← tracingEdges.get) > 0 then traceNewEdge r n

/-- §374. Adds the edges of a straight line to `curEdges`. -/
partial def lineEdges (x0 y0 x1 y1 : Scaled) : Proc Unit := proc do
  let n0 := roundUnscaled y0
  let n1 := roundUnscaled y1
  if n0 == n1 then return
  let m0 := roundUnscaled x0
  let m1 := roundUnscaled x1
  let h ← curEdges.get
  let base := 8 * (← mOffset h) + zeroW
  let weight ← curWt.get
  edgePrep (min m0 m1) (max m0 m1) (min n0 n1) (max n0 n1)
  let start := n0 * unity - halfUnit
  if n0 < n1 then up h (base - weight) (← findRow h n0) n0 (unity - (y0 - start)) (y1 - start)
  else down h (base + weight) (← findRow h (n0 - 1)) (n0 - 1) (y0 - start) (y1 - start)
where
  finish (h p n : Int32) : Proc Unit := proc do
    setNRover h p
    setNPos h (n + zeroField)
  /-- §375. From row `n` upwards, whose top is `y` above the start of the line. The end is `rest` above the bottom of the row. -/
  up (h base p n y rest : Int32) : Proc Unit := proc do
    let tx ← takeFraction (x1 - x0) (← makeFraction y (y1 - y0))
    let tx := if abVsCd (x1 - x0) y (y1 - y0) tx < 0 then tx - 1 else tx
    addEdge p (8 * roundUnscaled (x0 + tx) + base) n
    let rest := rest - unity
    if rest < unity then finish h p n else up h base (← link p) (n + 1) (y + unity) rest
  /-- §376. The same from row `n` downwards. -/
  down (h base p n y rest : Int32) : Proc Unit := proc do
    let tx ← takeFraction (x1 - x0) (← makeFraction y (y1 - y0))
    let tx := if abVsCd (x1 - x0) y (y1 - y0) tx < 0 then tx + 1 else tx
    addEdge p (8 * roundUnscaled (x0 - tx) + base) n
    let rest := rest + unity
    if rest >= 0 then finish h p n else down h base (← knil p) (n - 1) (y + unity) rest

/-- §378–§384. Adds the edges for the steps in `move` to `curEdges`. They go from `(m0, n0)` to `(m1, n1)` in the coordinates of
an octant. -/
partial def moveToEdges (octant m0 n0 m1 n1 : Int32) : Proc Unit := proc do
  let isSwitched := octant > switchXAndY
  let x0 := if isSwitched then n0 else m0
  let x1 := if isSwitched then n1 else m1
  let y0 := if isSwitched then m0 else n0
  let y1 := if isSwitched then m1 else n1
  let goesLeft := !odd octant
  let goesDown := (octant - 1) &&& negateY != 0
  edgePrep (if goesLeft then -x1 else x0) (if goesLeft then -x0 else x1)
    (if goesDown then -y1 else y0) (if goesDown then -y0 else y1)
  let h ← curEdges.get
  let dx := if goesLeft then -8 else 8
  let row := if goesDown then -y0 - 1 else y0
  let weight ← curWt.get
  let data := 8 * ((if goesLeft then -x0 else x0) + (← mOffset h)) + zeroW + (if goesDown then weight else -weight)
  let p ← findRow h row
  if isSwitched then slow h dx goesDown (n1 - n0) 0 p row data else fast h dx goesDown (n1 - n0) 0 p row data
where
  finish (h p n : Int32) : Proc Unit := proc do
    setNPos h (n + zeroField)
    setNRover h p
  @[inline] nextRow (goesDown : Bool) (p : Pointer) : MfM Pointer := if goesDown then knil p else link p
  @[inline] nextNumber (goesDown : Bool) (n : Int32) : Int32 := if goesDown then n - 1 else n + 1
  /-- §381, §382. One edge for each step along the y axis. -/
  fast (h dx : Int32) (goesDown : Bool) (delta k p n data : Int32) : Proc Unit := proc do
    if k == delta then return ← finish h p n
    let data := data + dx * (← move.get k)
    addEdge p data n
    fast h dx goesDown delta (k + 1) (← nextRow goesDown p) (nextNumber goesDown n) data
  /-- §383, §384. As many edges in each column as `move` says. -/
  slow (h dx : Int32) (goesDown : Bool) (delta k p n data : Int32) : Proc Unit := proc do
    let mut p := p
    let mut n := n
    for _ in upTo 1 (← move.get k) do
      addEdge p data n
      p := ← nextRow goesDown p
      n := nextNumber goesDown n
    if k == delta then finish h p n else slow h dx goesDown delta (k + 1) p n (data + dx)

end Mf
