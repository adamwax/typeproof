import Mf.FontMetrics
import Mf.GfFile

/-!
# The TFM file (§1116–§1141, §1206, §1207)

A TFM file can have 256 different widths, 16 heights, 16 depths and 64 italic corrections. If there are more, some of them are changed as
little as possible.
-/

namespace Mf

open Tex

/-! ## Reducing how many values there are (§1116–§1123)

The current list goes from `tempHead` to `infVal`, with increasing values.
-/

/-- §1117. The place of `v` in the current list, where it goes if it is new. -/
private partial def sortIn (v : Scaled) : Proc Pointer := proc do go (← tempHead)
where
  go (p : Pointer) : Proc Pointer := proc do
    let q ← link p
    let w ← value q
    if v > w then return ← go q
    if v == w then return q
    let r ← getNode valueNodeSize
    setValue r v
    setLink r q
    setLink p r
    return r

/-- §1118. How many intervals of the width `d` cover the current list. Sets `perturbation` to the next width that makes a difference. -/
private partial def minCover (d : Scaled) : Proc Int32 := proc do
  perturbation.set elGordo
  go (← link (← tempHead)) 0
where
  go (p count : Int32) : Proc Int32 := proc do
    if p == infVal then return count
    let least ← value p
    let next ← firstAbove (least + d) p
    let distance := (← value next) - least
    if distance < (← perturbation.get) then perturbation.set distance
    go next (count + 1)
  firstAbove (limit p : Int32) : Proc Pointer := proc do
    let next ← link p
    if (← value next) > limit then return next else firstAbove limit next

/-- §1120. The smallest width for which `count` intervals cover the current list. -/
private partial def coverWidth (count : Int32) : Proc Scaled := proc do
  let tooMany := (← minCover 0) - count
  excess.set tooMany
  if tooMany <= 0 then return 0 else narrow (← estimate)
where
  estimate : Proc Scaled := proc do
    let d ← perturbation.get
    if (← minCover (d + d)) <= count then return d else estimate
  narrow (d : Scaled) : Proc Scaled := proc do
    if (← minCover d) > count then narrow (← perturbation.get) else return d

/-- §1121, §1122. Reduces the current list to at most `count` values, and returns how many there are. The `info` of each node becomes the
number of its value, and `perturbation` the greatest change of a value. -/
private partial def skimp (count : Int32) : Proc Int32 := proc do
  let d ← coverWidth count
  perturbation.set 0
  let head ← tempHead
  go d head (← link head) 0
where
  go (d q p count : Int32) : Proc Int32 := proc do
    if p == infVal then return count
    let count := count + 1
    let least ← value p
    setInfo p count
    let last ← interval d least p count
    if last != p then
      let greatest ← value last
      let v := least + half (greatest - least)
      if greatest - v > (← perturbation.get) then perturbation.set (greatest - v)
      setValues v p last
      setLink q last
    let d := if (← excess.get) <= 0 then 0 else d
    go d last (← link last) count
  /-- The last node after `p` that is in the same interval. -/
  interval (d least p count : Int32) : Proc Pointer := proc do
    let next ← link p
    if (← value next) > least + d then return p
    setInfo next count
    excess.decr
    interval (if (← excess.get) == 0 then 0 else d) least next count
  setValues (v p last : Int32) : Proc Unit := proc do
    setValue p v
    if p != last then setValues v (← link p) last

/-- One of the four tables of dimensions: how many there are, with the first, which is 0, and the list of the others. -/
private structure Dimensions where
  count : Int32
  list : Pointer

/-- §1124, §1126. Collects a dimension of all characters from `table`, where the value gives way to its node in the list. -/
private def collect (table : Table) (dimension : Quantity) (limit : Int32) : MfM Dimensions := do
  let head ← tempHead
  setLink head infVal
  for k in upTo (← bc.get) (← ec.get) do
    if (← charExists.get k) != 0 then
      let v ← table.get k
      table.set k (← if v == 0 && dimension.number != charWd.number then pure zeroVal else sortIn v)
  let count := (← skimp limit) + 1
  let list ← link head
  let change ← perturbation.get
  if change >= 4096 then
    -- §1123
    printNl "(some "
    printStr (← intNames.get dimension.number)
    print " values had to be adjusted by as much as "
    printScaled change
    print "pt)"
  return { count, list }

/-! ## The header (§1128–§1132) -/

/-- §1128. Makes sure that the design size is possible, and puts it into the header unless the user has set these bytes. -/
private def fixDesignSize : Proc Unit := proc do
  let given ← designSize.get
  let isLegal := given >= unity && given < fractionHalf
  if !isLegal && given != 0 then printNl "(illegal design size has been changed to 128pt)"
  let d := if isLegal then given else 128 * unity
  designSize.set d
  if (← isUnset 5 8) then
    headerByte.set 5 (d / 0x100000)
    headerByte.set 6 (d / 4096 % 256)
    headerByte.set 7 (d / 16 % 256)
    headerByte.set 8 (d % 16 * 16)
  maxTfmDimen.set (min (16 * d - 1 - d / 0x200000) (fractionHalf - 1))
where
  isUnset (first last : Int32) : Proc Bool := proc do
    let mut isUnset := true
    for k in upTo first last do
      if (← headerByte.get k) >= 0 then isUnset := false
    return isUnset

/-- §1129. A dimension in relation to the design size, after it has been reduced if it is too large. -/
private def dimenOut (x : Scaled) : Proc Int32 := proc do
  let bound ← maxTfmDimen.get
  if abs x > bound then tfmChanged.incr
  makeScaled (max (-bound) (min bound x) * 16) (← designSize.get)

/-- §1131, §1132. Computes a check sum of the widths, unless the user has set one. -/
private def fixCheckSum : Proc Unit := proc do
  if (← headerByte.get 1) < 0 && (← headerByte.get 2) < 0 && (← headerByte.get 3) < 0 && (← headerByte.get 4) < 0 then
    let first ← bc.get
    let last ← ec.get
    let mut b1 := first
    let mut b2 := last
    let mut b3 := first
    let mut b4 := last
    tfmChanged.set 0
    for k in upTo first last do
      if (← charExists.get k) != 0 then
        let x := (← dimenOut (← value (← tfmWidth.get k))) + (k + 4) * 0x400000
        b1 := (b1 + b1 + x) % 255
        b2 := (b2 + b2 + x) % 253
        b3 := (b3 + b3 + x) % 251
        b4 := (b4 + b4 + x) % 247
    headerByte.set 1 b1
    headerByte.set 2 b2
    headerByte.set 3 b3
    headerByte.set 4 b4
  else
    for k in upTo 1 4 do
      if (← headerByte.get k) < 0 then headerByte.set k 0

/-! ## Writing the file (§1133–§1141) -/

/-- §1133 -/
private def tfmOut (byte : Int32) : MfM Unit := do (← env).tfmFile.modify (·.push byte.toUInt32.toUInt8)

/-- §1133 -/
private def tfmTwo (x : Int32) : Proc Unit := proc do
  tfmOut (byte2 x)
  tfmOut (byte3 x)

/-- §1133. Writes a number as four bytes in two's complement notation. -/
private def tfmFour (x : Int32) : Proc Unit := proc do
  tfmTwo (x.toUInt32 >>> 16).toInt32
  tfmTwo x

/-- §1137. The words before the first step of the ligature program: how many, and whether the only one tells the right boundary character
`bchar`, which is -1 if there is none. The others lead to steps whose number does not fit into a byte. -/
private structure Prologue where
  bchar : Int32
  count : Int32
  isBoundaryOnly : Bool

/-- §1137, §1138. Puts the first steps of the characters into `charRemainder`, with room for the words before the program, and adds a step
that leads to the program for the left boundary. -/
private partial def prologue : MfM Prologue := do
  let boundary := roundUnscaled (← boundaryChar.get)
  let hasBoundary := boundary >= 0 && boundary <= 255
  let bchar := if hasBoundary then boundary else -1
  let count := if hasBoundary then 1 else 0
  let labels ← labelPtr.get
  let isDirect := (← labelLoc.get labels) + count <= 255
  let (k, count) ← if isDirect then pure (labels, count) else redirect labels 0
  if count > 0 then
    for k in upTo 1 k do charRemainder.modify (← labelChar.get k) (· + count)
  let left ← bchLabel.get
  if left < (← undefinedLabel) then
    let here ← nl.get
    let target := left + count
    ligKern.set here (packBytes 255 0 (target / 256) (target % 256))
    nl.set (here + 1)
  return { bchar, count, isBoundaryOnly := hasBoundary && isDirect }
where
  /-- Gives a word to the labels from `k` down, until the others are near enough. -/
  redirect (k count : Int32) : MfM (Int32 × Int32) := do
    let place ← labelLoc.get k
    let next ← leadTo count place k
    let count := count + 1
    if count + (← labelLoc.get next) < 256 then return (next, count) else redirect next count
  /-- Leads the label `k`, and those before it at the same `place`, to a word. Returns the label before them. -/
  leadTo (word place k : Int32) : Proc Int32 := proc do
    charRemainder.set (← labelChar.get k) word
    if (← labelLoc.get (k - 1)) == place then leadTo word place (k - 1) else return k - 1

/-- §1139. Writes the ligature program and the kerns. -/
private partial def writeLigKern (start : Prologue) : Proc Unit := proc do
  let undefined ← undefinedLabel
  for k in upTo 0 255 do
    let step ← skipTable.get k
    if step < undefined then
      printNl "(local label "
      printInt k
      print ":: was missing)"
      cancelSkips step
  if start.isBoundaryOnly then
    tfmOut 255
    tfmOut start.bchar
    tfmTwo 0
  else redirections (← labelPtr.get) start.count
  for k in upTo 0 ((← nl.get) - 1) do tfmFour (← ligKern.get k)
  for k in upTo 0 ((← nk.get) - 1) do tfmFour (← dimenOut (← kern.get k))
where
  redirections (label count : Int32) : Proc Unit := proc do
    if count > 0 then
      let place ← labelLoc.get label
      tfmOut (if start.bchar < 0 then 254 else 255)
      tfmOut (max start.bchar 0)
      tfmTwo (place + start.count)
      redirections (← labelBelow place label) (count - 1)
  labelBelow (place label : Int32) : Proc Int32 := proc do
    if (← labelLoc.get (label - 1)) < place then return label - 1 else labelBelow place (label - 1)

/-- §1136. Writes the values of a table of dimensions. -/
private partial def writeDimensions (dimensions : Dimensions) : Proc Unit := proc do
  tfmFour 0
  go dimensions.list
where
  go (p : Pointer) : Proc Unit := proc do
    if p != infVal then
      tfmFour (← dimenOut (← value p))
      go (← link p)

/-- §1140. Writes the font parameters, of which the first is not in relation to the design size. -/
private def writeParameters : Proc Unit := proc do
  for k in upTo 1 (← np.get) do
    let v ← param.get k
    if k != 1 then tfmFour (← dimenOut v)
    else if abs v < fractionHalf then tfmFour (v * 16)
    else
      tfmChanged.incr
      tfmFour (if v > 0 then elGordo else -elGordo)
  let changed ← tfmChanged.get
  if changed > 0 then
    if changed == 1 then printNl "(a font metric dimension"
    else
      printNl "("
      printInt changed
      print " font metric dimensions"
    print " had to be decreased)"

/-- §1135. The number of the last header byte that has been set. -/
private partial def lastHeaderByte (k : Int32) : Proc Int32 := proc do
  if (← headerByte.get k) < 0 then lastHeaderByte (k - 1) else return k

/-- §1134–§1136. Writes the file. -/
private def finishTfmFile (widths heights depths italics : Dimensions) : Proc Unit := proc do
  let nameString ← openOutput "file name for font metrics" tfmExtension
  let headerWords := ((← lastHeaderByte headerSize) + 3) / 4
  if (← bc.get) > (← ec.get) then bc.set 1
  let first ← bc.get
  let last ← ec.get
  let start ← prologue
  let steps := (← nl.get) + start.count
  let kerns ← nk.get
  let recipes ← ne.get
  let parameters ← np.get
  tfmTwo (6 + headerWords + (last - first + 1) + widths.count + heights.count + depths.count + italics.count + steps + kerns
    + recipes + parameters)
  for size in [headerWords, first, last, widths.count, heights.count, depths.count, italics.count, steps, kerns, recipes,
      parameters] do tfmTwo size
  for k in upTo 1 (4 * headerWords) do
    if (← headerByte.get k) < 0 then headerByte.set k 0
    tfmOut (← headerByte.get k)
  for k in upTo first last do
    if (← charExists.get k) == 0 then tfmFour 0
    else
      tfmOut (← info (← tfmWidth.get k))
      tfmOut ((← info (← tfmHeight.get k)) * 16 + (← info (← tfmDepth.get k)))
      tfmOut ((← info (← tfmItalCorr.get k)) * 4 + (← charTag.get k))
      tfmOut (← charRemainder.get k)
  tfmChanged.set 0
  for dimensions in [widths, heights, depths, italics] do writeDimensions dimensions
  writeLigKern start
  for k in upTo 0 (recipes - 1) do tfmFour (← exten.get k)
  writeParameters
  if (← tracingStats.get) > 0 then
    -- §1141
    let isLeftLabel := (← bchLabel.get) < (← undefinedLabel)
    let config ← config id
    wlogLn " "
    wlogLn (s!"(You used {widths.count}w,{heights.count}h,{depths.count}d,{italics.count}i,"
      ++ s!"{(← nl.get) - (if isLeftLabel then 1 else 0)}l,{kerns}k,{recipes}e,{parameters}p metric file positions")
    wlogLn s!"  out of 256w,16h,16d,64i,{config.ligTableSize}l,{config.maxKerns}k,256e,{config.maxFontDimen}p)"
  discard (writeBytes (decode (← stringBytes nameString)) (← (← env).tfmFile.get))
  printNl "Font metrics written on "
  slowPrint nameString
  printChar '.'

/-- §1207. Makes the lower part of the memory one free node. Nothing in it is needed any more. -/
private def releaseMemory : Proc Unit := proc do
  let p := loMemStatMax + 1
  let last := (← hiMemMin.get) - 1
  rover.set p
  loMemMax.set last
  setLink p emptyFlag
  setNodeSize p (last - p)
  setLlink p p
  setRlink p p
  setLink last null
  setInfo last null

/-- §1206. Finishes the TFM file if `fontmaking` is positive, and the GF file if there is one. -/
def finishFiles : Proc Unit := proc do
  let hasPictures := (← gfPrevPtr.get) > 0
  if hasPictures || (← fontMaking.get) > 0 then
    releaseMemory
    let widths ← collect tfmWidth charWd 255
    fixDesignSize
    fixCheckSum
    if (← fontMaking.get) > 0 then
      let heights ← collect tfmHeight charHt 15
      let depths ← collect tfmDepth charDp 15
      let italics ← collect tfmItalCorr charIc 63
      fontMaking.set 0
      finishTfmFile widths heights depths italics
    if hasPictures then finishGfFile

end Mf
