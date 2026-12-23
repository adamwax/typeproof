import Mf.Expressions

/-!
# Font metric data (§1087–§1115)

While Metafont runs, it only keeps the data for the TFM file in arrays. The file is written at the end of the job.
-/

namespace Mf

open Tex

/-! ## The dimensions of characters (§1098, §1099) -/

/-- §1098. A dimension of the current character, reduced if it is enormous. -/
private def checkedDimension (dimension : Quantity) : Proc Scaled := proc do
  let v ← dimension.get
  if abs v < fractionHalf then return v
  printErr "Enormous "
  printStr (← intNames.get dimension.number)
  print " has been reduced"
  help #["Font metric dimensions must be less than 2048pt."]
  putGetError
  return if v > 0 then fractionHalf - 1 else 1 - fractionHalf

/-- §1099. Keeps the dimensions of the current character, whose code is `c`. -/
def storeDimensions (c : Int32) : Proc Unit := proc do
  if c < (← bc.get) then bc.set c
  if c > (← ec.get) then ec.set c
  charExists.set c 1
  gfDx.set c (← charDx.get)
  gfDy.set c (← charDy.get)
  tfmWidth.set c (← checkedDimension charWd)
  tfmHeight.set c (← checkedDimension charHt)
  tfmDepth.set c (← checkedDimension charDp)
  tfmItalCorr.set c (← checkedDimension charIc)

/-! ## Character codes and tags (§1103–§1105) -/

/-- §1103. Reads a character code, which can be a number or a string. -/
private def getCode : Proc Int32 := proc do
  getXNext
  scanExpression
  let t ← curType.get
  let v ← curExp.get
  if t == knownType then
    let c := roundUnscaled v
    if c >= 0 && c < 256 then return c
  else if t == stringType then
    if (← length v) == 1 then return ← poolChar (← strStart.get v)
  expErr "Invalid code has been replaced by 0"
  help #["I was looking for a number between 0 and 255, or for a", "string of length 1. Didn't find it; will use 0 instead."]
  putGetFlushError 0
  return 0

/-- §1104. Gives the character `c` the tag `tag`, for which it can have no other tag. -/
private def setTag (c tag remainder : Int32) : Proc Unit := proc do
  let old ← charTag.get c
  if old == noTag then
    charTag.set c tag
    charRemainder.set c remainder
    if tag == ligTag then
      labelPtr.incr
      let k ← labelPtr.get
      labelLoc.set k remainder
      labelChar.set k c
  else
    -- §1105
    printErr "Character "
    if c > ' ' && c < 127 then printStr c
    else
      print "code "
      printInt c
    print " is already "
    print (if old == ligTag then "in a ligtable" else if old == listTag then "in a charlist" else "extensible")
    help #["It's not legal to label a character more than once.", "So I'll not change anything just now."]
    putGetError

/-! ## Ligatures and kerns (§1093, §1107–§1112)

A step of the ligature program has four bytes: how many steps to skip, the next character, the operation, and its operand. A `skipto`
whose label is not known yet has the distance to the one before it for the same label, and `skipTable` leads to the last one.
-/

/-- §1096. What `skipTable` and `bchLabel` say about a label that does not exist. -/
@[inline] def undefinedLabel : MfM Int32 := config (·.ligTableSize)

private def skipByte (k : Int32) : MfM Int32 := return byte0 (← ligKern.get k)

private def setSkipByte (k v : Int32) : Proc Unit := proc do
  let step ← ligKern.get k
  ligKern.set k (packBytes v (byte1 step) (byte2 step) (byte3 step))

/-- §1110. Makes step `k`, and all steps before it that skip to the same label, the last ones of their programs. -/
partial def cancelSkips (k : Int32) : Proc Unit := proc do
  let distance ← skipByte k
  setSkipByte k stopFlag
  if distance != 0 then cancelSkips (k - distance)

/-- §1110 -/
private def reportLongSkip (k : Int32) : Proc Unit := proc do
  printErr "Too far to skip"
  help #["At most 127 lig/kern steps can separate skipto1 from 1::."]
  error
  cancelSkips k

/-- §1110. Reads what comes after `skipto`. -/
private def skipTo : Proc Unit := proc do
  let c ← getCode
  let step := (← nl.get) - 1
  let undefined ← undefinedLabel
  let old ← skipTable.get c
  let isTooFar := step + 1 - old > 128
  if isTooFar then reportLongSkip old
  setSkipByte step (if isTooFar || old == undefined then 0 else step - old)
  skipTable.set c step

/-- §1111. Puts a label here: the character `c`, or 256 for the left boundary, or the local label `c` if there are two colons. -/
private partial def placeLabel (c : Int32) : Proc Unit := proc do
  let here ← nl.get
  if (← curCmd.get) == colonCmd then
    if c == 256 then bchLabel.set here else setTag c ligTag here
  else
    let undefined ← undefinedLabel
    let k ← skipTable.get c
    if k < undefined then
      skipTable.set c undefined
      resolve here k
where
  resolve (here k : Int32) : Proc Unit := proc do
    let distance ← skipByte k
    if here - k > 128 then reportLongSkip k
    else
      setSkipByte k (here - k - 1)
      if distance != 0 then resolve here (k - distance)

/-- §1112. The place of the kern `x` in the table `kern`, where it goes if it is new. -/
private partial def kernNumber (x : Scaled) : Proc Int32 := proc do search (← nk.get) 0
where
  search (count k : Int32) : Proc Int32 := proc do
    if k < count then
      if (← kern.get k) == x then return k else search count (k + 1)
    else
      if count == (← config (·.maxKerns)) then overflow "kern" count
      kern.set count x
      nk.set (count + 1)
      return count

/-- §1112. Reads the operation for the next character `c`, and makes a step of it. -/
private def compileStep (c : Int32) : Proc Int32 := proc do
  let op ← curMod.get
  if op < kernFlag then return packBytes 0 c op (← getCode)
  getXNext
  scanExpression
  if (← curType.get) != knownType then
    expErr "Improper kern"
    help #["The amount of kern should be a known numeric value.", "I'm zeroing this one. Proceed, with fingers crossed."]
    putGetFlushError 0
  let k ← kernNumber (← curExp.get)
  return packBytes 0 c (kernFlag + k / 256) (k % 256)

/-- §1107. Does `ligtable`. -/
private partial def ligTable (isStarted : Bool) : Proc Unit := proc do
  getXNext
  if (← curCmd.get) == skipToCmd && isStarted then return ← skipTo
  let isBoundary := (← curCmd.get) == bcharLabelCmd
  if isBoundary then curCmd.set colonCmd else backInput
  let c ← if isBoundary then pure 256 else getCode
  let cmd ← curCmd.get
  if cmd == colonCmd || cmd == doubleColonCmd then
    placeLabel c
    return ← ligTable isStarted
  let here ← nl.get
  if cmd == ligKernTokenCmd then ligKern.set here (← compileStep c)
  else
    printErr "Illegal ligtable step"
    help #["I was looking for `=:' or `kern' here."]
    backError
    ligKern.set here (packBytes (stopFlag + 1) 0 0 0)
  let size ← config (·.ligTableSize)
  if here == size then overflow "ligtable size" size
  nl.set (here + 1)
  if (← curCmd.get) == commaCmd then return ← ligTable (isStarted || cmd == ligKernTokenCmd)
  if (← skipByte here) < stopFlag then setSkipByte here stopFlag

/-! ## Other commands (§1106, §1113–§1115) -/

/-- §1106. Does `charlist`, after the character `c`. -/
private partial def charList (c : Int32) : Proc Unit := proc do
  if (← curCmd.get) == colonCmd then
    let next ← getCode
    setTag c listTag next
    charList next

/-- §1113. Does `extensible`. -/
private def extensible : Proc Unit := proc do
  let k ← ne.get
  if k == 256 then overflow "extensible" 256
  setTag (← getCode) extTag k
  expect colonCmd ":"
  let top ← getCode
  expect commaCmd ","
  let mid ← getCode
  expect commaCmd ","
  let bot ← getCode
  expect commaCmd ","
  exten.set k (packBytes top mid bot (← getCode))
  ne.set (k + 1)
where
  expect (cmd : Int32) (sign : String) : Proc Unit := proc do
    if (← curCmd.get) != cmd then
      missingErr sign
      help #["I'm processing `extensible c: t,m,b,r'."]
      backError

/-- §1114. Does `headerbyte`, for the bytes from `j` on. -/
private partial def headerBytes (j : Int32) : Proc Unit := proc do
  if j > headerSize then overflow "headerbyte" headerSize
  headerByte.set j (← getCode)
  if (← curCmd.get) == commaCmd then headerBytes (j + 1)

/-- §1115. Does `fontdimen`, for the parameters from `j` on. -/
private partial def fontDimensions (j : Int32) : Proc Unit := proc do
  let size ← config (·.maxFontDimen)
  if j > size then overflow "fontdimen" size
  let count ← np.get
  for k in upTo (count + 1) j do param.set k 0
  np.set (max count j)
  getXNext
  scanExpression
  if (← curType.get) != knownType then
    expErr "Improper font parameter"
    help #["I'm zeroing this one. Proceed, with fingers crossed."]
    putGetFlushError 0
  param.set j (← curExp.get)
  if (← curCmd.get) == commaCmd then fontDimensions (j + 1)

/-- §1106 -/
def doTfmCommand : Proc Unit := proc do
  let code ← curMod.get
  if code == charListCode then charList (← getCode)
  else if code == ligTableCode then ligTable false
  else if code == extensibleCode then extensible
  else
    getXNext
    scanExpression
    let location ← curExp.get
    if (← curType.get) != knownType || location < halfUnit then
      expErr "Improper location"
      help #["I was looking for a known, positive number.", "For safety's sake I'll ignore the present command."]
      putGetError
    else
      if (← curCmd.get) != colonCmd then
        missingErr ":"
        help #["A colon should follow a headerbyte or fontdimen location."]
        backError
      let j := roundUnscaled location
      if code == headerByteCode then headerBytes j else fontDimensions j

end Mf
