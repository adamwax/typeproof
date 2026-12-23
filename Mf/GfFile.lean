import Mf.Expressions

/-!
# The generic font file (§1142–§1182)

A GF file describes the pictures of characters with commands like those of a DVI file. It is kept in memory until the end of the job.
-/

namespace Mf

open Tex

/-! ## Commands (§1145, §1155–§1161) -/

/-- §1145 -/
abbrev paint0 : Int32 := 0
codes 64 paint1 paint2
codes 67 boc boc1 eoc skip0 skip1 skip2
abbrev newRow0 : Int32 := 74
abbrev maxNewRow : Int32 := 164
abbrev xxx1 : Int32 := 239
abbrev xxx3 : Int32 := 241
abbrev yyy : Int32 := 243
codes 245 charLoc charLoc0 pre post postPost
/-- §1144 -/
abbrev gfIdByte : Int32 := 131

/-- §1155 -/
@[inline] private def gfOut (byte : Int32) : MfM Unit := do (← env).gfFile.modify (·.push byte.toUInt32.toUInt8)

/-- §1152. How many bytes there are, for which `mf.web` writes `gf_offset+gf_ptr`. -/
private def gfSize : MfM Int32 := return Int32.ofNat (← (← env).gfFile.get).size

/-- §1157. Writes a number as four bytes in two's complement notation. -/
private def gfFour (x : Int32) : Proc Unit := proc do
  gfOut (byte0 x)
  gfOut (byte1 x)
  gfOut (byte2 x)
  gfOut (byte3 x)

/-- §1158 -/
private def gfTwo (x : Int32) : Proc Unit := proc do
  gfOut (byte2 x)
  gfOut (byte3 x)

/-- §1159. Changes the colour after `d` columns. -/
private def gfPaint (d : Int32) : Proc Unit := proc do
  if d < 64 then gfOut (paint0 + d)
  else if d < 256 then
    gfOut paint1
    gfOut d
  else
    gfOut paint2
    gfTwo d

/-- Writes the characters of a string. -/
private def gfCharacters (s : StrNumber) : Proc Unit := proc do
  for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do gfOut (← poolChar k)

/-- §1160. Writes a text for the programs that read the file: `before` and then the string `s`, which 0 stands for none of. -/
private def gfString (before : String) (s : StrNumber) : Proc Unit := proc do
  let bytes := before.toUTF8
  let size := Int32.ofNat bytes.size + (← if s == 0 then pure 0 else length s)
  if size <= 255 then
    gfOut xxx1
    gfOut size
  else
    gfOut xxx3
    gfOut (byte1 size)
    gfTwo size
  for byte in bytes do gfOut ⟨byte.toUInt32⟩
  if s != 0 then gfCharacters s

/-- §1161. Begins the character `code`, which comes after another one with the same code modulo 256 if `previous` is not -1. -/
private def gfBoc (code previous minM maxM minN maxN : Int32) : Proc Unit := proc do
  if minM < (← gfMinM.get) then gfMinM.set minM
  if maxN > (← gfMaxN.get) then gfMaxN.set maxN
  let fits (x : Int32) : Bool := x >= 0 && x < 256
  if previous == -1 && fits code && fits (maxM - minM) && fits maxM && fits (maxN - minN) && fits maxN then
    gfOut boc1
    for byte in [code, maxM - minM, maxM, maxN - minN, maxN] do gfOut byte
  else
    gfOut boc
    for number in [code, previous, minM, maxM, minN, maxN] do gfFour number

/-! ## Characters (§1163–§1174) -/

/-- Opens a file for output, whose name is that of the job with the extension `ext`. -/
def openOutput (what : String) (ext : StrNumber) : Proc StrNumber := proc do
  if (← jobName.get) == 0 then openLogFile
  packJobName ext
  openForOutput what ext

/-- §1163, §1164. Begins the file if there is none yet. The resolution is a part of its name. -/
private def checkGf : Proc Unit := proc do
  if (← outputFileName.get) != 0 then return
  let setting ← selector.get
  gfMinM.set 4096
  gfMaxM.set (-4096)
  gfMinN.set 4096
  gfMaxN.set (-4096)
  for k in upTo 0 255 do charPtr.set k (-1)
  let resolution ← hppp.get
  let ext ← if resolution <= 0 then pure gfExtension else do
    selector.set newString
    printChar '.'
    printInt (← makeScaled resolution 59429463)
    print "gf"
    let ext ← makeString
    selector.set setting
    pure ext
  outputFileName.set (← openOutput "file name for output" ext)
  gfOut pre
  gfOut gfIdByte
  selector.set newString
  print " METAFONT output "
  printInt (roundUnscaled (← year.get))
  printChar '.'
  printTwoDigits (roundUnscaled (← month.get))
  printChar '.'
  printTwoDigits (roundUnscaled (← day.get))
  printChar ':'
  let t := roundUnscaled (← time.get)
  printTwoDigits (t / 60)
  printTwoDigits (t % 60)
  selector.set setting
  gfOut (← curLength)
  let comment ← makeString
  gfCharacters comment
  flushString comment
  gfPrevPtr.set (← gfSize)

/-- §1166. Writes an offset that is not zero for the programs that read the file. -/
private def gfOffset (name : String) (offset : Int32) : Proc Unit := proc do
  if offset != 0 then
    gfString name 0
    gfOut yyy
    gfFour (offset * unity)

/-- A character that is being written: its code, the place of the one before it with the same code modulo 256, and by how much
its picture is moved. -/
private structure Shape where
  code : Int32
  previous : Int32
  xOff : Int32
  yOff : Int32

/-- §1172–§1174. Begins the row `n` of a character, whose first black column is `m`. The last row was `lastRow`, or 4096 if there was none. -/
private def startRow (shape : Shape) (m n lastRow : Int32) : Proc Unit := proc do
  let edges ← curEdges.get
  let first := (← mMin edges) - zeroField
  let white := m - first - (← mOffset edges)
  if lastRow == 4096 then
    gfBoc shape.code shape.previous (first + shape.xOff) ((← mMax edges) + shape.xOff - zeroField)
      ((← nMin edges) + shape.yOff - zeroField) (n + shape.yOff)
  else if lastRow > n + 1 then
    let skipped := lastRow - n - 1
    if skipped < 256 then
      gfOut skip1
      gfOut skipped
    else
      gfOut skip2
      gfTwo skipped
  else if white > maxNewRow then gfOut skip0
  else return ← gfOut (newRow0 + white)
  gfPaint white

/-- §1169. Writes the row `n`, whose edges are in the node `p`. Returns the last row with something black in it so far. -/
private partial def shipRow (shape : Shape) (p n lastRow : Int32) : Proc Int32 := proc do
  if (← unsorted p) > void then sortEdges p
  go (← sorted p) (-fractionOne) 0 0 (-fractionOne) false
where
  /-- `w` is the weight at the column `m`, and `next` the weight after it as far as the edges before `q` tell. The column
  `lastM` is where the colour changed last, to black if `isBlack`. -/
  go (q m w next lastM : Int32) (isBlack : Bool) : Proc Int32 := proc do
    let isEnd := q == (← sentinel)
    let edge ← if isEnd then pure 0 else info q
    let column := if isEnd then fractionOne else edge / 8
    let next := if isEnd then next else next + edge % 8 - zeroW
    let isChange := column != m && (w > 0) != isBlack
    if isChange then
      if lastM == -fractionOne then startRow shape m n lastRow else gfPaint (m - lastM)
    let lastM := if isChange then m else lastM
    if !isEnd then return ← go (← link q) column next next lastM (isBlack != isChange)
    if next != 0 then printNl "(There's unbounded black in character shipped out!)"
    let right := lastM - (← mOffset (← curEdges.get)) + shape.xOff
    if right > (← gfMaxM.get) then gfMaxM.set right
    return if lastM == -fractionOne then lastRow else n

/-- §1167, §1168. Writes the picture `curEdges`. -/
private partial def shipPicture (shape : Shape) : Proc Unit := proc do
  let edges ← curEdges.get
  let last ← rows edges (← knil edges) ((← nMax edges) - zeroField) 4096
  if last == 4096 then
    gfBoc shape.code shape.previous 0 0 0 0
    if (← gfMaxM.get) < 0 then gfMaxM.set 0
    if (← gfMinN.get) > 0 then gfMinN.set 0
  else if last + shape.yOff < (← gfMinN.get) then gfMinN.set (last + shape.yOff)
where
  rows (edges p n lastRow : Int32) : Proc Int32 := proc do
    if p == edges then return lastRow
    let lastRow ← shipRow shape p n lastRow
    rows edges (← knil p) (n - 1) lastRow

/-- §1165. Writes the picture `curEdges` as the character `c`. -/
def shipOut (c : Int32) : Proc Unit := proc do
  checkGf
  let extension := roundUnscaled (← charExt.get)
  let xOff := roundUnscaled (← xOffset.get)
  let yOff := roundUnscaled (← yOffset.get)
  if (← termOffset.get) > (← config (·.maxPrintLine)) - 9 then printLn
  else if (← termOffset.get) > 0 || (← fileOffset.get) > 0 then printChar ' '
  printChar '['
  printInt c
  if extension != 0 then
    printChar '.'
    printInt extension
  updateTerminal
  let shape := { code := 256 * extension + c, previous := ← charPtr.get c, xOff, yOff }
  charPtr.set c (← gfPrevPtr.get)
  if (← proofing.get) > 0 then
    gfOffset "xoffset" xOff
    gfOffset "yoffset" yOff
  shipPicture shape
  gfOut eoc
  gfPrevPtr.set (← gfSize)
  totalChars.incr
  printChar ']'
  updateTerminal
  if (← tracingOutput.get) > 0 then printEdges " (just shipped out)" true xOff yOff

/-! ## Other commands (§1175–§1179) -/

/-- §1177. Does `special` and `numspecial`. -/
def doSpecial : Proc Unit := proc do
  let t ← curMod.get
  getXNext
  scanExpression
  if (← proofing.get) >= 0 then
    if (← curType.get) != t then
      expErr "Unsuitable expression"
      help #["The expression shown above has the wrong type to be output."]
      putGetError
    else
      checkGf
      let v ← curExp.get
      if t == stringType then
        if v != 0 then gfString "" v
      else
        gfOut yyy
        gfFour v
  flushCurExp 0

/-- §1179. Writes a title. -/
def shipTitle (s : StrNumber) : Proc Unit := proc do
  checkGf
  gfString "title " s

/-! ## The postamble (§1182) -/

/-- §1182. Finishes the file. -/
def finishGfFile : Proc Unit := proc do
  gfOut post
  gfFour (← gfPrevPtr.get)
  let start := (← gfSize) - 5
  let size ← designSize.get
  gfFour (size * 16)
  for k in upTo 1 4 do gfOut (← headerByte.get k)
  for number in [← hppp.get, ← vppp.get, ← gfMinM.get, ← gfMaxM.get, ← gfMinN.get, ← gfMaxN.get] do gfFour number
  let bound ← maxTfmDimen.get
  for k in upTo 0 255 do
    if (← charExists.get k) != 0 then
      let dx ← gfDx.get k
      let dy ← gfDy.get k
      let columns := dx / unity
      if dy == 0 && columns >= 0 && columns < 256 && dx == columns * unity then
        gfOut charLoc0
        gfOut k
        gfOut columns
      else
        gfOut charLoc
        gfOut k
        gfFour dx
        gfFour dy
      let width ← value (← tfmWidth.get k)
      gfFour (← if width > bound then pure 0xFFFFFF else if width < -bound then pure (-0xFFFFFF) else makeScaled (width * 16) size)
      gfFour (← charPtr.get k)
  gfOut postPost
  gfFour start
  gfOut gfIdByte
  for _ in upTo 1 (4 + (4 - (← gfSize) % 4) % 4) do gfOut 223
  let name ← outputFileName.get
  discard (writeBytes (decode (← stringBytes name)) (← (← env).gfFile.get))
  printNl "Output written on "
  slowPrint name
  print " ("
  let count ← totalChars.get
  printInt count
  print " character"
  if count != 1 then printChar 's'
  print ", "
  printInt (← gfSize)
  print " bytes)."

end Mf
