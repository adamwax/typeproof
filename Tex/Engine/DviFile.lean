import Tex.Engine.Files

/-!
# The DVI file (§583–§616)

Bytes stay in `dviBuf` for a while before they go to the file, so that a movement can still be changed to one that sets
`w`, `x`, `y` or `z` when it turns out to be needed again. Whatever is typeset is also added to the page model.
-/

namespace Tex.Engine

/-- §586. Commands of the DVI format, in which each byte below `set1` typesets the character with that code. -/
abbrev set1 : Int32 := 128
abbrev setRule : Int32 := 132
abbrev putRule : Int32 := 137
codes 139 bop eop push pop right1
abbrev down1 : Int32 := 157
codes 161 y0 y1
codes 166 z0 z1
abbrev fntNum0 : Int32 := 171
abbrev fnt1 : Int32 := 235
abbrev xxx1 : Int32 := 239
codes 242 xxx4 fntDef1
codes 247 pre post postPost
/-- §587 -/
abbrev idByte : Int32 := 2

/-! ## The buffer (§594–§601) -/

/-- §597. Moves the bytes from `a` to `b` of the buffer to the file. -/
private def writeDvi (a b : Int32) : Proc Unit := proc do
  let file := (← env).dviFile
  let mut bytes ← file.swap .empty
  for k in upTo a b do bytes := bytes.push (← dviBuf.get k).toUInt32.toUInt8
  file.set bytes

/-- §598. Empties the half of the buffer that is about to be filled again. -/
private def dviSwap : Proc Unit := proc do
  let size ← config (·.dviBufSize)
  let half ← halfBuf.get
  if (← dviLimit.get) == size then
    writeDvi 0 (half - 1)
    dviLimit.set half
    dviOffset.modify (· + size)
    dviPtr.set 0
  else
    writeDvi half (size - 1)
    dviLimit.set size
  dviGone.modify (· + half)

/-- §598. Outputs a byte. -/
@[inline] def dviOut (byte : Int32) : TexM Unit := do
  let k ← dviPtr.get
  dviBuf.set k byte
  dviPtr.set (k + 1)
  if k + 1 == (← dviLimit.get) then dviSwap

/-- §595. The number of the next byte, counting from the start of the file. -/
@[inline] def dviLocation : TexM Int32 := return (← dviOffset.get) + (← dviPtr.get)

/-- §599. Moves what is left in the buffer to the file. -/
def emptyDviBuf : Proc Unit := proc do
  let half ← halfBuf.get
  let used ← dviPtr.get
  if (← dviLimit.get) == half then writeDvi half ((← config (·.dviBufSize)) - 1)
  if used > 0 then writeDvi 0 (used - 1)

/-- §600. Outputs a number as four bytes in two's complement notation. -/
def dviFour (x : Int32) : Proc Unit := proc do
  dviOut (byte0 x)
  dviOut (byte1 x)
  dviOut (byte2 x)
  dviOut (byte3 x)

/-- §601. Outputs a `pop`, or takes back the `push` before byte `l` that it belongs to if nothing came after it. -/
def dviPop (l : Int32) : Proc Unit := proc do
  if l == (← dviLocation) && (← dviPtr.get) > 0 then dviPtr.decr else dviOut pop

/-- §617, §1368. Outputs the string being built, forgets it, and returns its bytes. -/
def dviCurrentString : TexM ByteArray := do
  let start ← strStart.get (← strPtr.get)
  let mut bytes := .empty
  for k in upTo start ((← poolPtr.get) - 1) do
    let c ← poolChar k
    dviOut c
    bytes := bytes.push c.toUInt32.toUInt8
  poolPtr.set start
  return bytes

/-! ## Fonts (§602, §603) -/

/-- §585. Outputs the command `o`, or its two-byte form if need be, and the number of font `f` in the DVI file. -/
def dviFontNumber (o f : Int32) : Proc Unit := proc do
  let k := f - 1
  if k < 256 then dviOut o
  else
    dviOut (o + 1)
    dviOut (k / 256)
  dviOut (k % 256)

/-- §602. Outputs the definition of font `f`. -/
def dviFontDef (f : Int32) : Proc Unit := proc do
  dviFontNumber fntDef1 f
  dviFour (← fontCheck.get f)
  dviFour (← fontSize.get f)
  dviFour (← fontDsize.get f)
  let area ← fontArea.get f
  let name ← fontName.get f
  dviOut (← length area)
  dviOut (← length name)
  for s in [area, name] do
    for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do dviOut (← poolChar k)

/-! ## Movements (§604–§616) -/

/-- §605. The number of the byte that holds the command of a movement node. -/
field location := right 2

/--
§608. The `info` of a movement node: either its command sets `y` or `z`, or it could be changed to set both, one or
neither of them. In horizontal movements `w` takes the place of `y`, and `x` that of `z`.
-/
codes 1 yHere zHere yzOK yOK zOK dFixed

/-- §611. What a search has come across; multiples of 6, so that they can be added to `info`. -/
abbrev noneSeen : Int32 := 0
abbrev ySeen : Int32 := 6
abbrev zSeen : Int32 := 12

/-- §612–§614. Adds `change` to the command of `p`, which then is as `setting` says; returns null if it is gone. -/
private def changeCommand (p : Pointer) (change setting : Int32) : Proc Pointer := proc do
  let l ← location p
  if l < (← dviGone.get) then return null
  let k := l - (← dviOffset.get)
  let size ← config (·.dviBufSize)
  dviBuf.modify (if k < 0 then k + size else k) (· + change)
  setInfo p setting
  return p

/-- §611, §612. Finds a movement by `w`, from `p` down the stack, that can be repeated by a command of one byte. -/
private partial def findHit (w : Scaled) (p : Pointer) (mstate : Int32) : Proc Pointer := proc do
  if p == null then return null
  let next ← link p
  let seen := mstate + (← info p)
  if (← width p) == w then
    if seen == noneSeen + yzOK || seen == noneSeen + yOK || seen == zSeen + yzOK || seen == zSeen + yOK then
      changeCommand p (y1 - down1) yHere
    else if seen == noneSeen + zOK || seen == ySeen + yzOK || seen == ySeen + zOK then
      changeCommand p (z1 - down1) zHere
    else if seen == noneSeen + yHere || seen == noneSeen + zHere || seen == ySeen + zHere || seen == zSeen + yHere then
      return p
    else findHit w next mstate
  else if seen == noneSeen + yHere then findHit w next ySeen
  else if seen == noneSeen + zHere then findHit w next zSeen
  else if seen == ySeen + zHere || seen == zSeen + yHere then return null
  else findHit w next mstate

/-- §609. Notes that the movements from `q` up to `p` can no longer use what `lost` allows, only what `kept` does. -/
private partial def restrict (q p lost kept : Int32) : Proc Unit := proc do
  if q != p then
    let setting ← info q
    if setting == yzOK then setInfo q kept
    else if setting == lost then setInfo q dFixed
    restrict (← link q) p lost kept

/-- §607, §609, §610. Outputs a movement by `w` in the direction that `o` gives, which is `down1` or `right1`. -/
def movement (w : Scaled) (o : Int32) : Proc Unit := proc do
  let q ← getNode movementNodeSize
  let top := if o == down1 then downPtr else rightPtr
  let next ← top.get
  setWidth q w
  setLocation q (← dviLocation)
  setLink q next
  top.set q
  let p ← findHit w next noneSeen
  if p != null then
    let setting ← info p
    setInfo q setting
    if setting == yHere then
      dviOut (o + y0 - down1)
      restrict next p yOK zOK
    else
      dviOut (o + z0 - down1)
      restrict next p zOK yOK
  else
    setInfo q yzOK
    let size := abs w
    if size >= 0x800000 then
      dviOut (o + 3)
      dviFour w
    else
      if size >= 0x8000 then
        dviOut (o + 2)
        dviOut (byte1 w)
        dviOut (byte2 w)
      else if size >= 0x80 then
        dviOut (o + 1)
        dviOut (byte2 w)
      else dviOut o
      dviOut (byte3 w)

/-- §615. Frees the movements from the top of a stack down to the first whose command comes before byte `l`. -/
private partial def pruneStack (top : Global) (l : Int32) : Proc Unit := proc do
  let p ← top.get
  if p != null && (← location p) >= l then
    top.set (← link p)
    freeNode p movementNodeSize
    pruneStack top l

/-- §615. Forgets the movements whose commands come at byte `l` or later. -/
def pruneMovements (l : Int32) : Proc Unit := proc do
  pruneStack downPtr l
  pruneStack rightPtr l

/-- §616. Makes sure that the DVI file is at `curH`. -/
@[inline] def synchH : TexM Unit := do
  let h ← curH.get
  let previous ← dviH.get
  if h != previous then
    movement (h - previous) right1
    dviH.set h

/-- §616. Makes sure that the DVI file is at `curV`. -/
@[inline] def synchV : TexM Unit := do
  let v ← curV.get
  let previous ← dviV.get
  if v != previous then
    movement (v - previous) down1
    dviV.set v

/-! ## Pages for the PDF writer

A DVI file has the magnification in its preamble, but the pages for the PDF writer are already magnified. -/

/-- One inch, which is how far the origin of a DVI page is from the left and the top edge of the paper. -/
abbrev pageOrigin : Scaled := 4736286

/-- Whether macros can set the origin of a page. In a DVI file and in XeTeX it's always the same. -/
def hasPdfOrigin : TexM Bool := do if ← isXeTeX.get then return false else isPdfOutput.get

/-- How far a horizontal position is from the left edge of the paper, before magnification. -/
@[inline] def onPaperH (h : Scaled) : TexM Tex.Scaled := return (h + (← paperH.get)).toInt
/-- How far a vertical position is from the top edge of the paper, before magnification. -/
@[inline] def onPaperV (v : Scaled) : TexM Tex.Scaled := return (v + (← paperV.get)).toInt

/-- A length after magnification. -/
def magnify (mag : Int32) (length : Tex.Scaled) : Tex.Scaled := (length * mag.toInt + 500) / 1000

/-- A horizontal or vertical position after magnification, which leaves `origin` where it is. -/
def magnifyPoint (mag : Int32) (origin position : Tex.Scaled) : Tex.Scaled := origin + magnify mag (position - origin)

def magnifyWord (mag : Int32) (word : Font.OpenType.Word) : Font.OpenType.Word :=
  let { glyphs, width, height, depth, .. } := word
  let magnify := magnify mag
  { word with
    glyphs := glyphs.map fun glyph => { glyph with x := magnify glyph.x, y := magnify glyph.y }
    width := magnify width, height := magnify height, depth := magnify depth }

/-- A mark after magnification, which leaves the point at `origin` on both axes where it is. -/
def magnifyMark (mag : Int32) (origin : Tex.Scaled) : Mark → Mark
  | .glyph font code x y => .glyph font code (place x) (place y)
  | .word font x y word => .word font (place x) (place y) (magnifyWord mag word)
  | .rule x y width height => .rule (place x) (place y) (magnify mag width) (magnify mag height)
  | .literal x y content => .literal (place x) (place y) content
  | .special x y content => .special (place x) (place y) content
  | .image object x y width height => .image object (place x) (place y) (magnify mag width) (magnify mag height)
  | .form object x y => .form object (place x) (place y)
  | .hiddenSpace x y => .hiddenSpace (place x) (place y)
  | mark@(.pageLiteral _) | mark@(.directLiteral _) | mark@(.hiddenSpaces _) | mark@(.source ..) =>
    mark
where
  place := magnifyPoint mag origin

/-- Adds a mark to the page being shipped out. -/
@[inline] def addMark (mark : Mark) : TexM Unit := do (← env).marks.modify (·.push mark)

/-- Says that the next thing on the page was read where what word `p` has was, unless that is clear. -/
def markSource (p : Pointer) : Proc Unit := proc do
  let place ← places.get p
  if place != (← nextPlace.get) || place >= (← lineLimit.get) then
    let byte := SourcePlace.byte place (← (← env).sources.get)
    lineLimit.set byte.lineLimit
    addMark (.source byte.file byte.line byte.column)
  nextPlace.set (if place == 0 then 0 else place + 1)

end Tex.Engine
