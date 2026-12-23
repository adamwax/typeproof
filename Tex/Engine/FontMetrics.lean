import Tex.Engine.Nest

/-!
# Font metrics (§545, §554–§559, §581)

In what follows `f` is a font, `i` the information word of one of its characters, `hd` the `heightDepth` of such a word,
and `j` an instruction of the font's ligature and kerning program. Both kinds of word are packed as by `packBytes`.
-/

namespace Tex.Engine

/-- §554. The information word of character `c`, which must lie between `fontBc` and `fontEc`. -/
@[inline] def charInfo (f c : Int32) : TexM Int32 := do fontInfo.get ((← charBase.get f) + c)
@[inline] def charExists (i : Int32) : Bool := byte0 i != 0
@[inline] def charWidth (f i : Int32) : TexM Scaled := do fontInfo.get ((← widthBase.get f) + byte0 i)
@[inline] def charItalic (f i : Int32) : TexM Scaled := do fontInfo.get ((← italicBase.get f) + byte2 i / 4)
@[inline] def heightDepth (i : Int32) : Int32 := byte1 i
@[inline] def charHeight (f hd : Int32) : TexM Scaled := do fontInfo.get ((← heightBase.get f) + hd / 16)
@[inline] def charDepth (f hd : Int32) : TexM Scaled := do fontInfo.get ((← depthBase.get f) + hd % 16)
@[inline] def charTag (i : Int32) : Int32 := byte2 i % 4

/-- §545. A `skipByte` of at least this ends the program. -/
abbrev stopFlag : Int32 := 128
/-- §545. An `opByte` of at least this makes a kern. -/
abbrev kernFlag : Int32 := 128
@[inline] def skipByte (j : Int32) : Int32 := byte0 j
@[inline] def nextChar (j : Int32) : Int32 := byte1 j
@[inline] def opByte (j : Int32) : Int32 := byte2 j
@[inline] def remByte (j : Int32) : Int32 := byte3 j

/-- §557 -/
abbrev kernBaseOffset : Int32 := 256 * 128
@[inline] def charKern (f j : Int32) : TexM Scaled := do
  fontInfo.get ((← kernBase.get f) + 256 * opByte j + remByte j)
/-- §557. Where the program of a character with tag `ligTag` starts. -/
@[inline] def ligKernStart (f i : Int32) : TexM Int32 := return (← ligKernBase.get f) + remByte i
/-- §557. Where the program goes on after a first instruction whose `skipByte` is above `stopFlag`. -/
@[inline] def ligKernRestart (f j : Int32) : TexM Int32 :=
  return (← ligKernBase.get f) + 256 * opByte j + remByte j + 32768 - kernBaseOffset

/-- §741, §752. Where the ligature and kerning program starts for the character of font `f` with information `i`. -/
def ligKernProgram (f i : Int32) : Proc Int32 := proc do
  let a ← ligKernStart f i
  let j ← fontInfo.get a
  if skipByte j > stopFlag then ligKernRestart f j else return a

/-- §741. The kern that font `f` has for the characters `l` and `r`, or 0. -/
partial def kernBetween (f l r : Int32) : Proc Scaled := proc do
  let i ← charInfo f l
  if charTag i == ligTag then search (← ligKernProgram f i) else return 0
where
  /-- §741. Looks for the kern in the program from the instruction at `a` on. -/
  search (a : Int32) : Proc Scaled := proc do
    let j ← fontInfo.get a
    if nextChar j == r then
      if opByte j >= kernFlag && skipByte j <= stopFlag then charKern f j else return 0
    else if skipByte j >= stopFlag then return 0
    else search (a + skipByte j + 1)

/-- §558. A parameter of the font, by its number in `\fontdimen`. -/
@[inline] def fontParam (code f : Int32) : TexM Scaled := do fontInfo.get ((← paramBase.get f) + code)
@[inline] def slant (f : Int32) : TexM Scaled := fontParam slantCode f
@[inline] def space (f : Int32) : TexM Scaled := fontParam spaceCode f
@[inline] def spaceStretch (f : Int32) : TexM Scaled := fontParam spaceStretchCode f
@[inline] def spaceShrink (f : Int32) : TexM Scaled := fontParam spaceShrinkCode f
@[inline] def xHeight (f : Int32) : TexM Scaled := fontParam xHeightCode f
@[inline] def quad (f : Int32) : TexM Scaled := fontParam quadCode f
@[inline] def extraSpace (f : Int32) : TexM Scaled := fontParam extraSpaceCode f

/-- The character that node `p` is, itself or as a ligature, or null if it is something else. -/
@[inline] def characterOf (p : Pointer) : TexM Pointer := do
  if ← isCharNode p then return p
  return if (← type p) == ligatureNode then ligChar p else null

/-- §581. Reports a character that a font does not have. If `\tracinglostchars` is above 1, extended mode also does this
on the terminal, and if it is above 2, this is an error. `place` is where a character for a TeX font was read. The author hears about
it at the end then, because the pages do not show that something is missing. -/
def charWarning (f c : Int32) (place : SourcePlace := 0) (isMath : Bool := false) : Proc Unit := proc do
  let level ← tracingLostChars.get
  if level <= 0 then return
  if place != 0 && f != nullFont && level <= 2 then (← env).lostLetters.modify (·.insert { font := f, char := c, place, isMath })
  let online ← tracingOnline.get
  if (← eTeXMode.get) && level > 1 then tracingOnline.set 1
  if level > 2 then printErr "Missing character: There is no "
  else
    beginDiagnostic
    printNl "Missing character: There is no "
  printCharacter c
  if ← isOpenType f then
    let digits := (Nat.toDigits 16 c.toNatClampNeg).map Char.toUpper
    print s!" (U+{String.ofList (List.replicate (4 - digits.length) '0' ++ digits)})"
  else if level > 2 || (← isXeTeX.get) then
    print " ("
    printHex c
    print ")"
  print " in font "
  slowPrint (← fontName.get f)
  if level > 2 then
    tracingOnline.set online
    help #[]
    error
  else
    printChar '!'
    endDiagnostic false
    tracingOnline.set online

end Tex.Engine
