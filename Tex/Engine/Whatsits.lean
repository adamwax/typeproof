import Tex.Engine.DviFile
import Tex.Engine.Expand
import Tex.PdfTeX.System

/-!
# Carrying out whatsits (§1341, §1366–§1374)

This is what `\openout`, `\write`, `\closeout` and `\special` do when their node is shipped out, or right away after
`\immediate`.
-/

namespace Tex.Engine

/-- §1341. The token list and the stream of a whatsit node; the stream is 16 or 17 if there is none by that number. -/
field writeTokens := right 1
field writeStream := left 1
/-- §1341. The parts of the file name in an `openNode`. -/
field openName := right 1
field openArea := left 2
field openExt := right 2

/-- §1372 -/
private partial def skipToEndWrite : Proc Unit := proc do
  getToken
  if (← curTok.get) != endWriteToken then skipToEndWrite

/-- §1371, §1372. Expands the tokens of the `\write` at `p`, and leaves the result in `defRef`. -/
private def expandWrite (p : Pointer) : Proc Unit := proc do
  let q ← getAvail
  setInfo q (rightBraceToken + '}')
  let r ← getAvail
  setLink q r
  setInfo r endWriteToken
  insList q
  beginTokenList (← writeTokens p) writeText
  let q ← getAvail
  setInfo q (leftBraceToken + '{')
  insList q
  let oldMode ← mode.get
  mode.set 0
  curCs.set (← writeLoc.get)
  discard (scanToks false true)
  mode.set oldMode
  getToken
  if (← curTok.get) != endWriteToken then
    printErr "Unbalanced write command"
    help #["On this page there's a \\write with fewer real {'s than }'s.", "I can't handle that very well; good luck."]
    error
    skipToEndWrite
  endTokenList

/-- The characters that the tokens of the whatsit `p` expand to now. -/
def expandedText (p : Pointer) : TexM ByteArray := do
  expandWrite p
  let list ← defRef.get
  let text ← textOf list
  flushList list
  return text

/-- The text of the `\special` at `p`. -/
def specialText (p : Pointer) : TexM ByteArray := do
  if (← writeStream p) != null then expandedText p else textOf (← writeTokens p)

/-- Whether pdfTeX says nothing about a `\special` in a PDF. Those that start with `src:` are for viewers of DVI files. -/
private def isKnownSpecial (content : ByteArray) : Bool :=
  content.isEmpty || ["pdf:", "PDF:", "src:", "SRC:"].any (content.extract 0 4 == ·.toUTF8)

/-- §1368. Outputs the `\special` at `p`. pdfTeX expands it first if it is a `\special shipout`, and says so if a PDF has
no use for it, with at most 65 of its bytes. -/
def specialOut (p : Pointer) : Proc Unit := proc do
  let isLate := (← writeStream p) != null
  if isLate then expandWrite p
  let list ← if isLate then defRef.get else writeTokens p
  synchH
  synchV
  let setting ← selector.get
  selector.set newString
  showTokenList (← link list) null ((← poolSize) - (← poolPtr.get))
  selector.set setting
  strRoom 1
  let size ← curLength
  if size < 256 then
    dviOut xxx1
    dviOut size
  else
    dviOut xxx4
    dviFour size
  let content ← dviCurrentString
  if ← marksSources.get then markSource (p + 1)
  addMark (.special (← onPaperH (← dviH.get)) (← onPaperV (← dviV.get)) content)
  if (← isPdfOutput.get) && !isKnownSpecial content then
    printNl "Non-PDF special ignored!"
    printNl "<special> "
    for byte in content.extract 0 65 do printCharacter ⟨byte.toUInt32⟩
    if content.size > 65 then print "..."
    printLn
  if isLate then flushList list

/-- Notes where the `\write` at `p` was read, for what it is about to add to the file of stream `j`. A line in the file with
these notes has the name of that file, its size so far, and the file, the line and the byte in it where the command ends. -/
private def noteWrite (p : Pointer) (j : Int32) : Proc Unit := proc do
  let { name, bytes, .. } := (← (← env).writeFile.get)[j.toNatClampNeg]!
  let place ← places.get (p + 1)
  if place == 0 then return
  let sources ← (← env).sources.get
  let { file, line, column, .. } := SourcePlace.byte place sources
  (← env).originsFile.modify (· ++ s!"{name}\t{bytes.size}\t{sources[file]!.path}\t{line}\t{column}\n".toUTF8)

/-- Gives the tokens from `p` on a place, unless the author wrote them. -/
private partial def fillPlaces (p : Pointer) (place : SourcePlace) : Proc Unit := proc do
  if p == null then return
  let own ← places.get p
  if own < 0 then notePackagePlace place own
  if own <= 0 then places.set p place
  fillPlaces (← link p) place

/-- §1370. Writes the tokens of the `\write` at `p`, to the terminal if its stream is not open. -/
def writeOut (p : Pointer) : Proc Unit := proc do
  let j ← writeStream p
  if j == systemStream then return ← runSystem (← expandedText p)
  expandWrite p
  let setting ← selector.get
  if (← writeOpen.get j) != 0 then
    if ← marksSources.get then noteWrite p j
    selector.set j
  else
    if j == 17 && setting == termAndLog then selector.set logOnly
    printNl ""
  let text ← defRef.get
  if ← marksSources.get then
    fillPlaces text (← places.get (p + 1))
    keepsOrigins.set true
  tokenShow text
  keepsOrigins.set false
  printLn
  flushList text
  selector.set setting

/-- §1373, §1374. Does what the whatsit node `p` stands for; inside leaders, only `\special` does anything. -/
def outWhat (p : Pointer) : Proc Unit := proc do
  let kind ← subtype p
  if kind == openNode || kind == writeNode || kind == closeNode then
    if !(← doingLeaders.get) then
      if kind == writeNode then writeOut p
      else
        let j ← writeStream p
        if (← writeOpen.get j) != 0 then closeOut j
        if kind == closeNode then writeOpen.set j 0
        else if j < 16 then
          let ext ← openExt p
          curName.set (← openName p)
          curArea.set (← openArea p)
          curExt.set (if ext == emptyString then texExtension else ext)
          openForOutput "output file name" texExtension (openOut j)
          writeOpen.set j 1
          if (← config (·.isTexLive)) && (← logOpened.get) then
            beginNote
            printNl s!"\\openout{j} = `"
            printFileName (← curName.get) (← curArea.get) (← curExt.get)
            print "'."
            endDiagnostic true
  else if kind == specialNode then specialOut p
  else if kind != languageNode then confusion "ext4"

end Tex.Engine
