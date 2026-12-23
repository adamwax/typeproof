import Tex.Engine.TokenLists

/-!
# `\scantokens`

`Tex.ETeX.PseudoFiles` reads the lines that this makes.
-/

namespace Tex.Engine

/-- The first `\newlinechar` of the string pool from `k` on and before `stop`, or `stop`. -/
private partial def findNewLine (k stop lineEnd : Int32) : Proc Int32 := proc do
  if k == stop then return k
  let c ← poolCharacter k
  if c == lineEnd then return k else findNewLine (k + (← poolSizeOf c)) stop lineEnd

/-- Appends to the list that ends at `q` a node for each line of the string pool from `start` on. -/
private partial def addPseudoLines (q : Pointer) (start stop lineEnd : Int32) : Proc Unit := proc do
  if start >= stop then return
  let lineStop ← findNewLine start stop lineEnd
  let size := max 2 ((lineStop - start + 7) / 4)
  let node ← getNode size
  setLink q node
  setInfo node size
  let char (k : Int32) : TexM Int32 := if k < lineStop then poolChar k else pure ' '.code
  for i in upTo 1 (size - 1) do
    let k := start + 4 * (i - 1)
    setRight (node + i) (packBytes (← char k) (← char (k + 1)) (← char (k + 2)) (← char (k + 3)))
  addPseudoLines node (lineStop + (← poolSizeOf lineEnd)) stop lineEnd

/-- Reads a token list, and makes the input what it looks like when it is written to a file. -/
def pseudoStart : Proc Unit := proc do
  discard scanGeneralText
  let text ← poolPtr.get
  let setting ← selector.get
  selector.set newString
  tokenShow (← tempHead)
  selector.set setting
  flushList (← link (← tempHead))
  strRoom 1
  let file ← getAvail
  addPseudoLines file text (← poolPtr.get) (← newLineChar.get)
  poolPtr.set text
  setInfo file (← link file)
  setLink file (← pseudoFiles.get)
  pseudoFiles.set file
  beginFileReading
  line.set 0
  limit.set (← start.get)
  loc.set ((← limit.get) + 1)
  if (← tracingScanTokens.get) > 0 then
    if (← termOffset.get) > (← config (·.maxPrintLine)) - 3 then printLn
    else if (← termOffset.get) > 0 || (← fileOffset.get) > 0 then printChar ' '
    name.set 19
    print "( "
    openParens.incr
    updateTerminal
  else name.set 18

end Tex.Engine
