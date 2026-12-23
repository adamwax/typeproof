import Tex.Engine.Allocation

/-!
# Lines that `\scantokens` reads

A pseudo file is a one-word node whose `info` leads to a list of nodes, one for each line that has not been read. The
`info` of such a node is its size, and each word after the first holds four bytes, which are characters in pdfTeX and UTF-8 in
XeTeX.
-/

namespace Tex.Engine

/-- Appends the bytes in the words from `r` to `last` to `bytes`. -/
private partial def readWords (r last : Pointer) (bytes : ByteArray) : TexM ByteArray := do
  if r > last then return bytes
  let w ← right r
  let push (bytes : ByteArray) (byte : Int32) := bytes.push byte.toUInt32.toUInt8
  readWords (r + 1) last (push (push (push (push bytes (byte0 w)) (byte1 w)) (byte2 w)) (byte3 w))

/-- Puts the characters in the words from `r` to `last` into `buffer` from `k` on, and returns where they end. -/
private partial def storeWords (r last : Pointer) (k : Int32) : Proc Int32 := proc do
  if r > last then return k
  let w ← right r
  buffer.set k (byte0 w)
  buffer.set (k + 1) (byte1 w)
  buffer.set (k + 2) (byte2 w)
  buffer.set (k + 3) (byte3 w)
  storeWords (r + 1) last (k + 4)

/-- The end of the characters from `start` to `k` in `buffer`, without the spaces that come last. -/
private partial def beforeSpaces (start k : Int32) : Proc Int32 := proc do
  if k > start && (← buffer.get (k - 1)) == ' ' then beforeSpaces start (k - 1) else return k

/-- Reads the next line of the innermost pseudo file into `buffer`, or returns `false` at its end. -/
def pseudoInput : Proc Bool := proc do
  let start ← first.get
  last.set start
  let p ← info (← pseudoFiles.get)
  if p == null then return false
  setInfo (← pseudoFiles.get) (← link p)
  let size ← info p
  if 4 * size - 3 >= (← config (·.bufSize)) - start then
    loc.set start
    limit.set (start - 1)
    overflow "buffer size" (← config (·.bufSize))
  if ← isXeTeX.get then
    let bytes ← readWords (p + 1) (p + size - 1) .empty
    storeLine bytes 0 bytes.size
  else
    let k ← storeWords (p + 1) (p + size - 1) start
    if k >= (← maxBufStack.get) then maxBufStack.set (k + 1)
    last.set (← beforeSpaces start k)
  freeNode p size
  return true

/-- Forgets the innermost pseudo file. -/
def pseudoClose : Proc Unit := proc do
  let file ← pseudoFiles.get
  let mut p ← info file
  pseudoFiles.set (← link file)
  freeAvail file
  while p != null do
    let next ← link p
    freeNode p (← info p)
    p := next

end Tex.Engine
