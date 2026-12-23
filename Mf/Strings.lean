import Mf.Forward

/-!
# Strings and lines of input (§24–§53)

Metafont's own messages are Lean `String`s, so the pool holds only what `mf.web` manipulates by number: the 256 single
characters, the names of symbolic tokens, the parts of file names, and the values of string expressions. Capacities
therefore count what a job adds to the pool.
-/

namespace Mf

open Tex

/-- §38. The character at a position of the string pool. -/
@[inline] def poolChar (k : Int32) : MfM Int32 := do
  let packed ← strPool.get ⟨k.toUInt32 >>> 2⟩
  return ⟨packed.toUInt32 >>> (8 * (k.toUInt32 &&& 3)) &&& 0xFF⟩

@[inline] def setPoolChar (k c : Int32) : MfM Unit := do
  let shift := 8 * (k.toUInt32 &&& 3)
  let packed ← strPool.get ⟨k.toUInt32 >>> 2⟩
  strPool.set ⟨k.toUInt32 >>> 2⟩ ⟨packed.toUInt32 &&& ~~~(0xFF <<< shift) ||| c.toUInt32 <<< shift⟩

/-- §39 -/
@[inline] def length (s : StrNumber) : MfM Int32 := return (← strStart.get (s + 1)) - (← strStart.get s)
/-- §40 -/
@[inline] def curLength : MfM Int32 := return (← poolPtr.get) - (← strStart.get (← strPtr.get))

/-- §41 -/
@[inline] def appendChar (c : Int32) : MfM Unit := do
  setPoolChar (← poolPtr.get) c
  poolPtr.incr
/-- §41. Makes sure that `n` more characters fit into the pool. -/
def strRoom (n : Int32) : Proc Unit := proc do
  let stop := (← poolPtr.get) + n
  if stop > (← maxPoolPtr.get) then
    if stop > (← poolSize) then overflow "pool size" (← config (·.poolSize))
    maxPoolPtr.set stop

/-! ## References (§42, §43) -/

/-- §42. An "infinite" number of references. -/
abbrev maxStrRef : Int32 := 127

/-- §42 -/
@[inline] def addStrRef (s : StrNumber) : MfM Unit := do
  if (← strRef.get s) < maxStrRef then strRef.modify s (· + 1)

/-- §43. Forgets a string, and with the newest one also those before it that are unused. -/
partial def flushString (s : StrNumber) : Proc Unit := proc do
  if s < (← strPtr.get) - 1 then strRef.set s 0
  else newest
  poolPtr.set (← strStart.get (← strPtr.get))
where
  newest : Proc Unit := proc do
    strPtr.decr
    if (← strRef.get ((← strPtr.get) - 1)) == 0 then newest

/-- §43 -/
def deleteStrRef (s : StrNumber) : Proc Unit := proc do
  let count ← strRef.get s
  if count < maxStrRef then
    if count > 1 then strRef.set s (count - 1) else flushString s

/-! ## Making and comparing strings -/

/-- §44. Turns the string being built into a numbered one. -/
def makeString : Proc StrNumber := proc do
  let s ← strPtr.get
  if s == (← maxStrPtr.get) then
    if s == (← initStrPtr.get) + (← config (·.maxStrings)) then overflow "number of strings" (← config (·.maxStrings))
    maxStrPtr.incr
  strRef.set s 1
  strPtr.set (s + 1)
  strStart.set (s + 1) (← poolPtr.get)
  return s

/-- §45. Whether string `s` is what `buffer` holds from `k` on. -/
partial def strEqBuf (s : StrNumber) (k : Int32) : Proc Bool := proc do
  go (← strStart.get s) (← strStart.get (s + 1)) k
where
  go (j stop k : Int32) : Proc Bool := proc do
    if j == stop then return true
    if (← poolChar j) != (← buffer.get k) then return false
    go (j + 1) stop (k + 1)

/-- §46. A number that is positive, negative or zero as string `s` comes after `t`, before it, or is the same. -/
def strVsStr (s t : StrNumber) : Proc Int32 := proc do
  let ls ← length s
  let lt ← length t
  let j ← strStart.get s
  let k ← strStart.get t
  for i in upTo 0 (min ls lt - 1) do
    let a ← poolChar (j + i)
    let b ← poolChar (k + i)
    if a != b then return a - b
  return ls - lt

/-- Adds a string to the pool, for the places where `mf.web` stores one of its constants in a variable. -/
def stringNumber (s : String) : Proc StrNumber := proc do
  let bytes := s.toUTF8
  if h : bytes.size = 1 then return ⟨bytes[0].toUInt32⟩
  strRoom (Int32.ofNat bytes.size)
  for byte in bytes do appendChar ⟨byte.toUInt32⟩
  makeString

/-- The bytes of a numbered string. -/
def stringBytes (s : StrNumber) : MfM ByteArray := do
  if s < 256 then return ⟨#[s.toUInt32.toUInt8]⟩
  let mut bytes := ByteArray.empty
  for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do
    bytes := bytes.push (← poolChar k).toUInt32.toUInt8
  return bytes

/-- §48, §49. Makes the strings that are single characters; an unprintable one is spelled in `^^` notation. -/
def makeCharacterStrings : Proc Unit := proc do
  let eightBit ← config (·.eightBit)
  for k in upTo 0 255 do
    if k >= ' ' && k <= '~' || eightBit && (k >= 128 || k >= 9 && k <= 11) then appendChar k
    else
      appendChar '^'
      appendChar '^'
      if k < 64 then appendChar (k + 64)
      else if k < 128 then appendChar (k - 64)
      else
        appendChar (hexDigit (k / 16))
        appendChar (hexDigit (k % 16))
    strRef.set (← makeString) maxStrRef
where
  hexDigit (d : Int32) : Int32 := if d < 10 then d + '0' else d - 10 + 'a'

/-- The strings after the single characters. `mf.web` keeps some of its constants in variables, so they need a number. -/
codes 256 emptyString mfExtension logExtension gfExtension tfmExtension baseExtension defaultJobName

/-- §47. Fills an empty pool with the strings whose numbers never change. -/
def makePermanentStrings : Proc Unit := proc do
  makeCharacterStrings
  for s in ["", ".mf", ".log", ".gf", ".tfm", ".base", "mfput"] do strRef.set (← stringNumber s) maxStrRef

/-! ## Lines of input -/

/-- §30. Copies a line into `buffer` from `first` on, and sets `last` to its end without trailing blanks. -/
def storeLine (bytes : ByteArray) (start stop : Nat) : Proc Unit := proc do
  let first ← first.get
  let full := first + Int32.ofNat (stop - start)
  if stop > start && full > (← maxBufStack.get) then
    maxBufStack.set full
    if full >= (← config (·.bufSize)) then
      loc.set first
      limit.set (full - 1)
      overflow "buffer size" (← config (·.bufSize))
  let mut end_ := first
  let mut k := first
  for i in [start:stop] do
    let c := bytes.get! i
    buffer.set k ⟨c.toUInt32⟩
    k := k + 1
    if c != ' '.toUInt8 then end_ := k
  last.set end_

/-- The position of the next line feed or carriage return from `i` on, or the end. -/
private def lineEnd (bytes : ByteArray) (i : Nat) : Nat :=
  if h : i < bytes.size then
    if bytes[i] == 10 || bytes[i] == 13 then i else lineEnd bytes (i + 1)
  else i

/-- §30. Reads the next line of an open file, or returns `false` at its end. -/
def inputLn (k : Int32) : Proc Bool := proc do
  let files := (← env).inputFile
  let file := (← files.get)[k.toNatClampNeg]!
  if file.next >= file.bytes.size then
    last.set (← first.get)
    return false
  let stop := lineEnd file.bytes file.next
  let isCrLf := file.bytes[stop]? == some 13 && file.bytes[stop + 1]? == some 10
  files.modify (·.modify k.toNatClampNeg ({ · with next := stop + if isCrLf then 2 else 1 }))
  storeLine file.bytes file.next stop
  return true

end Mf
