import Tex.Engine.Forward

/-!
# Strings (§38–§53)

TeX's own messages are Lean `String`s, so the pool holds only what `tex.web` manipulates by number: the 256
single characters, the names of control sequences, and the parts of file names. Capacities therefore count what
a job adds to the pool, which is also what TeX reports when a job ends.
-/

namespace Tex.Engine

/-- §39. The character at a position of the string pool. -/
@[inline] def poolChar (k : Int32) : TexM Int32 := do
  let packed ← strPool.get ⟨k.toUInt32 >>> 2⟩
  return ⟨packed.toUInt32 >>> (8 * (k.toUInt32 &&& 3)) &&& 0xFF⟩

@[inline] def setPoolChar (k c : Int32) : TexM Unit := do
  let shift := 8 * (k.toUInt32 &&& 3)
  let packed ← strPool.get ⟨k.toUInt32 >>> 2⟩
  strPool.set ⟨k.toUInt32 >>> 2⟩ ⟨packed.toUInt32 &&& ~~~(0xFF <<< shift) ||| c.toUInt32 <<< shift⟩

/-- §40 -/
@[inline] def length (s : StrNumber) : TexM Int32 := return (← strStart.get (s + 1)) - (← strStart.get s)
/-- §41 -/
@[inline] def curLength : TexM Int32 := return (← poolPtr.get) - (← strStart.get (← strPtr.get))

/-- §42 -/
@[inline] def appendChar (c : Int32) : TexM Unit := do
  setPoolChar (← poolPtr.get) c
  poolPtr.incr
@[inline] def flushChar : TexM Unit := poolPtr.decr
/-- §42. Makes sure that `n` more bytes fit into the pool. -/
def strRoom (n : Int32) : Proc Unit := proc do
  if (← poolPtr.get) + n > (← poolSize) then overflow "pool size" (← config (·.poolSize))

/-- §43. Turns the string being built into a numbered one. -/
def makeString : Proc StrNumber := proc do
  let s ← strPtr.get
  if s == (← initStrPtr.get) + (← config (·.maxStrings)) then overflow "number of strings" (← config (·.maxStrings))
  strPtr.set (s + 1)
  strStart.set (s + 1) (← poolPtr.get)
  return s

/-- §44. Forgets the newest string. -/
def flushString : Proc Unit := proc do
  strPtr.decr
  poolPtr.set (← strStart.get (← strPtr.get))

/-! ### Characters in the pool

In pdfTeX a character is a byte. XeTeX has the characters above 127 in UTF-8, as in the files that it reads and writes. -/

/-- The largest code of a character. -/
@[inline] def maxChar : TexM Int32 := return if ← isXeTeX.get then 0x10FFFF else 255

/-- The largest code of a character in the places where XeTeX has kept to those with 16 bits. -/
def maxShortChar : TexM Int32 := return if ← isXeTeX.get then 0xFFFF else 255

/-- How many families of fonts there are for formulas. -/
def familyCount : TexM Int32 := return if ← isXeTeX.get then 256 else 16

/-- The bytes of a character in UTF-8. -/
def utf8Bytes (c : Int32) : List Int32 :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 0x40, rest c]
  else if c < 0x10000 then [0xE0 + c / 0x1000, rest (c / 0x40), rest c]
  else [0xF0 + c / 0x40000, rest (c / 0x1000), rest (c / 0x40), rest c]
where
  rest (c : Int32) : Int32 := 0x80 + c % 0x40

/-- How many bytes a character takes in the pool. -/
@[inline] def poolSizeOf (c : Int32) : TexM Int32 := do
  if c < 0x80 then return 1
  if ← isXeTeX.get then return if c < 0x800 then 2 else if c < 0x10000 then 3 else 4
  return 1

/-- The character that starts at a position of the pool. -/
@[inline] def poolCharacter (k : Int32) : TexM Int32 := do
  let c ← poolChar k
  if c < 0x80 then return c
  if ← isXeTeX.get then decoded k c else return c
where
  decoded (k c : Int32) : Proc Int32 := proc do
    let rest (i : Int32) : TexM Int32 := return (← poolChar (k + i)) % 0x40
    if c < 0xE0 then return c % 0x20 * 0x40 + (← rest 1)
    if c < 0xF0 then return (c % 0x10 * 0x40 + (← rest 1)) * 0x40 + (← rest 2)
    return ((c % 8 * 0x40 + (← rest 1)) * 0x40 + (← rest 2)) * 0x40 + (← rest 3)

/-- §42. Adds a character to the string being built. -/
def appendCharacter (c : Int32) : Proc Unit := proc do
  if (← poolSizeOf c) == 1 then appendChar c else for byte in utf8Bytes c do appendChar byte

/-- §45. Whether string `s` is what `buffer` holds from `k` on. -/
partial def strEqBuf (s : StrNumber) (k : Int32) : Proc Bool := proc do
  go (← strStart.get s) (← strStart.get (s + 1)) k
where
  go (j stop k : Int32) : Proc Bool := proc do
    if j == stop then return true
    let c ← poolCharacter j
    if c != (← buffer.get k) then return false
    if c < 0x80 then go (j + 1) stop (k + 1) else go (j + (← poolSizeOf c)) stop (k + 1)

/-- §46 -/
def strEqStr (s t : StrNumber) : Proc Bool := proc do
  let size ← length s
  if size != (← length t) then return false
  let j ← strStart.get s
  let k ← strStart.get t
  for i in upTo 0 (size - 1) do
    if (← poolChar (j + i)) != (← poolChar (k + i)) then return false
  return true

/-- Adds a string to the pool, for the places where `tex.web` stores one of its constants in a variable. -/
def stringNumber (s : String) : Proc StrNumber := proc do
  let bytes := s.toUTF8
  if h : bytes.size = 1 then return ⟨bytes[0].toUInt32⟩
  strRoom (Int32.ofNat bytes.size)
  for byte in bytes do appendChar ⟨byte.toUInt32⟩
  makeString

/-- The bytes that a character has in files. -/
def characterBytes (c : Int32) : TexM ByteArray := do
  if ← isXeTeX.get then return ⟨(utf8Bytes c).toArray.map (·.toUInt32.toUInt8)⟩
  return ⟨#[c.toUInt32.toUInt8]⟩

/-- The bytes of a numbered string. -/
def stringBytes (s : StrNumber) : TexM ByteArray := do
  if s < 256 then return ← characterBytes s
  let mut bytes := ByteArray.empty
  for k in upTo (← strStart.get s) ((← strStart.get (s + 1)) - 1) do
    bytes := bytes.push (← poolChar k).toUInt32.toUInt8
  return bytes

/-- Text from bytes that need not be valid UTF-8. -/
def decode (bytes : ByteArray) : String :=
  (String.fromUTF8? bytes).getD (String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat))

/-- §48, §49. Makes the strings that are single characters; an unprintable one is spelled in `^^` notation. In XeTeX,
those from 128 to 159 are, which Unicode has for control characters. -/
def makeCharacterStrings : Proc Unit := proc do
  let isWide ← isXeTeX.get
  let eightBit ← config (·.eightBit)
  for k in upTo 0 255 do
    if k >= ' ' && k <= '~' || (if isWide then k >= 160 else eightBit && (k >= 128 || k >= 9 && k <= 11)) then
      appendCharacter k
    else
      appendChar '^'
      appendChar '^'
      if k < 64 then appendChar (k + 64)
      else if k < 128 then appendChar (k - 64)
      else
        appendChar (hexDigit (k / 16))
        appendChar (hexDigit (k % 16))
    discard makeString
where
  hexDigit (d : Int32) : Int32 := if d < 10 then d + '0' else d - 10 + 'a'

/-- The strings after the single characters. `tex.web` compares some of its constants by number, so they need one. -/
codes 256
  emptyString texExtension logExtension dviExtension formatExtension tfmExtension defaultJobName activeFontName

/-- §47. Fills an empty pool with the strings whose numbers never change. -/
def makePermanentStrings : Proc Unit := proc do
  makeCharacterStrings
  for s in ["", ".tex", ".log", ".dvi", ".fmt", ".tfm", "texput", "FONT"] do discard (stringNumber s)

end Tex.Engine
