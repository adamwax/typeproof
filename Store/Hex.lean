namespace Store

private def hexDigit (n : UInt8) : Char :=
  Nat.digitChar n.toNat

/-- Lowercase hexadecimal. -/
def toHex (data : ByteArray) : String :=
  data.foldl (init := "") fun out byte => out.push (hexDigit (byte >>> 4)) |>.push (hexDigit (byte &&& 15))

/-- A random identifier with `bytes` bytes of entropy, in hexadecimal. -/
def randomHex (bytes : USize) : IO String :=
  toHex <$> IO.getRandomBytes bytes

/-- Digits and letters that nobody takes for one another. -/
private def plainLetters : Array Char :=
  "0123456789abcdefghjkmnpqrstvwxyz".toList.toArray

def isPlainLetter (c : Char) : Bool := plainLetters.contains c

/-- Random characters that are easy to pass on. Each holds five bits. -/
def randomLetters (count : Nat) : IO String := do
  let random ← IO.getRandomBytes count.toUSize
  return random.foldl (init := "") fun out byte => out.push plainLetters[byte.toNat % plainLetters.size]!

end Store
