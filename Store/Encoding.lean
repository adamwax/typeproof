import Biber.Encoding

/-! Reading texts that are not in UTF-8. Old editors still write them. -/

namespace Store.Encoding

/-- Reads UTF-16, which starts with a mark that tells the order of its bytes. Fails if this is something else. -/
def utf16? (content : ByteArray) : Option String := do
  guard (2 ≤ content.size && content.size % 2 == 0)
  let isBig ← match content[0]!, content[1]! with
    | 0xFE, 0xFF => some true
    | 0xFF, 0xFE => some false
    | _, _ => none
  let mut text := ""
  -- The first half of a character that takes two units.
  let mut half? : Option Nat := none
  for index in [1:content.size / 2] do
    let (one, other) := (content[2 * index]!.toNat, content[2 * index + 1]!.toNat)
    let unit := if isBig then one * 256 + other else other * 256 + one
    let isSecond := 0xDC00 ≤ unit && unit < 0xE000
    guard (half?.isSome == isSecond)
    if let some half := half? then
      text := text.push (.ofNat (0x10000 + (half - 0xD800) * 1024 + (unit - 0xDC00)))
      half? := none
    else if 0xD800 ≤ unit && unit < 0xDC00 then half? := some unit
    else text := text.push (.ofNat unit)
  guard half?.isNone
  return text

/-- Reads what a program on Windows writes if nobody tells it otherwise. Five bytes stand for nothing there. As in browsers, they become the
control characters with their numbers, so that nothing is lost. -/
def windows1252 (content : ByteArray) : String :=
  let upper := ((Biber.Encoding.ofName? "cp1252").bind (·.upper?)).getD #[]
  content.foldl (init := "") fun text byte =>
    let known? := if byte < 0x80 then none else upper[byte.toNat - 0x80]?.filter (· != '\uFFFD')
    text.push (known?.getD (.ofNat byte.toNat))

end Store.Encoding
