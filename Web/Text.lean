/-! Reading strings by byte offset, which is what fast scanning needs. -/

namespace Web.Text

/-- The byte at `index`, or 0 past the end. -/
@[inline] def byteAt (text : String) (index : Nat) : UInt8 :=
  if inside : index < text.utf8ByteSize then text.getUTF8Byte ⟨index⟩ inside else 0

/-- The first index from `index` on where `stop` holds of the byte, or the end of the text. -/
@[specialize] def scan (text : String) (stop : UInt8 → Bool) (index : Nat) : Nat :=
  if inside : index < text.utf8ByteSize then
    if stop (text.getUTF8Byte ⟨index⟩ inside) then index else scan text stop (index + 1)
  else
    text.utf8ByteSize
termination_by text.utf8ByteSize - index

/-- The offset of the character that comes `count` characters after the one at `index`. -/
def advance (text : String) (index : Nat) : Nat → Nat
  | 0 => index
  | count + 1 => advance text (String.Pos.Raw.next text ⟨index⟩).byteIdx count

/-- The text between two byte offsets. -/
def between (text : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩

/-- Whether `word` is at a byte offset of `text`. -/
def isAt (text word : String) (index : Nat) : Bool :=
  go 0
where
  go (offset : Nat) : Bool :=
    if offset < word.utf8ByteSize then byteAt text (index + offset) == byteAt word offset && go (offset + 1) else true
  termination_by word.utf8ByteSize - offset

private def isAlphanumeric (byte : UInt8) : Bool :=
  (0x61 ≤ byte && byte ≤ 0x7A) || (0x30 ≤ byte && byte ≤ 0x39) || (0x41 ≤ byte && byte ≤ 0x5A) || 0x80 ≤ byte

/-- How far a text is from having a word: 0 if one of its words starts like that, 1 if that is only inside of one, and 2 if
it is nowhere. -/
def distance (text word : String) : Nat :=
  go 0 2
where
  go (index nearest : Nat) : Nat :=
    if index + word.utf8ByteSize ≤ text.utf8ByteSize then
      if !isAt text word index then go (index + 1) nearest
      else if index = 0 || !isAlphanumeric (byteAt text (index - 1)) then 0
      else go (index + 1) 1
    else nearest
  termination_by text.utf8ByteSize + 1 - index

end Web.Text
