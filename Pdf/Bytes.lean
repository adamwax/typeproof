import Pdf.Syntax

/-! Bytes as fonts and images store them. -/

namespace Pdf

open Syntax (byteAt)

/-- So many bytes of zero. -/
def zeros (count : Nat) : ByteArray :=
  ((count.log2 + 1).fold (init := ⟨#[0]⟩) fun _ _ (out : ByteArray) => out ++ out).extract 0 count

/-! Loops over every byte of a picture count in machine words, since `Nat` takes several steps for each sum. A place beyond
the end, or before the start, holds 0 and keeps nothing. -/

private theorem toNat_lt_size {size : Nat} {index : USize} (h : index < size.toUSize) : index.toNat < size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)

@[inline] def quickGet (data : ByteArray) (index : USize) : UInt8 :=
  if h : index < data.usize then data.uget index (toNat_lt_size h) else 0

@[inline] def quickSet (data : ByteArray) (index : USize) (byte : UInt8) : ByteArray :=
  if h : index < data.usize then data.uset index byte (toNat_lt_size h) else data

/-- The same for an array of small numbers. -/
@[inline] def quickItem (items : Array Nat) (index : USize) : USize :=
  if h : index < items.usize then (items.uget index (toNat_lt_size h)).toUSize else 0

@[inline] def quickPut (items : Array Nat) (index value : USize) : Array Nat :=
  if h : index < items.usize then items.uset index value.toNat (toNat_lt_size h) else items

/-- Two bytes, the high one first. So are all numbers here. -/
def word16 (data : ByteArray) (position : Nat) : Nat :=
  (byteAt data position).toNat * 256 + (byteAt data (position + 1)).toNat

def word32 (data : ByteArray) (position : Nat) : Nat :=
  word16 data position * 65536 + word16 data (position + 2)

def signed16 (data : ByteArray) (position : Nat) : Int :=
  let value := word16 data position
  if value < 32768 then value else (value : Int) - 65536

end Pdf
