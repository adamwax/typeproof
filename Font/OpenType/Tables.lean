import Font.OpenType.Characters
import Pdf.Bytes

/-! Structures that several tables of an OpenType font share. -/

namespace Font.OpenType

open Pdf (word16 word32)
open Pdf.Syntax (byteAt)

/-- Three bytes, the high one first. -/
def word24 (data : ByteArray) (position : Nat) : Nat :=
  word16 data position * 256 + (byteAt data (position + 2)).toNat

/-- The position that the two bytes at `field` give, seen from `base`. When they are 0 there is nothing to be found, and
the position is past the end of the file, where everything reads as 0. -/
def follow (data : ByteArray) (base field : Nat) : Nat :=
  match word16 data field with
  | 0 => data.size
  | offset => base + offset

/-- `follow` for the `i`th of a list of offsets. -/
def followNth (data : ByteArray) (base list i : Nat) : Nat :=
  if i < word16 data list then follow data base (list + 2 + 2 * i) else data.size

/-- `follow` for four bytes. -/
def follow32 (data : ByteArray) (base field : Nat) : Nat :=
  match word32 data field with
  | 0 => data.size
  | offset => base + offset

/-- Finds one of `count` things in order. `compare` says on which side of the `i`th the wanted one is. If there are several, it finds the
same one as HarfBuzz. -/
@[specialize] def search? (count : Nat) (compare : Nat → Ordering) : Option Nat :=
  go 0 count
where
  @[specialize] go (low high : Nat) : Option Nat :=
    if low < high then
      let middle := (low + high - 1) / 2
      match compare middle with
      | .lt => go low middle
      | .gt => go (middle + 1) high
      | .eq => some middle
    else none
  termination_by high - low

/-- Where `value` is, seen from the numbers from `first` to `last`. -/
@[inline] def locate (value first last : Nat) : Ordering :=
  if value < first then .lt else if value > last then .gt else .eq

/-- The place of a glyph in a list of glyphs. -/
def coverage? (data : ByteArray) (position : Nat) (glyph : GlyphId) : Option Nat :=
  let glyph := glyph.toNat
  let count := word16 data (position + 2)
  match word16 data position with
  | 1 => search? count fun i =>
    let listed := word16 data (position + 4 + 2 * i)
    locate glyph listed listed
  | 2 =>
    let range (i : Nat) : Nat := position + 4 + 6 * i
    (search? count fun i => locate glyph (word16 data (range i)) (word16 data (range i + 2))).map fun i =>
      word16 data (range i + 4) + (glyph - word16 data (range i))
  | _ => none

/-- The class that a table puts a glyph in, which is 0 for glyphs it doesn't list. -/
def classOf (data : ByteArray) (position : Nat) (glyph : GlyphId) : Nat :=
  let glyph := glyph.toNat
  match word16 data position with
  | 1 =>
    let first := word16 data (position + 2)
    if first ≤ glyph && glyph < first + word16 data (position + 4) then word16 data (position + 6 + 2 * (glyph - first))
    else 0
  | 2 =>
    let range (i : Nat) : Nat := position + 4 + 6 * i
    match search? (word16 data (position + 2)) fun i =>
        locate glyph (word16 data (range i)) (word16 data (range i + 2)) with
    | some i => word16 data (range i + 4)
    | none => 0
  | _ => 0

/-- A rough picture of a set of glyphs, from which it's quick to see that most others aren't in it. -/
structure Digest where
  fine : UInt64 := 0
  middle : UInt64 := 0
  coarse : UInt64 := 0
deriving Inhabited

namespace Digest

@[inline] private def bit (number : UInt32) : UInt64 :=
  1 <<< (number &&& 63).toUInt64

def add (digest : Digest) (glyph : GlyphId) : Digest where
  fine := digest.fine ||| bit glyph
  middle := digest.middle ||| bit (glyph >>> 4)
  coarse := digest.coarse ||| bit (glyph >>> 6)

def addRange (digest : Digest) (first last : GlyphId) : Digest where
  fine := digest.fine ||| bits first last
  middle := digest.middle ||| bits (first >>> 4) (last >>> 4)
  coarse := digest.coarse ||| bits (first >>> 6) (last >>> 6)
where
  bits (first last : UInt32) : UInt64 :=
    if last - first ≥ 63 then 0xFFFFFFFFFFFFFFFF
    else
      let low := bit first
      let high := bit last
      if low ≤ high then high + (high - low) else high + (high - low) - 1

/-- Whether the glyph may be in the set. If not, it surely isn't. -/
@[inline] def mayHave (digest : Digest) (glyph : GlyphId) : Bool :=
  digest.fine &&& bit glyph != 0 && digest.middle &&& bit (glyph >>> 4) != 0 && digest.coarse &&& bit (glyph >>> 6) != 0

/-- Whether two sets may have a glyph in common. -/
def mayMeet (one other : Digest) : Bool :=
  one.fine &&& other.fine != 0 && one.middle &&& other.middle != 0 && one.coarse &&& other.coarse != 0

def union (one other : Digest) : Digest where
  fine := one.fine ||| other.fine
  middle := one.middle ||| other.middle
  coarse := one.coarse ||| other.coarse

/-- The glyphs that `coverage?` finds in a list. -/
def ofCoverage (data : ByteArray) (position : Nat) : Digest :=
  let count := word16 data (position + 2)
  match word16 data position with
  | 1 => count.fold (init := {}) fun i _ digest => digest.add (word16 data (position + 4 + 2 * i)).toUInt32
  | 2 => count.fold (init := {}) fun i _ digest =>
    let first := word16 data (position + 4 + 6 * i)
    let last := word16 data (position + 6 + 6 * i)
    if first ≤ last then digest.addRange first.toUInt32 last.toUInt32 else digest
  | _ => {}

end Digest

end Font.OpenType
