import Git.Delta
import Git.Object
import Pdf.Checksum
import Pdf.Deflate
import Pdf.Inflate
import Store.Bytes

/-!
Packs: many objects in one piece. Each is written as it is, or as a delta of another. That is how objects travel, and with
the same entries they are kept here.
-/

namespace Git

/-! ## Packed data -/

/-- Unpacks `size` bytes from what begins at `start`. Returns also where that ends. -/
def inflate? (data : ByteArray) (start size : Nat) : Option (ByteArray × Nat) := do
  let (method, flags) := (← data[start]?, ← data[start + 1]?)
  guard (method &&& 15 == 8 && flags &&& 32 == 0 && (method.toNat * 256 + flags.toNat) % 31 == 0)
  let { out, result := .ok bits } := Pdf.Flate.inflateFrom data (start + 2) size | none
  let stop := (bits + 7) / 8
  guard (out.size == size && stop + 4 ≤ data.size && Store.readBigEndian data stop 4 == (Pdf.adler32 out).toNat)
  return (out, stop + 4)

/-- Writes data in the form that packed data has, but as it is. Pictures are packed already. -/
def wrapped (data : ByteArray) : ByteArray :=
  let start : ByteArray := ⟨#[0x78, 0x01]⟩
  let written := Pdf.Flate.putStored data 0 data.size true { bytes := (.emptyWithCapacity (data.size + data.size / 8192 + 64)) ++ start }
  Store.pushBigEndian written.finish (Pdf.adler32 data).toNat 4

/-! ## Entries -/

/-- How a pack writes an object. -/
inductive Form where
  | whole (kind : Kind)
  /-- As a delta of another object, which may be in another pack. -/
  | delta (base : Id)
  /-- As a delta of the object whose entry begins here in the same pack. -/
  | deltaAt (start : Nat)
deriving Repr, Inhabited

/-- How packs write what an object is. -/
def Kind.number : Kind → Nat
  | .commit => 1
  | .tree => 2
  | .blob => 3
  | .tag => 4

/-- Where an entry of a pack has what. -/
structure Entry where
  form : Form
  /-- The size of the object or of the delta. -/
  size : Nat
  /-- Where the packed data of either begins. -/
  data : Nat
deriving Repr, Inhabited

/-- Reads how far an entry is from an earlier one. Unlike elsewhere, the highest bits come first, and there is only one way
to write a number. -/
private def readDistance (pack : ByteArray) (position : Nat) (value : Nat := 0) : Option (Nat × Nat) :=
  if h : position < pack.size then
    let byte := pack[position].toNat
    let value := value * 128 + byte % 128
    -- No pack is as long as that.
    if 2 ^ 48 < value then none
    else if byte < 128 then some (value, position + 1) else readDistance pack (position + 1) (value + 1)
  else none
termination_by pack.size - position

/-- Reads what stands before the packed data of the entry at `start`. -/
def readEntry? (pack : ByteArray) (start : Nat) : Option Entry := do
  let first := (← pack[start]?).toNat
  let (rest, position) ← if first < 128 then some (0, start + 1) else Collab.Codec.readNat pack (start + 1)
  let size := first % 16 + 16 * rest
  match first / 16 % 8 with
  | 1 => return { form := .whole .commit, size, data := position }
  | 2 => return { form := .whole .tree, size, data := position }
  | 3 => return { form := .whole .blob, size, data := position }
  | 4 => return { form := .whole .tag, size, data := position }
  | 6 =>
    let (distance, data) ← readDistance pack position
    guard (0 < distance && distance ≤ start)
    return { form := .deltaAt (start - distance), size, data }
  | 7 => return { form := .delta (← Id.read? pack position), size, data := position + 20 }
  | _ => none

/-- What stands before the packed data of an object or of a delta that has `size` bytes. Where an entry stands does not
matter to it. -/
def entryStart (form : Kind ⊕ Id) (size : Nat) : ByteArray :=
  let number := match form with
    | .inl kind => kind.number
    | .inr _ => 7
  let first := number * 16 + size % 16
  let out : ByteArray :=
    if size < 16 then ⟨#[first.toUInt8]⟩ else Collab.Codec.natBytes (size / 16) ⟨#[(first + 128).toUInt8]⟩
  match form with
  | .inl _ => out
  | .inr base => out ++ base.bytes

/-- An object on its own. -/
def wholeEntry (kind : Kind) (content : ByteArray) : ByteArray :=
  entryStart (.inl kind) content.size ++ Pdf.compress content

def deltaEntry (base : Id) (delta : ByteArray) : ByteArray :=
  entryStart (.inr base) delta.size ++ Pdf.compress delta

/-! ## Packs -/

/-- What stands before the entries of a pack. The SHA-1 hash of everything comes behind them. -/
def packStart (count : Nat) : ByteArray :=
  Store.pushBigEndian (Store.pushBigEndian "PACK".toUTF8 2 4) count 4

/-- Checks the pack that is in `data` from `start` on. Returns how many entries it has, where they begin and where they
end. -/
def openPack? (data : ByteArray) (start : Nat) : Option (Nat × Nat × Nat) := do
  let stop := data.size - 20
  let version := Store.readBigEndian data (start + 4) 4
  guard (start + 12 ≤ stop && data.extract start (start + 4) == "PACK".toUTF8 && (version == 2 || version == 3))
  guard (Store.sha1 (data.extract start stop) == data.extract stop data.size)
  return (Store.readBigEndian data (start + 8) 4, start + 12, stop)

end Git
