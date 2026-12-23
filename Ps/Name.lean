import Pdf.Syntax

/-! The names of a PostScript program. Each has a number, by which it is quick to compare and to look up. -/

namespace Ps

open Pdf.Syntax (byteAt)

abbrev Name := Nat

/-- All names met so far. -/
structure Names where
  /-- The letters of each name, at the place of its number. -/
  texts : Array ByteArray := #[]
  /-- A hash table of numbers plus one, in which 0 stands for a free place. Its size is a power of two. -/
  slots : Array Nat := .replicate 4096 0
deriving Inhabited

namespace Names

/-- The FNV-1a hash of a stretch of bytes. -/
def hashOf (data : ByteArray) (start stop : Nat) : UInt64 :=
  go start 0xcbf29ce484222325
where
  go (index : Nat) (hash : UInt64) : UInt64 :=
    if h : index < data.size then
      if index < stop then go (index + 1) ((hash ^^^ data[index].toUInt64) * 0x100000001b3) else hash
    else hash
  termination_by data.size - index

def isText (data : ByteArray) (start stop : Nat) (text : ByteArray) : Bool :=
  text.size == stop - start && go 0
where
  go (index : Nat) : Bool :=
    if h : index < text.size then byteAt data (start + index) == text[index] && go (index + 1) else true
  termination_by text.size - index

/-- The slot that holds a name, or the free one where it belongs. -/
def slot (names : Names) (data : ByteArray) (start stop : Nat) : Nat :=
  let mask := names.slots.size - 1
  let hash := hashOf data start stop
  go mask names.slots.size ((hash ^^^ (hash >>> 32)).toNat &&& mask)
where
  go (mask : Nat) : (left : Nat) → Nat → Nat
    | 0, index => index
    | left + 1, index =>
      match names.slots.getD index 0 with
      | 0 => index
      | number + 1 =>
        if isText data start stop (names.texts.getD number .empty) then index else go mask left ((index + 1) &&& mask)

/-- Doubles the table. -/
def grow (names : Names) : Names :=
  let empty : Names := { texts := names.texts, slots := .replicate (2 * names.slots.size) 0 }
  names.texts.size.fold (init := empty) fun number _ grown =>
    let text := names.texts.getD number .empty
    { grown with slots := grown.slots.set! (grown.slot text 0 text.size) (number + 1) }

/-- The number of the name that a stretch of bytes spells, if it has one. -/
def find? (names : Names) (data : ByteArray) (start stop : Nat) : Option Name :=
  match names.slots.getD (names.slot data start stop) 0 with
  | number + 1 => some number
  | 0 => none

/-- Gives the next number to a new name. -/
def add (names : Names) (data : ByteArray) (start stop : Nat) : Names :=
  let index := names.slot data start stop
  let { texts, slots } := names
  let texts := texts.push (data.extract start stop)
  let names : Names := { texts, slots := slots.set! index texts.size }
  if 2 * names.texts.size > names.slots.size then names.grow else names

def bytes (names : Names) (name : Name) : ByteArray := names.texts.getD name .empty

end Names

end Ps
