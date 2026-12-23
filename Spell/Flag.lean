/-!
# Flags

Words and affixes have flags. A flag lets a word have the affixes of a class, or says something else about it, such as that it
is only right inside of a compound.
-/

namespace Spell

abbrev Flag := UInt32

/-- The flags of a word or an affix. -/
structure FlagSet where
  flags : Array Flag := #[]
deriving Inhabited, BEq, Hashable

namespace FlagSet

def contains (set : FlagSet) (flag : Flag) : Bool :=
  set.flags.contains flag

/-- Whether a flag is there that may not mean anything in this language. -/
def has (set : FlagSet) (flag? : Option Flag) : Bool :=
  flag?.any set.contains

end FlagSet

/-- How a dictionary writes its flags. -/
inductive FlagFormat where
  /-- Each byte is a flag. -/
  | byte
  | character
  /-- Two bytes make a flag. -/
  | bytePair
  | characterPair
  /-- Decimal numbers with commas between them. -/
  | number
deriving Inhabited, BEq

namespace FlagFormat

private def pairs : List Flag → List Flag
  | first :: second :: rest => (first <<< 16 ||| second) :: pairs rest
  | _ => []

private def characters (field : ByteArray) : List Flag :=
  match String.fromUTF8? field with
  | some text => text.toList.map (·.val)
  | none => field.toList.map (·.toUInt32)

private def numbers (field : ByteArray) : Array Flag :=
  let (flags, number?) := field.foldl (init := (#[], none)) fun (flags, number?) byte =>
    if byte == ','.toUInt8 then (number?.elim flags flags.push, none)
    else if byte >= 48 && byte <= 57 then (flags, some (number?.getD 0 * 10 + (byte - 48).toUInt32))
    else (flags, number?)
  number?.elim flags flags.push

def read (format : FlagFormat) (field : ByteArray) : FlagSet where
  flags := match format with
    | .byte => (field.toList.map (·.toUInt32)).toArray
    | .character => (characters field).toArray
    | .bytePair => (pairs (field.toList.map (·.toUInt32))).toArray
    | .characterPair => (pairs (characters field)).toArray
    | .number => numbers field

/-- Reads the name of one flag. -/
def readOne? (format : FlagFormat) (field : ByteArray) : Option Flag :=
  (format.read field).flags[0]?

end FlagFormat

end Spell
