import Pdf.Syntax

/-! Reading the tables in the folder `characters`. All their numbers are hexadecimal. -/

namespace Font.OpenType

open Pdf.Syntax (hexValue?)

/-- Declares an enumeration, and an array of its values in order. -/
scoped macro doc:(docComment)? "enumeration " name:ident " where " values:ident+ : command => do
  let member (value : Lean.Ident) := Lean.mkIdent (name.getId ++ value.getId)
  let all := member (Lean.mkIdent `all)
  let members := values.map member
  `($[$doc:docComment]? inductive $name where $[| $values:ident]* deriving BEq, Inhabited, Repr
    def $all : Array $name := #[$members,*])

namespace Characters

/-- The hexadecimal numbers in a text. -/
def numbers (text : String) : Array UInt32 := Id.run do
  let mut found := #[]
  let mut number := 0
  let mut isInside := false
  for byte in text.toUTF8 do
    match hexValue? byte with
    | some digit =>
      number := number * 16 + digit.toUInt32
      isInside := true
    | none =>
      if isInside then found := found.push number
      number := 0
      isInside := false
  return if isInside then found.push number else found

/-- The rows of a table of hexadecimal numbers. -/
def rows (text : String) (width : Nat) : Array (Array UInt32) :=
  let numbers := numbers text
  .ofFn (n := numbers.size / width) fun row => numbers.extract (row * width) ((row + 1) * width)

end Characters

/-- The last of some numbers in order that isn't greater than `char`, or the first one. -/
def lastUpTo (starts : Array UInt32) (char : UInt32) : Nat :=
  find 0 starts.size
where
  find (low high : Nat) : Nat :=
    if low + 1 < high then
      let middle := (low + high) / 2
      if starts[middle]! ≤ char then find middle high else find low middle
    else low
  termination_by high - low

end Font.OpenType
