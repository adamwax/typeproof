import Collab.Index
import Latex.Readable
import Std.Data.HashMap
import Web.Text

/-! Reads a BibTeX database for what tells its entries apart. Unlike `Bib`, this does not mind an entry that someone is
still writing. -/

namespace Latex

open Collab (Publication)
open Web.Text (byteAt scan between)

namespace Bibliography

private def isBlank (byte : UInt8) : Bool := byte ≤ 0x20

private def skipBlanks (text : String) (index : Nat) : Nat := scan text (!isBlank ·) index

/-- Whether a byte ends the name of an entry, of a field or of an abbreviation. -/
private def endsName (byte : UInt8) : Bool :=
  match byte with
  | 0x22 | 0x23 | 0x25 | 0x27 | 0x28 | 0x29 | 0x2C | 0x3D | 0x7B | 0x7D => true
  | _ => isBlank byte

/-- The closing brace for one that is open before the byte offset `index`, or the `mark` that comes up outside of all
braces before that. -/
private partial def closing? (text : String) (index : Nat) (mark : UInt8 := 0x7D) (depth : Nat := 0) : Option Nat :=
  let index := scan text (fun byte => byte == 0x7B || byte == 0x7D || byte == mark) index
  if index ≥ text.utf8ByteSize then none
  else
    let byte := byteAt text index
    if byte == mark && depth = 0 then some index
    else if byte == 0x7B then closing? text (index + 1) mark (depth + 1)
    else if byte == 0x7D then if depth = 0 then none else closing? text (index + 1) mark (depth - 1)
    else closing? text (index + 1) mark depth

/-- What strings are abbreviated, by names in small letters. -/
private abbrev Abbreviations := Std.HashMap String String

/-- Reads the value of a field, which can have several parts with a `#` in between, and returns where it ends. -/
private partial def value? (text : String) (known : Abbreviations) (index : Nat) (before : String := "") :
    Option (String × Nat) := do
  let start := skipBlanks text index
  let first := byteAt text start
  let (part, stop) ←
    if first == 0x7B then (closing? text (start + 1)).map fun stop => (between text (start + 1) stop, stop + 1)
    else if first == 0x22 then (closing? text (start + 1) first).map fun stop => (between text (start + 1) stop, stop + 1)
    else
      let stop := scan text endsName start
      let name := between text start stop
      if start == stop then none else some (known.getD name.toLower name, stop)
  let next := skipBlanks text stop
  if byteAt text next == 0x23 then value? text known (next + 1) (before ++ part) else return (before ++ part, next)

/-- Reads the fields up to the end of an entry, and returns where that is. An entry that breaks off keeps those before. -/
private partial def fields (text : String) (known : Abbreviations) (index : Nat)
    (found : List (String × String) := []) : List (String × String) × Nat :=
  let start := scan text (fun byte => !isBlank byte && byte != 0x2C) index
  let stop := scan text endsName start
  let equals := skipBlanks text stop
  if start == stop || byteAt text equals != 0x3D then (found, start)
  else match value? text known (equals + 1) with
    | some (value, next) => fields text known next (((between text start stop).toLower, value) :: found)
    | none => (found, equals)

/-- The names in a list of authors. -/
private def people (authors : String) : List String :=
  let (names, name, _) := (authors.splitOn " ").foldl (init := (([] : List (List String)), ([] : List String), (0 : Int)))
    fun (names, name, depth) word =>
      if depth = 0 && word.toLower == "and" then (name :: names, [], 0)
      else
        let depth := word.foldl (init := depth) fun depth c => if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth
        (names, if word.isEmpty then name else word :: name, depth)
  ((name :: names).reverse.map fun name => " ".intercalate name.reverse).filter (!·.isEmpty)

/-- The last name in a name, together with a `van` or `de la` before it. -/
private def lastName (name : String) : String :=
  match name.splitOn "," with
  | last :: _ :: _ => readable last
  | _ =>
    if name.endsWith "}" then
      -- Braces keep the name of an institution whole.
      readable <| "{".intercalate (name.splitOn "{" |>.drop 1)
    else
      let words := (name.splitOn " ").filter (!·.isEmpty)
      let (before, last) := (words.dropLast, words.getLastD "")
      let particles := (before.reverse.takeWhile fun word => (word.toList.head?).any Char.isLower).reverse
      readable (" ".intercalate (particles ++ [last]))

/-- How many authors are named. -/
private def most : Nat := 8

private def authorsOf (authors : String) : String :=
  let names := people ((authors.replace "\n" " ").replace "\t" " ")
  let named := (names.take most).map fun name => if name == "others" then "others" else lastName name
  ", ".intercalate named ++ if most < names.length then " and others" else ""

private def publication (key : String) (fields : List (String × String)) : Publication :=
  let field (names : List String) : String := (names.findSome? (fields.lookup ·)).getD ""
  { key
    author := authorsOf (field ["author", "editor"])
    title := shortened (readable (field ["title", "booktitle"])) 200
    year := ((readable (field ["year", "date"])).take 4).copy }

/-- An entry of a database as it is written. -/
structure Entry where
  key : String
  /-- The names of its fields, in small letters, and what they have. -/
  fields : List (String × String)
  /-- The byte offsets at which its key starts and at which the entry ends. -/
  start : Nat
  stop : Nat

/-- The entries of a database as they are written. -/
partial def read (text : String) : Array Entry :=
  go 0 ∅ #[]
where
  go (index : Nat) (known : Abbreviations) (found : Array Entry) : Array Entry :=
    let start := scan text (· == 0x40) index + 1
    if start ≥ text.utf8ByteSize then found
    else
      let stop := scan text endsName start
      let opening := skipBlanks text stop
      if byteAt text opening != 0x7B && byteAt text opening != 0x28 then go stop known found
      else match (between text start stop).toLower with
        | "comment" | "preamble" => go stop known found
        | "string" =>
          let (fields, next) := fields text known (opening + 1)
          go next (known.insertMany fields) found
        | _ =>
          let first := skipBlanks text (opening + 1)
          let last := scan text (fun byte => isBlank byte || byte == 0x2C || byte == 0x7D) first
          let (fields, next) := fields text known last
          let key := between text first last
          go next known (if key.isEmpty || key.contains '=' then found else found.push { key, fields, start := first, stop := next })

/-- What tells the entries of a database apart. -/
def entries (text : String) : Array Publication :=
  (read text).map fun { key, fields, .. } => publication key fields

end Bibliography

end Latex
