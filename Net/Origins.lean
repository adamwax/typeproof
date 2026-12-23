import Std.Data.HashMap

/-!
# Where in the document an index entry comes from

makeindex says where a mistake is, but that is a line in a file that LaTeX wrote, which means nothing to the author. With the
option `--sources`, `leantex` notes where each `\write` in a document was. From these notes comes one more line for a
complaint:

    !! Input index error (file = main.idx, line = 3):
       -- Extra `@' at position 4 of first argument.
       -- chapters/intro.tex, line 12: Nothing is \index{a@b@c}
-/

namespace Net.Origins

/-- Where a `\write` was. -/
structure Origin where
  /-- The size that the file had before it. -/
  offset : Nat
  /-- The file in the project, as TeX names it. -/
  source : String
  line : Nat
  /-- The byte in that line at which the command ends. -/
  column : Nat

/-- Where what a file has in it comes from, by the notes of `leantex`. -/
def find (notes file : String) : Array Origin :=
  (notes.splitOn "\n").toArray.filterMap fun note => do
    let [name, offset, source, line, column] := note.splitOn "\t" | none
    guard (name == file)
    return { offset := ← offset.toNat?, source, line := ← line.toNat?, column := ← column.toNat? }

/-- The line of the raw index that a complaint is about, if this is its first line. -/
private def entry? (line : String) : Option Nat := do
  guard (line.startsWith "!! Input index error (" || line.startsWith "## Warning (input = ")
  let _ :: number :: _ := line.splitOn ", line = " | none
  (number.takeWhile Char.isDigit).copy.toNat?

def hasComplaints (transcript : String) : Bool :=
  (transcript.splitOn "\n").any fun line => (entry? line).isSome

/-- The lines of a file, without the bytes that end them. -/
def linesOf (bytes : ByteArray) : Array ByteArray :=
  let (lines, start) := bytes.size.fold (init := (#[], 0)) fun k _ (lines, start) =>
    if bytes[k]! == '\n'.toUInt8 then (lines.push (bytes.extract start k), k + 1) else (lines, start)
  lines.push (bytes.extract start bytes.size)

/-- Where what a file has at some offset comes from. -/
def at? (origins : Array Origin) (offset : Nat) : Option Origin := (origins.filter (·.offset ≤ offset)).back?

/-- Says where an origin is in a file with these `lines`. Like TeX, it shows what comes before that in the line, or the end of it if that is
long. -/
def Origin.describe (origin : Origin) (lines : Array ByteArray) : String :=
  let line := (lines[origin.line - 1]?).getD .empty
  let read := (String.fromUTF8Lossy (line.extract 0 (origin.column + 1))).trimAscii.copy
  let shown := if read.length > 60 then s!"...{read.takeEnd 57}" else read
  s!"{origin.source.dropPrefix "./"}, line {origin.line}: {shown}"

/-- Adds to a transcript of makeindex where the entries are that it complains about. `raw` is the index that it has read,
`origins` says where that comes from, and `sources` has the lines of those files. -/
def explain (transcript : String) (raw : ByteArray) (origins : Array Origin)
    (sources : Std.HashMap String (Array ByteArray)) : String :=
  let starts := (linesOf raw).foldl (init := #[0]) fun starts line => starts.push (starts.back! + line.size + 1)
  let origin? (entry : Nat) : Option Origin := do at? origins (← starts[entry - 1]?)
  let rec go : List String → List String
    | first :: message :: rest =>
      match (entry? first).bind origin? with
      | some origin => first :: message :: s!"   -- {origin.describe (sources.getD origin.source #[])}" :: go rest
      | none => first :: go (message :: rest)
    | lines => lines
  "\n".intercalate (go (transcript.splitOn "\n"))

end Net.Origins
