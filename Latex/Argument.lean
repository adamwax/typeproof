import Web.Highlight

/-! Finds the arguments of a command in a source file. -/

namespace Latex

open Web.Highlight (isLetter)
open Web.Text (byteAt scan between)

/-- What is between the braces or brackets of an argument, as byte offsets. -/
structure Argument where
  start : Nat
  stop : Nat
  /-- Where what follows the argument starts. -/
  next : Nat

namespace Argument

def of (text : String) (argument : Argument) : String := between text argument.start argument.stop

/-- The longest argument that is read, in bytes. A brace that is still missing should not lead through the whole file. -/
private def longest : Nat := 4000

private def isBlankOrEnd (byte : UInt8) : Bool := byte == 0x0A || 0x20 < byte

/-- The next place that is not blank, or `index` itself if there is an empty line before it. -/
def skipBlanks (text : String) (index : Nat) : Nat :=
  let next := scan text (0x20 < ·) index
  let lineEnd := scan text isBlankOrEnd index
  if scan text isBlankOrEnd (lineEnd + 1) < next then index else next

/-- A line up to its comment, if it has one. -/
def withoutComment (line : String) : String :=
  between line 0 (comment 0)
where
  comment (index : Nat) : Nat :=
    let next := scan line (fun byte => byte == 0x5C || byte == 0x25) index
    if inside : byteAt line next == 0x5C ∧ index ≤ next ∧ next < line.utf8ByteSize then comment (next + 2) else next
  termination_by line.utf8ByteSize - index

/-- Where the `mark` is that closes an argument, looking from `index` on. -/
private partial def closing? (text : String) (mark : UInt8) (limit index : Nat) (depth : Nat := 0) : Option Nat :=
  let index := scan text (fun byte => byte == 0x5C || byte == 0x25 || byte == 0x7B || byte == 0x7D || byte == mark) index
  if text.utf8ByteSize ≤ index || limit < index then none
  else
    let byte := byteAt text index
    if byte == 0x5C then closing? text mark limit (index + 2) depth
    else if byte == 0x25 then closing? text mark limit (scan text (· == 0x0A) index) depth
    else if byte == mark && depth = 0 then some index
    else if byte == 0x7B then closing? text mark limit (index + 1) (depth + 1)
    else if byte == 0x7D then if depth = 0 then none else closing? text mark limit (index + 1) (depth - 1)
    else closing? text mark limit (index + 1) depth

private def argument? (opening mark : UInt8) (text : String) (index : Nat) : Option Argument := do
  let start := skipBlanks text index
  guard (byteAt text start == opening)
  let stop ← closing? text mark (start + longest) (start + 1)
  return { start := start + 1, stop, next := stop + 1 }

/-- The argument in braces that comes next. -/
def braces? : String → Nat → Option Argument := argument? 0x7B 0x7D

/-- The argument in brackets that comes next. -/
def brackets? : String → Nat → Option Argument := argument? 0x5B 0x5D

/-- The command that comes next, in braces or without them. -/
def command? (text : String) (index : Nat) : Option Argument := do
  let argument := braces? text index
  let start := skipBlanks text (argument.elim index (·.start))
  guard (byteAt text start == 0x5C)
  let stop := scan text (!isLetter ·) (start + 1)
  guard (start + 1 < stop)
  return { start, stop, next := argument.elim stop (·.next) }

def skipStar (text : String) (index : Nat) : Nat := if byteAt text index == 0x2A then index + 1 else index

def skipBrackets (text : String) (index : Nat) : Nat := (brackets? text index).elim index (·.next)

/-- Where reading goes on after up to `count` arguments in braces. -/
def skipBraces (text : String) (index : Nat) : (count : Nat) → Nat
  | 0 => index
  | count + 1 => match braces? text index with
    | some argument => skipBraces text argument.next count
    | none => index

end Argument

end Latex
