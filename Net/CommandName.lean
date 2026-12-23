import Collab.Document.Variant
import Latex.Common
import Web.Highlight

/-!
Who is in the middle of a command. On the way to `\emph`, there is `\em`, and on the way to `\begin{itemize}`, there is
`\begin{it}`. Both turn the rest of the page italic. On the way to `\section`, there are six commands that nobody knows. So LaTeX
only gets to see a name once it is complete. If it stumbles even then, it gets everything but the command that is to blame.
-/

namespace Net.CommandName

open Collab
open Web.Highlight (State after isSpecial readToken roleOf)
open Web.Text (byteAt between)

/-- How long someone can stop in the middle of a name before LaTeX sees it all the same, in milliseconds. -/
def longestPause : Nat := 500

/-- How many characters a name can have. -/
private def longest : Nat := 100

/-- The name that a place is in or right behind, without its backslash. That of an environment starts with `begin{` or `end{`.
Packages have names with an `@`. -/
def around? (text : Text) (place : Nat) : Option Span :=
  let before := (text.slice { start := place - longest, stop := place }).toList.reverse
  let after := (text.slice { start := place, stop := place + longest }).toList
  let name? (opening : String) (isInName : Char → Bool) : Option Span := do
    let letters := (before.takeWhile isInName).length
    let rest ← opening.toList.reverse.isPrefixOf? (before.drop letters)
    guard ((rest.takeWhile (· == '\\')).length % 2 == 1)
    return { start := place - letters - opening.length, stop := place + (after.takeWhile isInName).length }
  let isInBraces (char : Char) : Bool := !char.isWhitespace && !"{}\\%".contains char
  name? "" (fun char => char.isAlpha || char == '@') <|> name? "begin{" isInBraces <|> name? "end{" isInBraces

/-- How far back to read to know what is open somewhere. An empty line ends formulas and arguments. -/
private def longestParagraph : Nat := 5000

/-- What is open at a place. -/
private def openAt (text : Text) (place : Nat) : State :=
  let before := text.slice { start := place - longestParagraph, stop := place }
  (before.splitOn "\n").foldl (init := []) fun state line => after .tex line state

private def signs : Std.HashSet String := .ofArray <| (Latex.common.filter (·.prints != "")).map (·.name)

/-- Whether a name is that of a sign in a formula, such as `\alpha`. People want to see it even if they go on typing the name. -/
private def isSign (text : Text) (name : Span) : Bool :=
  signs.contains s!"\\{text.slice name}" && roleOf (openAt text name.start) == .math

/-- The first of the edits with which someone is typing a name, as the revision that it has made. `edits` are all by the same
person. Whatever brings more than one character at once is complete, such as a choice from a list. What is right before the
backslash belongs to it if that alone would be an error, as in `$\alpha`. -/
def firstEdit? (text : Text) (edits : List Placed) : Option Revision := do
  let small? : Placed → Option Span
    | { spans := [span], .. } => if span.length ≤ 1 then some span else none
    | _ => none
  let name ← around? text (← small? (← edits.getLast?)).stop
  guard (!isSign text name)
  let before := (text.slice { start := name.start - 1 - longest, stop := name.start - 1 }).toList.reverse
  let start := name.start - 1 - (before.takeWhile ("${^_&#".contains ·)).length
  let own := edits.reverse.takeWhile fun edit =>
    (small? edit).any fun span => start ≤ span.start && span.start ≤ name.stop
  own.getLast?.map (·.revision)

/-! ### What LaTeX stumbles over -/

/-- What has been read of a stretch of text: the last command, group or formula in it, and whether that is complete. -/
private structure Reading where
  /-- Where that starts, in characters. -/
  start? : Option Nat := none
  /-- The line that it ends in, and where, in bytes. What follows right there in braces belongs to it. -/
  stop : Nat × Nat := (0, 0)
  /-- How many braces are open. -/
  depth : Nat := 0
  state : State
  isOpen : Bool := false

/-- Reads a line on from the byte `index`. It has a `number`, and starts after `offset` characters. `around` is what was open
before all of it. -/
private partial def Reading.read (reading : Reading) (around : State) (line : String) (number offset : Nat) (index : Nat := 0)
    (pending : Option Latex.Signature := none) : Reading :=
  if line.utf8ByteSize ≤ index then reading else
    let { start?, stop, depth, state, isOpen } := reading
    let first := byteAt line index
    let next := readToken (fun _ _ _ => ()) line index state pending ()
    let depth := if first == 0x7B then depth + 1 else if first == 0x7D then depth - 1 else depth
    let goesOn := isOpen || start?.isSome && stop == (number, index) && (first == 0x7B || first == 0x5B)
    let start? := if goesOn || !isSpecial first then start? else some (offset + (between line 0 index).length)
    let stop := if goesOn || isSpecial first then (number, next.index) else stop
    let isOpen := depth != 0 || next.state != around || next.pending.any (!·.arguments.isEmpty)
    { start?, stop, depth, state := next.state, isOpen : Reading }.read around line number offset next.index next.pending

/-- The edits by one person that LaTeX stumbles over, as far as their text tells: those with a command, a group or a formula that
is not complete, wherever they have left it, or else those with the last one of these. -/
def suspects (text : Text) (edits : List Placed) : List Revision :=
  let spans := (edits.flatMap (·.spans)).mergeSort (·.start ≤ ·.start)
  let join (span : Span) : List Span → List Span
    | next :: rest =>
      if next.start ≤ span.stop then { span with stop := max span.stop next.stop } :: rest else span :: next :: rest
    | [] => [span]
  let stretches := spans.foldr join []
  let readings := stretches.map fun stretch =>
    let around := openAt text stretch.start
    let lines := (text.slice stretch).splitOn "\n"
    let ({ start?, isOpen, .. }, _) := lines.zipIdx.foldl (init := (({ state := around } : Reading), stretch.start))
      fun (reading, offset) (line, number) => (reading.read around line number offset, offset + line.length + 1)
    (stretch, start?, isOpen)
  let last? := edits.getLast?.bind (·.spans.head?)
  let isAnyOpen := readings.any fun (_, _, isOpen) => isOpen
  let isToBlame (span : Span) : Bool := readings.any fun (stretch, start?, isOpen) =>
    (if isAnyOpen then isOpen else last?.any fun last => stretch.start ≤ last.start && last.start ≤ stretch.stop) &&
      start?.any fun start => span.start ≤ stretch.stop && start < max span.stop (span.start + 1)
  (edits.filter (·.spans.any isToBlame)).map (·.revision)

end Net.CommandName
