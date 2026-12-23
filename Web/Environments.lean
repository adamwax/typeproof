import Web.Buffer
import Web.Highlight

/-! Where environments begin and end in a source. -/

namespace Web.Environments

open Text (byteAt scan between)

/-- A `\begin{name}` or an `\end{name}`. -/
structure Mark where
  begins : Bool
  name : String
deriving BEq, Repr, Inhabited

/-- Every mark in a text that is not in a comment, the last one first. -/
partial def marks (text : String) (index : Nat := 0) (found : List Mark := []) : List Mark :=
  let start := scan text (fun byte => byte == 0x5C || byte == 0x25) index
  match byteAt text start with
  | 0x25 => marks text (scan text (· == 0x0A) start) found
  | 0x5C =>
    let stop := scan text (!Highlight.isLetter ·) (start + 1)
    let command := between text (start + 1) stop
    if stop = start + 1 then marks text (start + 2) found
    else if (command == "begin" || command == "end") && byteAt text stop == 0x7B then
      let closing := scan text (fun byte => byte == 0x7D || byte == 0x0A) stop
      let isWhole := byteAt text closing == 0x7D
      marks text closing
        (if isWhole then { begins := command == "begin", name := between text (stop + 1) closing } :: found else found)
    else marks text stop found
  | _ => found

/-- How many lines are read at a time on the way back through a text. -/
private def batch : Nat := 128

/-- The innermost environment that is open at a position. -/
def innermost? (buffer : Buffer) (position : Nat) : Option String :=
  let line := buffer.lineAt position
  go line (marks (buffer.slice (buffer.lineStart line) position)) 0
where
  /-- `ended` counts the environments that end between these marks and the position. -/
  walk (ended : Nat) : List Mark → Nat ⊕ String
    | [] => .inl ended
    | mark :: before =>
      if !mark.begins then walk (ended + 1) before
      else if ended = 0 then .inr mark.name
      else walk (ended - 1) before
  go (line : Nat) (marks : List Mark) (ended : Nat) : Option String :=
    match walk ended marks with
    | .inr name => some name
    | .inl ended =>
      if _more : line = 0 then none
      else
        let first := line - batch
        go first (Environments.marks (buffer.slice (buffer.lineStart first) (buffer.lineStart line))) ended
  termination_by line
  decreasing_by simp only [batch]; omega

/-- How many marks have no partner, if those that begin an environment, or else those that end one, come before theirs. -/
private def alone (beginsFirst : Bool) (marks : List Mark) : Nat :=
  (marks.foldl (init := (0, 0)) fun (waiting, alone) mark =>
    if mark.begins == beginsFirst then (waiting + 1, alone)
    else if waiting > 0 then (waiting - 1, alone)
    else (waiting, alone + 1)).2

/-- Whether the environment that begins from `start` to `stop` has its end already, whatever that calls it. -/
def hasEnd (buffer : Buffer) (start stop : Nat) : Bool :=
  let opened := alone false (marks (buffer.slice 0 start))
  let ended := alone true (marks (buffer.slice stop buffer.length)).reverse
  opened < ended

end Web.Environments
