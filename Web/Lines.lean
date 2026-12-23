import Latex.Prose
import Web.Buffer
import Web.Suggested

/-!
What the editor remembers about each line: a stable identity, how many rows it wraps to, what is open
where it starts, and how many words readers find in it.
-/

namespace Web

open Collab (WordCount)

structure LineInfo where
  id : Nat
  rows : Nat
  state : Highlight.State
  heading : Option Highlight.Heading
  words : WordCount
deriving Inhabited

structure LineTotal where
  lines : Nat
  rows : Nat
  headings : Nat
  /-- The level of the highest section, which is the least. -/
  level : Nat
  /-- The level of the last section. -/
  last : Option Nat
  words : WordCount
deriving BEq, Repr, Inhabited

instance : Measure LineInfo LineTotal where
  zero := { lines := 0, rows := 0, headings := 0, level := 9, last := none, words := {} }
  add a b := {
    lines := a.lines + b.lines
    rows := a.rows + b.rows
    headings := a.headings + b.headings
    level := min a.level b.level
    last := b.last <|> a.last
    words := a.words + b.words }
  measure info := {
    lines := 1
    rows := info.rows
    headings := if info.heading.isSome then 1 else 0
    level := (info.heading.bind (·.level)).getD 9
    last := info.heading.bind (·.level)
    words := info.words }

structure Lines where
  tree : Tree LineInfo LineTotal
  nextId : Nat
  columns : Nat
  language : Highlight.Language
deriving Inhabited

namespace Lines

open Highlight (State Language)

def none : LineTotal := Measure.zero LineInfo

/-- How many rows each of some lines takes that follow one another. The first starts at `start`. -/
def countRows (texts : Array String) (start : Nat) (suggested : Suggested) (columns : Nat) : Array Nat :=
  if suggested.struck.isEmpty then texts.map fun text => (Layout.rows text columns).size
  else (texts.foldl (init := (#[], start)) fun (counts, start) text =>
    let stop := start + text.length
    (counts.push ((ShownLine.of text (suggested.struckIn start stop)).rows columns).size, stop + 1)).1

def countWords (language : Language) (text : String) (state : State) : WordCount :=
  if language == .tex then .ofLine text state else {}

def describe (language : Language) (id rows : Nat) (text : String) (state : State) : LineInfo where
  id := id
  rows := rows
  state := state
  heading := if language == .tex then Highlight.heading text else .none
  words := countWords language text state

def build (language : Language) (columns : Nat) (buffer : Buffer) (firstId : Nat := 0) (suggested : Suggested := {}) : Lines :=
  let texts := buffer.lines 0 buffer.lineCount
  let rows := countRows texts 0 suggested columns
  let (infos, _) := texts.foldl (init := (Array.mkEmpty texts.size, ([] : State)))
    fun (infos, state) text =>
      (infos.push (describe language (firstId + infos.size) (rows.getD infos.size 1) text state),
        Highlight.after language text state)
  { tree := .ofArray infos, nextId := firstId + texts.size, columns, language }

/-- Wraps every line again for a new width. -/
def rewrap (lines : Lines) (columns : Nat) (buffer : Buffer) (suggested : Suggested := {}) : Lines :=
  let rows := countRows (buffer.lines 0 buffer.lineCount) 0 suggested columns
  let infos := lines.tree.toArray.mapIdx fun index info => { info with rows := rows.getD index 1 }
  { lines with tree := .ofArray infos, columns }

def lineCount (lines : Lines) : Nat := lines.tree.total.lines

def rowCount (lines : Lines) : Nat := lines.tree.total.rows

def words (lines : Lines) : WordCount := lines.tree.total.words

def find (lines : Lines) (reached : LineTotal → Bool) : LineTotal × LineInfo :=
  (lines.tree.find? reached none).getD (none, default)

def info (lines : Lines) (line : Nat) : LineInfo :=
  (lines.find (·.lines > line)).2

/-- What is known of `count` lines, starting with line `first`. -/
def infos (lines : Lines) (first count : Nat) : Array LineInfo :=
  lines.tree.foldRange (·.lines) first (first + count) (fun infos _ info => infos.push info) none #[]

/-- How many rows there are above line `line`. -/
def rowsBefore (lines : Lines) (line : Nat) : Nat :=
  if line ≥ lines.lineCount then lines.rowCount else (lines.find (·.lines > line)).1.rows

/-- The line that row `row` belongs to, and how many of its own rows come before that one. -/
def lineAtRow (lines : Lines) (row : Nat) : Nat × Nat :=
  let row := min row (lines.rowCount - 1)
  let before := (lines.find (·.rows > row)).1
  (before.lines, row - before.rows)

/-- How many headings there are up to line `line` and in it. -/
def headingsUpTo (lines : Lines) (line : Nat) : Nat :=
  let (before, info) := lines.find (·.lines > line)
  before.headings + if info.heading.isSome then 1 else 0

/-- Something that the outline lists. -/
structure Entry where
  line : Nat
  depth : Nat
  title : String
deriving BEq, Repr

/-- `count` headings, starting with number `first`. -/
def headings (lines : Lines) (first count : Nat) : Array Entry :=
  let top := lines.tree.total.level
  lines.tree.foldRange (·.headings) first (first + count) (init := #[]) (before := none) fun out before info =>
    match info.heading with
    | some { level, title } =>
      let depth := match level with
        | some level => level - top
        | .none => before.last.elim 0 (· - top + 1)
      out.push { line := before.lines, depth, title }
    | .none => out

def splitAt (tree : Tree LineInfo LineTotal) (line : Nat) :
    Tree LineInfo LineTotal × Tree LineInfo LineTotal :=
  match tree.split (·.lines > line) none with
  | (first, some info, rest) => (first, (Tree.leaf info).append rest)
  | (first, .none, rest) => (first, rest)

/-- How many lines to correct one by one before correcting all the rest in one go. -/
def settleLimit : Nat := 64

/--
Corrects what is open at the start of each line from `line` on, given that `state` is right for the
first of them. It stops at the first line that was already right.
-/
def settle (language : Language) (buffer : Buffer) (tree : Tree LineInfo LineTotal) (line : Nat)
    (state : State) : Nat → Tree LineInfo LineTotal
  | 0 =>
    let infos := tree.toArray
    let texts := buffer.lines line infos.size
    let rec go (index : Nat) (state : State) (infos : Array LineInfo) : Array LineInfo :=
      if inside : index < infos.size then
        if infos[index].state == state then infos
        else
          let text := texts.getD index ""
          go (index + 1) (Highlight.after language text state)
            (infos.set index { infos[index] with state, words := countWords language text state })
      else
        infos
    termination_by infos.size - index
    .ofArray (go 0 state infos)
  | limit + 1 =>
    match tree.popFirst with
    | (.none, _) => .empty
    | (some info, rest) =>
      if info.state == state then tree
      else
        let text := buffer.line line
        let next := Highlight.after language text state
        (Tree.leaf { info with state, words := countWords language text state }).append
          (settle language buffer rest (line + 1) next limit)

/--
Brings the table up to date after an edit. Lines `first` to `first + removed` of the old text became
lines `first` to `first + added` of `buffer`, and nothing else changed.
-/
def replace (lines : Lines) (buffer : Buffer) (first removed added : Nat) (suggested : Suggested := {}) : Lines :=
  let (before, rest) := splitAt lines.tree first
  let (old, after) := splitAt rest removed
  let old := old.toArray
  let state := (old[0]?.map (·.state)).getD []
  let texts := buffer.lines first added
  let rows := countRows texts (buffer.lineStart first) suggested lines.columns
  let (infos, state, nextId) := texts.foldl
    (init := (#[], state, lines.nextId)) fun (infos, state, nextId) text =>
      let (id, nextId) := match old[infos.size]? with
        | some info => (info.id, nextId)
        | .none => (nextId, nextId + 1)
      (infos.push (describe lines.language id (rows.getD infos.size 1) text state),
        Highlight.after lines.language text state, nextId)
  let after := settle lines.language buffer after (first + added) state settleLimit
  { lines with tree := (before.append (.ofArray infos)).append after, nextId }

/-- Counts the rows of some lines again, because something else is struck out in them now. -/
def recount (lines : Lines) (buffer : Buffer) (suggested : Suggested) (which : Array Nat) : Lines :=
  if settleLimit < which.size then lines.rewrap lines.columns buffer suggested
  else which.foldl (init := lines) fun lines line =>
    let rows := countRows #[buffer.line line] (buffer.lineStart line) suggested lines.columns
    let (before, rest) := splitAt lines.tree line
    match rest.popFirst with
    | (some info, after) => { lines with tree := (before.append (.leaf { info with rows := rows.getD 0 1 })).append after }
    | (.none, _) => lines

end Lines

end Web
