import Index.Options
import Index.Style

/-!
# Reading the raw index

For every `\index` in a document, LaTeX writes a line such as `\indexentry{key@text!subkey|encap}{12}`.
-/

namespace Index

open scoped Bib

/-- What an entry is about, on one of its levels. -/
structure Key where
  /-- What decides about its place. -/
  sort : ByteArray := .empty
  /-- What is written instead, unless it is empty. -/
  actual : ByteArray := .empty
deriving BEq, Inhabited

def Key.text (key : Key) : ByteArray := if key.actual.isEmpty then key.sort else key.actual

/-- What an entry does to a range of pages. -/
inductive RangeOperator where
  | opens | closes

structure Entry where
  /-- One key for each level. -/
  keys : Array Key
  range? : Option RangeOperator
  /-- The command around the page number. -/
  encap : ByteArray
  page : Page
  /-- Where the entry is from. -/
  file : ByteArray
  line : Nat
deriving Inhabited

/-- What stays the same during a run. -/
structure Setting where
  options : Options
  style : Style

/-- Reads an entry. If something is wrong with it, it fails with the reason. -/
private abbrev EntryM := ReaderT Setting <| ExceptT Message <| StateT Memory ReadM

/-! ## The line -/

private def maxKeyword : Nat := 1024
private def maxFirstArgument : Nat := 10240
private def maxSecondArgument : Nat := 99

/-- Reads the command at the start of an entry, up to its first argument. Blanks in it do not count. -/
private partial def scanKeyword (keyword : ByteArray := .empty) : EntryM ByteArray := do
  let some c ← peek | refuse ["Missing arguments -- need two (premature EOF).\n"]
  if c == '\n' then refuse ["Missing arguments -- need two (premature LFD).\n"]
  if c == (← read).style.argOpen && !keyword.isEmpty then return keyword
  if keyword.size == maxKeyword && !isBlank c then
    refuse ["Index keyword ", keyword, s!" too long (max {maxKeyword}).\n"]
  advance
  scanKeyword (if isBlank c then keyword else keyword.push c)

/-- Passes over the opening brace of the second argument. -/
private def openSecondArgument : EntryM Unit := do
  discard <| readWhile isBlank
  let some c ← peek | refuse ["Missing arguments -- need two (premature EOF).\n"]
  if c == '\n' then refuse ["Missing arguments -- need two (premature LFD).\n"]
  if c != (← read).style.argOpen then
    refuse ["No opening delimiter for second argument (illegal character `", ⟨#[c]⟩, "').\n"]
  advance

/-- Reads the first argument after the brace that opens it. `depth` more braces are open. -/
private partial def scanFirstArgument (text : ByteArray := .empty) (depth : Nat := 0) : EntryM ByteArray := do
  let { options, style } ← read
  let tooLong : Message := [s!"First argument too long (max {maxFirstArgument}).\n"]
  let some c := (← peek).filter fun _ => text.size < maxFirstArgument | refuse tooLong
  if c == '\n' then refuse ["Incomplete first argument (premature LFD).\n"]
  advance
  if c == style.quote || c == style.escape then
    let some quoted ← takeEscaped | refuse tooLong
    scanFirstArgument ((text.push c).push quoted) depth
  else if options.compressesBlanks && isBlank c then
    let isAfterBlank := text[text.size - 1]? == some ' '.toUInt8
    scanFirstArgument (if isAfterBlank || text.isEmpty then text else text.push ' ') depth
  else if c == style.argOpen then scanFirstArgument (text.push c) (depth + 1)
  else if c != style.argClose then scanFirstArgument (text.push c) depth
  else if depth > 0 then scanFirstArgument (text.push c) (depth - 1)
  else return text

/-- Reads the second argument after the brace that opens it. -/
private partial def scanSecondArgument (text : ByteArray := .empty) : EntryM ByteArray := do
  let close := (← read).style.argClose
  let some c := (← peek).filter fun _ => text.size < maxSecondArgument
    | refuse [s!"Second argument too long (max {maxSecondArgument}).\n"]
  if c == '\n' then refuse ["Incomplete second argument (premature LFD).\n"]
  advance
  if c == close then return text
  if !isBlank c then return ← scanSecondArgument (text.push c)
  discard <| readWhile isBlank
  let isAtEnd := (← isNext close) || (← isNext '\n')
  if !text.isEmpty && !isAtEnd then
    refuse ["Illegal space within numerals in second argument.\n"]
  scanSecondArgument text

/-- Checks that nothing else is in the line. -/
private def scanEnd : EntryM Unit := do
  discard <| readWhile isBlank
  let c := (← peek).getD '\n'
  if c != '\n' then
    refuse ["No closing delimiter for second argument (illegal character `", ⟨#[c]⟩, "').\n"]

/-! ## The first argument -/

/-- What a field of the first argument is. It follows from the character before it. -/
private inductive FieldKind where
  | level | actual | encap
deriving BEq

private structure Field where
  kind : FieldKind
  text : ByteArray := .empty

/-- What kind of field starts after a character. A style can give the same one two meanings. -/
private def Style.fieldKind? (style : Style) (c : UInt8) : Option FieldKind :=
  if c == style.encap then some .encap
  else if c == style.actual then some .actual
  else if c == style.level then some .level
  else none

private def maxLevels : Nat := 3

/-- Whether a field of some kind can come after others. A second text for a level takes the place of the first, but it needs a
style in which the character before it could start a new level, too. -/
private def Style.canFollow (style : Style) (fields : Array Field) (last kind : FieldKind) : Bool :=
  last != .encap && match kind with
    | .level => (fields.filter (·.kind == .level)).size + (if last == .level then 1 else 0) < maxLevels
    | .actual => last != .actual || style.level == style.actual
    | .encap => true

/-- Splits the first argument into its fields. `fields` are those before `field`, which goes on at a position. -/
private partial def splitFields (setting : Setting) (argument : ByteArray) (position : Nat := 0) (fields : Array Field := #[])
    (field : Field := { kind := .level }) : Except Message (Array Field) := do
  let { options, style } := setting
  let add (count : Nat) (text : ByteArray) :=
    splitFields setting argument (position + count) fields { field with text := field.text ++ text }
  let finished (_ : Unit) : Array Field :=
    let { text, .. } := field
    let endsInBlank := options.compressesBlanks && text[text.size - 1]? == some ' '.toUInt8
    fields.push (if endsInBlank then { field with text := text.extract 0 (text.size - 1) } else field)
  let some c := argument[position]? | return finished ()
  let next := argument.extract (position + 1) (position + 2)
  -- A style can also give one of these a meaning that comes first here.
  let isQuoting := position > 0 || c != style.actual && c != style.encap
  if c == style.quote && isQuoting then add 2 next
  else if c == style.escape && isQuoting then
    if next == ⟨#[style.quote]⟩ || next == ⟨#[style.escape]⟩ then add 2 (⟨#[c]⟩ ++ next) else add 1 ⟨#[c]⟩
  else if let some kind := style.fieldKind? c then
    unless style.canFollow fields field.kind kind do
      refuse ["Extra `", ⟨#[c]⟩, s!"' at position {position + 1} of first argument.\n"]
    splitFields setting argument (position + 1) (finished ()) { kind }
  else if options.compressesBlanks && c == ' ' && field.text.isEmpty then add 1 .empty
  else add 1 ⟨#[c]⟩

/-- The keys of an entry. Levels at the end that have nothing in them do not count. -/
private def keysOf (fields : Array Field) : Except Message (Array Key) := do
  let mut keys : Array Key := #[]
  for { kind, text } in fields do
    match kind with
    | .level => keys := keys.push { sort := text }
    | .actual => keys := keys.modify (keys.size - 1) ({ · with actual := text })
    | .encap => pure ()
  while keys.back?.any (· == {}) do keys := keys.pop
  if keys.isEmpty || keys.any (·.sort.isEmpty) then refuse ["Illegal null field.\n"]
  return keys

private def rangeOperator? (style : Style) (encap : ByteArray) : Option RangeOperator :=
  if encap[0]? == some style.rangeOpen then some .opens
  else if encap[0]? == some style.rangeClose then some .closes
  else none

/-! ## Entries -/

/-- Reads an entry up to the end of its line. -/
private def scanEntry : EntryM Entry := do
  let { name := file, lines, .. } ← getThe Source
  let setting@{ style, .. } ← read
  let keyword := untilNull (← scanKeyword)
  if keyword != style.keyword then refuse ["Unknown index keyword ", keyword, ".\n"]
  advance
  let argument := untilNull (← scanFirstArgument)
  openSecondArgument
  let pageText := untilNull (← scanSecondArgument)
  scanEnd
  let fields ← splitFields setting argument
  let keys ← keysOf fields
  let encap := ((fields.find? (·.kind == .encap)).map (·.text)).getD .empty
  let range? := rangeOperator? style encap
  let page ← modifyGetThe Memory (Page.read style.pageCompositor style.precedence pageText)
  return {
    keys, range?, file
    encap := if range?.isSome then encap.extract 1 encap.size else encap
    page := ← page
    line := lines + 1 }

/-- What the files of a raw index have in them. -/
structure RawIndex where
  entries : Array Entry := #[]
  rejected : Nat := 0
  memory : Memory := #[]

/-- Reads the rest of a file. `accepted` entries of it have been read. -/
private partial def scanEntries (setting : Setting) (index : RawIndex) (accepted : Nat := 0) : ReadM RawIndex := do
  discard <| readWhile isSpace
  if (← peek).isNone then return index
  let (entry?, memory) ← (scanEntry.run setting).run.run index.memory
  match entry? with
  | .ok entry =>
    skipLine
    progress accepted 1000
    scanEntries setting { index with entries := index.entries.push entry, memory } (accepted + 1)
  | .error message =>
    let { name, lines, .. } ← get
    complain ["!! Input index error (file = ", name, s!", line = {lines + 1})"] message
    skipLine
    scanEntries setting { index with rejected := index.rejected + 1, memory } accepted

private def countEntries (accepted rejected : Nat) : String :=
  s!"({accepted} entries accepted, {rejected} rejected).\n"

/-- Reads the files of a raw index. -/
def readRawIndex (setting : Setting) (sources : List Source) : IndexM RawIndex := do
  let mut index : RawIndex := {}
  for source in sources do
    say ["Scanning input file ", source.name, "..."]
    let (after, _) ← (scanEntries setting index).run source
    say [s!"done {countEntries (after.entries.size - index.entries.size) (after.rejected - index.rejected)}"]
    index := after
  if sources.length > 1 then
    say [s!"Overall {sources.length} files read {countEntries index.entries.size index.rejected}"]
  return index

end Index
