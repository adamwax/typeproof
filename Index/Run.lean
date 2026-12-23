import Index.Output
import Tex.Files

/-!
# A run of the program

This does what TeX Live's `makeindex` does, for the same arguments.
-/

namespace Index

open Tex (FileAccess)
open scoped Bib

/-- What a run leaves, besides files. -/
structure Outcome where
  /-- Why there is no index. -/
  problem? : Option String := none
  /-- What goes to the standard output. This is the index if the raw one came from the standard input. -/
  output : ByteArray := .empty
  /-- What goes to the standard error output. -/
  terminal : ByteArray

/-! ## The command line -/

private def usage : String :=
  "Usage: makeindex [-ilqrcgLT] [-s sty] [-o ind] [-t log] [-p num] [idx0 idx1 ...]\n"

private def banner : String :=
  "This is makeindex, version 2.18 (leanindex).\n"

/-- What the first page has to be after the last page of the document. -/
private inductive Parity where
  | any | odd | even

private structure Command where
  options : Options := {}
  isQuiet : Bool := false
  readsStdin : Bool := false
  /-- The names of files that are there. -/
  inputs : Array String := #[]
  style? : Option String := none
  output? : Option String := none
  transcript? : Option String := none
  firstPage? : Option String := none
  /-- How to find the number of the first page in the log of TeX. -/
  parity? : Option Parity := none

/-- A name without its extension, if it has one. A dot at the start does not count. -/
private def withoutExtension? (name : String) : Option String := do
  let parts := name.splitOn "."
  guard !(parts.getLastD "").contains '/'
  let stem := ".".intercalate parts.dropLast
  guard !stem.isEmpty
  return stem

/-- The name of the first raw index without its extension. The other files are called the same by default. -/
private def Command.stem? (command : Command) : Option String :=
  command.inputs[0]?.map fun name => (withoutExtension? name).getD name

/-- Where the index goes. It is the standard output if the raw one comes from the standard input. -/
private def Command.index? (command : Command) : Option String := command.output?.or (command.stem?.map (s!"{·}.ind"))

private def Command.log? (command : Command) : Option String := command.transcript?.or (command.stem?.map (s!"{·}.ilg"))

/-- Fails with what is wrong with the arguments. -/
private abbrev CommandM := ExceptT String IO

/-- The first of some files that is there. -/
private def existing? (files : FileAccess) (names : List String) : IO (Option String) :=
  names.findM? fun name => return (← files.read name).isSome

private def Command.addInput (command : Command) (files : FileAccess) (name : String) : CommandM Command := do
  let names := if (withoutExtension? name).isSome then [name] else [name, s!"{name}.idx"]
  let some found ← existing? files names
    | throw (if names.length == 1 then s!"Input index file {name} not found."
        else s!"Couldn't find input index file {name} nor {name}.idx.")
  return { command with inputs := command.inputs.push found }

private def Command.setStyle (command : Command) (files : FileAccess) (name : String) : CommandM Command := do
  let names := if name.endsWith ".ist" then [name] else [s!"{name}.ist", name]
  let some found ← existing? files names | throw s!"Index style file {name} not found."
  return { command with style? := some found }

private def Command.setFirstPage (command : Command) (page : String) : Command :=
  let parity? := match page with
    | "any" => some .any
    | "odd" => some .odd
    | "even" => some .even
    | _ => command.parity?
  { command with firstPage? := some page, parity? }

/-- Reads the arguments. Those that start with `-` have options, each of one letter. A `-` alone is the end of them. -/
private partial def Command.read (command : Command) (files : FileAccess) : List String → CommandM Command
  | [] => return command
  | argument :: rest => do
    match argument.toList with
    | ['-'] => return command
    | '-' :: letters => readOptions command files letters rest
    | _ => (← command.addInput files argument).read files rest
where
  /-- Reads the options in one argument. Their values are in the next arguments. -/
  readOptions (command : Command) (files : FileAccess) : List Char → List String → CommandM Command
    | [], arguments => command.read files arguments
    | letter :: letters, arguments => do
      let { options, .. } := command
      let set (command : Command) := readOptions command files letters arguments
      let setValue (what : String) (use : String → CommandM Command) := do
        let value :: rest := arguments | throw s!"Expected -{letter} <{what}>"
        readOptions (← use value) files letters rest
      match letter with
      | 'i' => set { command with readsStdin := true }
      | 'q' => set { command with isQuiet := true }
      | 'c' => set { command with options := { options with compressesBlanks := true } }
      | 'l' => set { command with options := { options with ignoresBlanks := true } }
      | 'r' => set { command with options := { options with joinsPages := false } }
      | 'g' => set { command with options := { options with isGerman := true } }
      | 'L' => set { command with options := { options with usesLocale := true } }
      | 'T' => set { command with options := { options with isThai := true } }
      | 's' => setValue "stylefile" (command.setStyle files)
      | 'o' => setValue "ind" fun name => return { command with output? := some name }
      | 't' => setValue "logfile" fun name => return { command with transcript? := some name }
      | 'p' => setValue "num" fun page => return command.setFirstPage page
      | _ => throw s!"Unknown option -{letter}."

/-! ## The first page -/

/-- The last page number in the log of TeX, which has each page in brackets. -/
private partial def lastPage? (log : ByteArray) (position : Nat) : Option ByteArray :=
  if log[position]? == some '['.toUInt8 && (log[position + 1]?).any Bib.isNumeric then
    some (log.extract (position + 1) (Bib.skipWhile log Bib.isNumeric log.size (position + 1)))
  else if position == 0 then none
  else lastPage? log (position - 1)

/-- The digits of a number. A negative one has a single digit, which is wrong. -/
private partial def digits (number : Int32) : ByteArray :=
  if number < 10 then ⟨#[number.toInt8.toUInt8 + '0']⟩ else digits (number / 10) ++ digits (number % 10)

/-- The next page of some kind. What is before the digits stays. -/
private def nextPage (page : ByteArray) (parity : Parity) : ByteArray :=
  let last := page.toList.reverse.takeWhile Bib.isNumeric |>.reverse
  let next := last.foldl (fun value c => value * 10 + .ofNat (c - '0').toNat) (0 : Int32) + 1
  let isRight := match parity with
    | .any => true
    | .odd => next % 2 != 0
    | .even => next % 2 == 0
  page.extract 0 (page.size - last.length) ++ digits (if isRight then next else next + 1)

/-! ## Files -/

/-- Whether TeX Live lets programs write to a file. It has to be below the current folder, and nothing on the way to it may
be hidden. -/
private def isSafe (name : String) : Bool :=
  let parts := name.splitOn "/"
  !name.startsWith "/" && !(parts.getLastD "").startsWith "." && parts.all fun part => part == "." || !part.startsWith "."

/-- Makes an empty file. -/
private def create (files : FileAccess) (what name : String) : CommandM Unit := do
  let problem := s!"Can't create {what} file {name}."
  unless isSafe name do throw s!"\nmakeindex: Not writing to {name} (openout_any = p; no extended check).\n{problem}"
  unless (← (files.write name .empty).toBaseIO) matches .ok _ do throw problem

/-- Does the rest of the work. It fails with a reason that goes to the terminal only. -/
private abbrev RunM := ExceptT String <| StateT Transcript IO

private def report {α : Type} (action : IndexM α) : RunM α := modifyGet action.run

private def readSource (files : FileAccess) (name : String) : IO Source :=
  return .of name ((← files.read name).getD .empty)

/-- The number for the first page, if one is asked for. -/
private def findFirstPage (files : FileAccess) (command : Command) : RunM (Option ByteArray) := do
  let some parity := command.parity? | return command.firstPage?.map String.toUTF8
  let some stem := command.stem? | return command.firstPage?.map fun page => nextPage page parity
  let some pages ← files.read s!"{stem}.log" | throw s!"Source log file {stem}.log not found."
  let page? := lastPage? pages (pages.size - 1)
  if page?.isNone then report (log [s!"Couldn't find any page number in {stem}.log...ignored\n"])
  return page?.map (nextPage · parity)

private def readStyle (files : FileAccess) (command : Command) : RunM Style := do
  -- With one raw index, there can be a style of the same name.
  let own? := if command.inputs.size == 1 && !command.readsStdin then command.stem?.map (s!"{·}.mst") else none
  let some name ← (command.style?.or <$> existing? files own?.toList) | return {}
  report (Style.read { ← readSource files name with name := ← files.pathInTexLive name })

private def makeIndex (files : FileAccess) (stdin : IO ByteArray) (command : Command) : RunM ByteArray := do
  let { options, inputs, .. } := command
  let firstPage? ← findFirstPage files command
  unless inputs.isEmpty do report (say [banner])
  let style ← readStyle files command
  if options.isGerman && style.quote == '"' then
    let what := if inputs.isEmpty then "ignored" else "invalid"
    throw s!"Option -g {what}, quote character must be different from '\"'."
  if inputs.isEmpty then report (say [banner])
  let mut sources ← inputs.toList.mapM fun name => readSource files name
  if command.readsStdin || inputs.isEmpty then sources := sources ++ [.of "stdin" (← stdin)]
  let setting := { options, style }
  let { entries, .. } ← report (readRawIndex setting sources)
  let name := command.index?.getD "stdout"
  if entries.isEmpty then
    report (say ["Nothing written in ", name, ".\n"])
    return .empty
  let entries ← report (sortEntries options entries)
  let index ← report (writeIndex setting name firstPage? entries)
  report (say ["Output written in ", name, ".\n"])
  return index

/-- Makes an index. -/
def run (files : FileAccess) (arguments : List String) (stdin : IO ByteArray := return .empty) : IO Outcome := do
  let fails (transcript : ByteArray) (problem : String) : Outcome :=
    { problem? := some problem, terminal := transcript ++ s!"{problem}\n{usage}" }
  let prepare : CommandM Command := do
    let command ← Command.read {} files arguments
    command.index?.forM (create files "output index")
    command.log?.forM (create files "transcript")
    return command
  let command ← match ← prepare.run with
    | .ok command => pure command
    | .error problem => return fails .empty problem
  let work := do
    let index ← makeIndex files stdin command
    report (say ["Transcript written in ", command.log?.getD "stderr", ".\n"])
    return index
  let (result, { log, terminal, .. }) ← work.run.run {}
  if let (.ok index, some name) := (result, command.index?) then files.write name index
  command.log?.forM (files.write · log)
  let terminal := if command.log?.isNone then log else if command.isQuiet then .empty else terminal
  return match result with
    | .error problem => fails terminal problem
    | .ok index => { output := if command.index?.isNone then index else .empty, terminal }

/-- The program for documents that run `makeindex` with `\write18`. -/
def makeindex : Tex.Program := fun files arguments => do
  return (← run files arguments).problem?.map (s!"leantex Warning: makeindex could not make an index: {·}")

end Index
