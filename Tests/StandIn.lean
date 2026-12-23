import Pdf.Sources
import Std.Async
import Std.Data.HashMap
import Tex.Orders

/-!
Takes the place of `leantex` in the tests of the compile service. It has the same command line, but takes
every line of the root file as something to try, and the log says how each went.

If it stays, each line is a page, too. A line `include FILE` is the page with the text of that file. With a line `pace MS`, each
page takes so many milliseconds. An order comes before pages that nobody waits for any more. A line that ends with a backslash is an
error, like a command that is not complete yet. Nothing comes after a line `fail`, as if that swallowed the rest of the document.
Without a whole PDF, there are no pages.

The lines with `say` are like text that moves from one page to the next. If one of them changes, so do others around it that are
different, and one that begins with `say <` takes the last word of the page before along. If that takes longer than 300 ms, the
next order can come before all of these pages are there. With a line `plain`, the engine is one that does not say when the next
order can come, or that there is more.
-/

open Std.Async
open System (FilePath)

private structure Options where
  input : FilePath := ""
  output : FilePath := ""
  texmf : Array FilePath := #[]
  format : Option FilePath := none
  writesDvi : Bool := false
  search : Array String := #[]
  opening : String := ""
  utcOffset : String := ""
  stays : Bool := false
  seconds : Nat := 0
  root : String := ""

private def parse (options : Options) : List String → Option Options
  | "--input" :: path :: rest => parse { options with input := path } rest
  | "--output" :: path :: rest => parse { options with output := path } rest
  | "--texmf" :: path :: rest => parse { options with texmf := options.texmf.push path } rest
  | "--format" :: path :: rest => parse { options with format := path } rest
  | "--dvi" :: rest => parse { options with writesDvi := true } rest
  | "--search" :: folder :: rest => parse { options with search := options.search.push folder } rest
  | "--before" :: text :: rest => parse { options with opening := text } rest
  | "--utc-offset" :: minutes :: rest => parse { options with utcOffset := minutes } rest
  | "--stay" :: rest => parse { options with stays := true } rest
  | "--seconds" :: seconds :: rest => do parse { options with seconds := ← seconds.toNat? } rest
  | "--states" :: _ :: rest => parse options rest
  | "--ask" :: rest => parse options rest
  | "--same" :: rest => parse options rest
  | "--progress" :: rest => parse options rest
  | "--sources" :: rest => parse options rest
  | [root] => some { options with root }
  | _ => none

private def Options.job (options : Options) : String := (FilePath.mk options.root).fileStem.getD ""

/-- What is in a PDF with some text. -/
private def pdfOf (text : String) : String := s!"%PDF-1.7 {text}\n%%EOF\n"

/-- How a run ends early. -/
private inductive End where
  | exit (code : UInt32)
  | dropped

private abbrev Act := ExceptT End IO

/-- What the attempts of a run need from it. -/
private structure Desk where
  options : Options
  /-- Tells one process from another. -/
  process : Nat
  /-- Reads and writes a file of the output folder. -/
  read? : String → IO (Option String)
  write : String → ByteArray → IO Unit
  /-- Waits for some milliseconds, or without end. -/
  rest : Option Nat → Act Unit
  /-- Tells how many pages are done. -/
  tell : String → IO Unit
  /-- Asks for a file, and returns whether it is installed. -/
  ask : String → Act Bool
  /-- Hears of each line that is done. -/
  pass : Nat → IO Unit := fun _ => return

@[extern "symlink"] private opaque symlinkRaw (target link : USize) : BaseIO UInt32

private unsafe def symlinkUnsafe (target link : String) : IO Unit := do
  unless (← symlinkRaw (ptrAddrUnsafe target + 32) (ptrAddrUnsafe link + 32)) == 0 do
    throw <| .userError "no link"

@[implemented_by symlinkUnsafe]
private opaque symlink (target link : String) : IO Unit

private def connect (port : UInt16) : Async String := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 { addr := .ofParts 127 0 0 1, port })
  return "connected"

private partial def growFiles (folder : FilePath) (index : Nat := 0) : IO String := do
  IO.FS.writeBinFile (folder / s!"{index}.aux") ⟨Array.replicate 100000 0⟩
  growFiles folder (index + 1)

private partial def growFolders (folder : FilePath) (index : Nat := 0) : IO String := do
  IO.FS.createDir (folder / toString index)
  growFolders folder (index + 1)

private partial def growFile (file : IO.FS.Handle) : IO String := do
  file.write ⟨Array.replicate 100000 0⟩
  growFile file

private partial def growMemory (held : Array ByteArray := #[]) : IO String := do
  growMemory (held.push ⟨Array.replicate 10000000 held.size.toUInt8⟩)

private partial def print : IO String := do
  IO.println ("".pushn 'x' 1000)
  print

private def megabyte : ByteArray := ⟨Array.replicate 1000000 1⟩

/-- At least as many megabytes. -/
private def megabytes (count : Nat) : ByteArray :=
  (List.range (count.log2 + 1)).foldl (fun data _ => data ++ data) megabyte

initialize held : IO.Ref (Array ByteArray) ← IO.mkRef #[]

/-- Does what a line says and tells what came of it. -/
private def perform (desk : Desk) (verb argument : String) : Act String := do
  let { options, read?, write, .. } := desk
  let name := options.job
  let auxiliary := s!"{name}.aux"
  let left := (← read? auxiliary).getD ""
  let put (path text : String) : IO Unit := write path text.toUTF8
  let loop : Act String := do
    unless options.stays do
      IO.println "looping"
      (← IO.getStdout).flush
    desk.rest none
    return "ended"
  match verb with
  | "say" | "pace" | "plain" => return argument
  | "page" => desk.tell argument; return "done"
  | "rest" => desk.rest (argument.toNat?.getD 0); return "rested"
  | "deaf" => IO.sleep (argument.toNat?.getD 0).toUInt32; return "heard nothing"
  | "process" => return toString desk.process
  | "include" => IO.FS.readFile (options.input / argument)
  -- As XeTeX does, this finds a font by its own name, whatever its file is called.
  | "font" =>
    let fonts := (← options.input.walkDir).filter (·.extension.any (·.toLower == "otf"))
    let names ← fonts.mapM fun font => IO.FS.readFile font
    return if names.contains argument then "there" else "missing"
  | "miss" => return if ← desk.ask argument then "installed" else "missing"
  | "pdf" => put s!"{name}.pdf" (pdfOf argument); return "written"
  -- As long as the project has this file, the PDF lacks its end, as if there were no room for that.
  | "torn" =>
    let isFull ← (options.input / argument).pathExists
    put s!"{name}.pdf" (if isFull then "%PDF-1.7 torn" else pdfOf "whole")
    return "written"
  | "passes" =>
    let done := min (left.toNat?.getD 0 + 1) (argument.toNat?.getD 1)
    put auxiliary (toString done)
    return toString done
  | "follow" =>
    let file :: limit := argument.splitOn " " | return "nothing"
    let other := options.input / file
    let number := (← (IO.FS.readFile other).toBaseIO).toOption.bind (·.toNat?)
    let next := toString (min (number.getD 0 + 1) ((limit.head?.bind (·.toNat?)).getD 0))
    put auxiliary next
    return next
  | "stall" => if left == argument then loop else return "went on"
  | "leave" => put auxiliary argument; return "left"
  | "expect" => if left == argument then return "found" else throw (.exit 1)
  | "commands" => put s!"{name}.commands" argument; return "listed"
  | "sources" =>
    let files := (argument.splitOn " ").toArray.map fun path => ({ name := path } : Pdf.SourceFile)
    write s!"{name}.sources" ({ files } : Pdf.Sources).encode
    return "noted"
  | "count-runs" =>
    let runs := (← read? s!"{name}.dvi").getD "0"
    put s!"{name}.dvi" (toString (runs.toNat! + 1))
    return toString (runs.toNat! + 1)
  | "cite" =>
    put auxiliary "\\relax\n\\@input{figures/chapter.aux}\n\\bibstyle{short}\n\\bibdata{refs}\n"
    put "figures/chapter.aux" s!"\\relax\n\\citation\{{argument}}\n"
    return (← read? s!"{name}.bbl").getD "?"
  | "put" =>
    let file :: lines := argument.splitOn "; " | return "nowhere"
    put file (String.join (lines.map (· ++ "\n")))
    return "done"
  | "once" =>
    let file :: lines := argument.splitOn "; " | return "nowhere"
    if (← read? file).isSome then return "was there"
    put file (String.join (lines.map (· ++ "\n")))
    return "done"
  | "show" =>
    if let some text ← read? argument then return text
    let own := options.input / argument
    if ← own.pathExists then IO.FS.readFile own else return "?"
  | "clock" => return options.utcOffset
  | "search" => return s!"{options.search}"
  | "opening" => return options.opening
  | "format" => return (options.format.bind (·.fileName)).getD "none" ++ if options.writesDvi then " for DVI" else ""
  | "latex-says" | "pdflatex-says" => return if options.writesDvi == (verb == "latex-says") then s!"\n{argument}" else "nothing"
  | "need" => return if (options.format.bind (·.fileName)) == some argument then "there" else s!"missing\n! {argument} is required."
  | "\\RequireLuaTeX" => return "no\n! LuaTeX is required."
  | "environment" => return s!"{(← Std.Internal.UV.System.osEnviron).map (·.1)}"
  | "trees" => return s!"{options.texmf.filterMap (·.fileName)}"
  | "read" => return s!"{(← IO.FS.readFile argument).length} characters"
  | "write" => IO.FS.writeFile argument "changed"; return "written"
  | "list" => return s!"{(← FilePath.readDir argument).map (·.fileName) |>.qsort (· < ·)}"
  | "run" => return s!"ran, {(← IO.Process.output { cmd := argument }).exitCode}"
  | "connect" => (connect (argument.toNat?.getD 0).toUInt16).block
  | "link" => symlink argument (options.output / s!"{name}.pdf").toString; return "linked"
  | "lead-away" =>
    let folder := options.output / "figures"
    IO.FS.removeDirAll folder
    symlink argument folder.toString
    return "led away"
  | "replace-folder" =>
    IO.FS.removeDirAll options.output
    symlink argument options.output.toString
    return "replaced"
  | "disguise" =>
    let disguised := options.output / s!"a\n1 {argument}"
    disguised.parent.forM fun folder => IO.FS.createDirAll folder
    IO.FS.writeFile disguised ""
    return "disguised"
  | "write-through" =>
    let linked := options.output / "linked.aux"
    IO.FS.hardLink argument linked
    IO.FS.writeFile linked "changed"
    return "written"
  | "hide" =>
    let folder := options.output / argument
    IO.FS.createDir folder
    IO.setAccessRights folder {}
    return "hidden"
  | "loop" => loop
  | "print" => print
  | "grow-file" => growFile (← IO.FS.Handle.mk (options.output / "large.aux") .write)
  | "grow-files" => growFiles options.output
  | "grow-folders" => growFolders options.output
  | "grow-memory" => growMemory
  | "hold" =>
    -- A process keeps what it has freed, so nothing larger is made on the way.
    held.set ((Array.range (argument.toNat?.getD 0)).map fun index => megabyte.set! 0 index.toUInt8)
    return "held"
  | "fill" => write "large.aux" (megabytes (argument.toNat?.getD 0)); return "filled"
  | "break" => if options.stays then IO.Process.forceExit 3 else return "whole"
  | "fail" => throw (.exit 1)
  | _ => throwThe IO.Error (.userError "unknown")

/-- Splits a line into what to do and the rest. -/
private def split (line : String) : String × String :=
  let verb := (line.takeWhile (· != ' ')).copy
  (verb, (line.drop (verb.length + 1)).copy)

private def isHalfTyped (line : String) : Bool := line.endsWith "\\"

/-- Whether a page with this line has an error. -/
private def isWrong (line : String) : Bool := isHalfTyped line || ["!", "wrong"].contains (split line).1

/-- Tries every line of the root file. -/
private def attempt (desk : Desk) : Act Unit := do
  let { options, write, .. } := desk
  -- TeX opens its log at the start, too.
  write s!"{options.job}.log" .empty
  let mut log := ""
  for (line, index) in ((← IO.FS.readFile (options.input / options.root)).splitOn "\n").zipIdx do
    desk.pass index
    let (verb, argument) := split line
    if verb.isEmpty then continue
    let came ← tryCatchThe IO.Error (perform desk verb argument) fun _ => return "refused"
    log := s!"{log}{line}: {came}\n{if isHalfTyped line then "! Half typed.\n" else ""}"
    write s!"{options.job}.log" log.toUTF8

private partial def restForever : IO Unit := do
  IO.sleep 1000
  restForever

/-- Makes one pass and writes everything to the output folder. -/
private def once (options : Options) (process : Nat) : IO UInt32 := do
  let desk : Desk := {
    options, process
    read? := fun name => do
      let path := options.output / name
      if ← path.pathExists then some <$> IO.FS.readFile path else return none
    write := fun name => IO.FS.writeBinFile (options.output / name)
    rest := fun
      | some time => IO.sleep time.toUInt32
      | none => restForever
    tell := fun pages => IO.eprintln s!"page: {pages}"
    ask := fun name => do
      IO.eprintln s!"missing: {name}"
      return (← (← IO.getStdin).getLine) == "installed\n" }
  match ← attempt desk with
  | .error (.exit code) => return code
  | _ => return 0

/-! ## Staying -/

/-- Ends the process. The usual way would wait for the thread that reads the orders. -/
private def leave (code : UInt8) : IO Unit := do
  (← IO.getStderr).flush
  IO.Process.forceExit code

private structure Stay where
  options : Options
  process : Nat
  /-- The orders that have arrived, each with the text that follows it. -/
  orders : Std.Mutex (Array (Tex.Order × String))
  /-- The texts that have come since the last pass began. -/
  texts : IO.Ref (Std.HashMap String String)
  /-- What the pages show since the last pass that has made a PDF. -/
  shown : IO.Ref (Std.HashMap Nat String)
  /-- The pages that still have to change with others, because there was no time for them. -/
  left : IO.Ref (List Nat)

private def report (report : Tex.Report) (data : ByteArray := .empty) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.write ((report.line ++ "\n").toUTF8 ++ data)
  stdout.flush

private def send (path : String) (data : ByteArray) : IO Unit := report (.file path data.size) data

/-- Takes in orders until there will be no more, and then ends everything. -/
private partial def Stay.listen (stay : Stay) : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  if line.isEmpty then leave 0
  if let some order := Tex.Order.ofLine? (line.dropSuffix "\n").copy then
    let rec receive (left : Nat) (text : ByteArray) : IO ByteArray := do
      if left == 0 then return text
      let piece ← stdin.read left.toUSize
      if piece.isEmpty then leave 0
      receive (left - piece.size) (text ++ piece)
    let text ← match order with
      | .text _ size => receive size .empty
      | _ => pure .empty
    stay.orders.atomically (modify (·.push (order, String.fromUTF8! text)))
  stay.listen

private def Stay.textOf (stay : Stay) (path : String) : IO String := do
  if let some text := (← stay.texts.get)[path]? then return text
  let file := stay.options.input / path
  if ← file.pathExists then IO.FS.readFile file else return "?"

/-- What a page shows. -/
private def Stay.contentOf (stay : Stay) (lines : List String) (number : Nat) : IO String := do
  let lineOf (number : Nat) : String := lines.getD (number - 1) ""
  let lastWord (line : String) : String := (line.splitOn " ").getLastD ""
  let (verb, argument) := split (lineOf number)
  if verb == "include" then return ← stay.textOf argument
  let line := match (lineOf number).dropPrefix? "say <" with
    | some rest => s!"say {lastWord (lineOf (number - 1))} {rest}"
    | none => lineOf number
  return if (lineOf (number + 1)).startsWith "say <" then (line.dropSuffix s!" {lastWord line}").copy else line

/-- Where a page was read that shows a line of the root file, or a whole file. -/
private def Stay.sourcesOf (stay : Stay) (lines : List String) (number : Nat) (content : String) : Pdf.Sources :=
  let (verb, argument) := split (lines.getD (number - 1) "")
  let (name, position) := if verb == "include" then (argument, 0)
    else (stay.options.root, ((lines.take (number - 1)).map (·.length + 1)).sum)
  let stretch : Pdf.SourceStretch := { first := 0, count := content.length, place? := some { file := 0, position } }
  { files := #[{ name }], pages := #[Pdf.Sources.write (if content.isEmpty then #[] else #[stretch])] }

private def Stay.isNew (stay : Stay) (number : Nat) (content : String) : IO Bool :=
  return (← stay.shown.get)[number]? != some content

/-- Whether a page has other text than the one that people have. It can have errors, which only shows once it is made. -/
private def Stay.hasMoved (stay : Stay) (lines : List String) (number : Nat) : IO Bool := do
  return (lines.getD (number - 1) "").startsWith "say " && (← stay.isNew number (← stay.contentOf lines number))

/-- Whether something is to be done that is more urgent than pages that nobody waits for. -/
private def Stay.hasOrder (stay : Stay) : IO Bool := stay.orders.atomically do
  return (← get).any fun (order, _) => order matches .page .. | .finish .. | .stop

/-- Takes as long as a page does. An order can end that if nobody waits for the page. Returns whether none has. -/
private partial def Stay.work (stay : Stay) (lines : List String) (isAwaited : Bool) : IO Bool := do
  let pace := (lines.findSome? fun line => (line.dropPrefix? "pace ").bind (·.copy.toNat?)).getD 0
  let done := (← IO.monoMsNow) + pace
  let rec goOn : IO Bool := do
    if !isAwaited && (← stay.hasOrder) then return false
    if done ≤ (← IO.monoMsNow) then return true
    IO.sleep 1
    goOn
  goOn

/-- Makes a page and shows it, unless it looks as before. Returns whether there is time for more. -/
private def Stay.showPage (stay : Stay) (id : Nat) (lines : List String) (number : Nat) (isAwaited : Bool := true) : IO Bool := do
  unless ← stay.work lines isAwaited do return false
  let line := lines.getD (number - 1) ""
  let (verb, argument) := split line
  match verb with
  | "slow" => IO.sleep (argument.toNat?.getD 0).toUInt32
  | "late" => IO.sleep 5000; return false
  | "stuck" => restForever
  | "crash" => IO.eprintln "crashed"; leave 3
  | _ => pure ()
  let content ← stay.contentOf lines number
  if ← stay.isNew number content then
    let errors := if isWrong line then 1 else 0
    let hasMore := errors == 0 && !lines.contains "plain" && line.startsWith "say " && (← stay.hasMoved lines (number + 1))
    send "page.pdf" (pdfOf content).toUTF8
    send "page.sources" (stay.sourcesOf lines number content).encode
    report (.shown id number errors hasMore)
    if errors == 0 then stay.shown.modify (·.insert number content)
  return true

/-- Shows the pages with some places. After that, it goes on with those that have to change with them, until there is an order or
an error. -/
private def Stay.showPages (stay : Stay) (id : Nat) (places : List Tex.Place) : IO Unit := do
  let root := stay.options.root
  let text ← stay.textOf root
  let lines := text.splitOn "\n"
  let last := (lines.idxOf? "fail").getD lines.length
  let isText (number : Nat) : Bool := (lines.getD (number - 1) "").startsWith "say "
  let began ← IO.monoMsNow
  let mut made := #[]
  for { path, position } in places do
    let number? := if path == root then some ((text.take position).copy.splitOn "\n").length
      else (lines.findIdx? (· == s!"include {path}")).map (· + 1)
    let some place := number?.filter fun number => !made.contains number && number ≤ last | continue
    let mut number := place
    while isText place && 1 < number && (← stay.hasMoved lines (number - 1)) do number := number - 1
    while number ≤ place || lines.contains "plain" && isText place && (← stay.hasMoved lines number) do
      made := made.push number
      unless ← stay.showPage id lines number do
        report (.ready id)
        return
      if isText place && isWrong (lines.getD (number - 1) "") then break
      number := number + 1
      if number ≤ place && !lines.contains "plain" && began + 300 ≤ (← IO.monoMsNow) then
        made := made.push place
        break
  unless lines.contains "plain" do
    report (.free id)
    let left (_ : Unit) : IO (List Nat) := (List.range' 1 last).filterM (stay.hasMoved lines)
    repeat
      let some number := (← left ()).head? | break
      if !(← stay.showPage id lines number (isAwaited := false)) || isWrong (lines.getD (number - 1) "") then break
    stay.left.set (← left ())
  report (.ready id)

/-- Does what has been ordered during a pass. Returns the answer to a question if it is among that. -/
private partial def Stay.look (stay : Stay) (asked : Option String := none) : Act (Option Bool) := do
  let next ← stay.orders.atomically do
    match (← get)[0]? with
    -- The next pass begins when this one is over.
    | some (.finish .., _) => return some (.stop, "")
    | next => modify (·.extract 1); return next
  match next with
  | none => return none
  | some (.text path _, text) => stay.texts.modify (·.insert path text)
  | some (.page id places, _) => stay.showPages id places
  | some (.answer name isInstalled, _) => if asked == some name then return isInstalled
  | some (.finish .., _) | some (.stop, _) => throw .dropped
  stay.look asked

private partial def Stay.rest (stay : Stay) (until? : Option Nat) (deadline : Nat) : Act Unit := do
  discard stay.look
  let now ← IO.monoMsNow
  if deadline ≤ now then throw (.exit 124)
  unless until?.any (· ≤ now) do
    IO.sleep 1
    stay.rest until? deadline

private partial def Stay.ask (stay : Stay) (id : Nat) (name : String) : Act Bool := do
  report (.missing id name)
  let rec wait : Act Bool := do
    if let some answer ← stay.look (asked := name) then return answer
    IO.sleep 1
    wait
  wait

private def Stay.pass (stay : Stay) (id : Nat) : IO Unit := do
  let options := stay.options
  let deadline := (← IO.monoMsNow) + options.seconds * 1000
  stay.texts.set ∅
  let written ← IO.mkRef (∅ : Std.HashMap String ByteArray)
  let lines := (← IO.FS.readFile (options.input / options.root)).splitOn "\n"
  let desk : Desk := {
    options, process := stay.process
    read? := fun name => do
      if let some data := (← written.get)[name]? then return some (String.fromUTF8Lossy data)
      let path := options.output / name
      if ← path.pathExists then some <$> IO.FS.readFile path else return none
    write := fun name data => written.modify (·.insert name data)
    rest := fun time => do stay.rest (← time.mapM fun time => return (← IO.monoMsNow) + time) deadline
    tell := fun pages => report (.progress id (pages.toNat?.getD 0))
    ask := stay.ask id
    pass := fun index => do
      if (← stay.left.get).contains (index + 1) && (← stay.texts.get).isEmpty then discard <| stay.showPage id lines (index + 1) }
  let ended ← attempt desk
  if ended matches .error .dropped then
    report (.dropped id)
    return
  if (← written.get).contains s!"{options.job}.pdf" then
    let numbers := List.range' 1 lines.length
    stay.shown.set (.ofList (numbers.zip (← numbers.mapM (stay.contentOf lines))))
    stay.left.set []
  for (name, data) in ← written.get do send name data
  send s!"{options.job}.terminal" "said on the terminal".toUTF8
  report (.done id (if let .error (.exit code) := ended then code.toNat else 0))

private partial def Stay.serve (stay : Stay) : IO Unit := do
  let next : Option (Tex.Order × String) ← stay.orders.atomically (modifyGet fun orders => (orders[0]?, orders.extract 1))
  match next with
  | none => IO.sleep 1
  | some (.text path _, text) => stay.texts.modify (·.insert path text)
  | some (.page id places, _) => stay.showPages id places
  | some (.finish id _, _) => stay.pass id
  | some (.stop, _) | some (.answer .., _) => pure ()
  stay.serve

def main (args : List String) : IO UInt32 := do
  let some options := parse {} args
    | IO.println s!"unexpected arguments: {args}. One of them can be --stay."; return 2
  let process ← IO.rand 0 1000000000
  unless options.stays do return ← once options process
  let stay : Stay := {
    options, process
    orders := ← Std.Mutex.new #[]
    texts := ← IO.mkRef ∅
    shown := ← IO.mkRef ∅
    left := ← IO.mkRef [] }
  discard <| IO.asTask (prio := .dedicated) stay.listen
  stay.serve
  return 0
