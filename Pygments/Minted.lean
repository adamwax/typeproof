import Pygments.Minted.Cache
import Pygments.Minted.Listing
import Pygments.Style

/-!
# The program `latexminted`

LaTeX's package `minted` runs it to set code. The two talk to each other through files, whose names have a checksum of the
job's name. This does what version 0.7.0 does, which TeX Live 2026 has. It is not latexminted itself, which is by Geoffrey M.
Poore: `LICENSE` says what differs. The commands are:

- `config`, which says that the program is there and where listings go. `cleanconfig` deletes the answer once it is read.
- `styledef` and `highlight`, which write the commands for a style, or a listing.
- `batch`, which does many of these things at once, and `clean`. Both delete the listings that no document needs.
- `cleantemp`, which deletes all but listings and styles.
-/

namespace Pygments

open Tex (FileAccess)

namespace Minted

private def version : String := "0.7.0"

/-- The first version of the package that this works with. -/
private def packageVersion : List Nat := [3, 8, 0]

private structure State where
  /-- What went wrong, with the place in the document in front. -/
  problems : Array (String × String) := #[]
  shared : Shared := { fuel := 0 }

/-- A run of the program for a document. -/
private structure Run where
  files : FileAccess
  time : String
  sum : String

private abbrev RunM := ReaderT Run (StateT State IO)

/-- The name of a file beside the document. -/
private def fileName (kind : String) : RunM String := return s!"_{(← read).sum}.{kind}.minted"

private def writeFile (name content : String) : RunM Unit := do (← read).files.write name content.toUTF8

private def removeFiles (kinds : List String) : RunM Unit := do
  for kind in kinds do (← read).files.remove (← fileName kind)

/-! ## Problems -/

/-- Notes a problem. The same one is told only once, for the first place. -/
private def complain (problem : String) (place : String := "") : RunM Unit :=
  modify fun state =>
    if state.problems.any (·.2 == problem) then state else { state with problems := state.problems.push (place, problem) }

/-- Where in the document a request comes from. A name with a space has quotation marks if it is that of the job. -/
private def place (request : Request) : String :=
  let job := request.get "jobname"
  let job := (((job.dropPrefix? "\"").bind (·.dropSuffix? "\"")).map (·.copy)).getD job
  let file := if (request.get "currentfile").isEmpty then job else request.get "currentfile"
  let folder := (request.get "currentfilepath").dropSuffix "/"
  let path := if folder.isEmpty then file else s!"{folder}/{file}"
  let path := if path.startsWith "/" then path else Tex.pathInFolder path
  s!"^^J => \\detokenize\{{path}:{request.get "inputlineno"}:} "

/-- Tells the package about the problems. -/
private def report : RunM Unit := do
  let lines := (← get).problems.map fun (place, problem) => s!"  \\minted@error\{{place}{problem}}%\n"
  writeFile (← fileName "message") s!"\\def\\minted@exec@error\{%\n{String.join lines.toList}}%"

/-! ## Commands -/

/-- Reads what the package wants to have done. -/
private def readRequests : RunM (Array Request) := do
  let name ← fileName "data"
  let some bytes ← (← read).files.read name | complain s!"Failed to find file {quoted name}"; return #[]
  let some text := String.fromUTF8? bytes | complain s!"Failed to decode file {quoted name} (expected UTF-8)"; return #[]
  let some requests := readRequests? text | complain s!"Failed to load data from file {quoted name}"; return #[]
  return requests

/-- Tells the package about the program, and where listings go. -/
private def configure : RunM Unit := do
  let requests ← readRequests
  let set (name value : String) : String := s!"\\xdef\\minted@{name}\{\\detokenize\{{value}}}%"
  let settings := requests.toList.flatMap fun request =>
    let folder := request.get "cachedir"
    let isNew := ((request.get "mintedversion").splitOn "." |>.mapM String.toNat?).any (packageVersion ≤ ·)
    let refusal := ["\\global\\boolfalse{minted@canexec}%",
      s!"\\minted@error\{minted Python executable requires minted.sty >= {".".intercalate (packageVersion.map toString)}}%"]
    [set "config@timestamp" (request.get "timestamp")] ++ (if isNew then [] else refusal)
      ++ [set "config@cachepath" (if folder.isEmpty || folder.endsWith "/" then folder else s!"{folder}/")]
  let general := [set "executable@version" version, set "executable@timestamp" (← read).time]
  writeFile (← fileName "config") ("\n".intercalate (general ++ settings))

/-- Writes a style or a listing, if this is what a request is for. Returns the name of the file. -/
private def carryOut (request : Request) : RunM (Option String) := do
  let place := place request
  let write (what key content : String) : RunM (Option String) := do
    let name := request.get key
    try writeFile (request.get "cachepath" ++ name) content; return some name
    catch error => complain s!"Cannot write {what}: \\detokenize\{{error}}" place; return none
  match request.get "command" with
  | "styledef" =>
    let style := request.get "style"
    let some commands := styleCommands? style (request.get "commandprefix")
      | complain s!"Pygments style {quoted style} was not found" place; return none
    write s!"{quoted style} style file" "styledeffilename" commands
  | "highlight" =>
    let wrong := wrongOptions request
    unless wrong.isEmpty do wrong.forM (complain · place); return none
    let (result, shared) ← ((highlight (← read).files request).run).run (← get).shared
    modify ({ · with shared })
    match result with
    | .ok code => write "highlighted code" "highlightfilename" code
    | .error problem => complain problem place; return none
  | _ => return none

/-- The kinds of files beside the document that are there only for a while. -/
private def temporary : List String := ["config", "data", "highlight", "message", "style"]

/-- Carries out all requests, and deletes the listings that no document needs. If the last request is only for that, it has the
names of the listings that are there already. -/
private def carryOutAll : RunM Unit := do
  let requests ← readRequests
  let made ← requests.filterMapM carryOut
  if let some last := requests.back? then
    let { files, time, sum } ← read
    try clean files (last.get "cachepath") { jobName := last.get "jobname", sum, time } (made.toList ++ last.neededFiles)
    catch error => complain s!"Cannot clean the folder for listings: \\detokenize\{{error}}"
  removeFiles temporary

private def run : (command : String) → RunM Unit
  | "config" => do
    configure
    removeFiles (temporary.erase "config")
  | "styledef" | "highlight" => do
    removeFiles ["message"]
    for request in ← readRequests do discard (carryOut request)
  | "batch" | "clean" => carryOutAll
  | "cleantemp" => removeFiles temporary
  | _ => removeFiles ["config"]

end Minted

/-- The program for the commands of the package `minted`. -/
def latexminted : Tex.Program := fun files arguments => do
  let known := ["batch", "clean", "cleanconfig", "cleantemp", "config", "highlight", "styledef"]
  match arguments.filter (· != "--debug") with
  | [command, "--timestamp", time, sum] =>
    unless known.contains command do return some s!"leantex Warning: latexminted has no command {command}."
    discard ((do Minted.run command; unless (← get).problems.isEmpty do Minted.report : Minted.RunM Unit).run
      { files, time, sum } |>.run {})
    return none
  | _ => return some "leantex Warning: latexminted needs a command, a timestamp and the checksum of a name."

end Pygments
