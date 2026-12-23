import Git.Fetching
import Git.Merge
import Git.Receiving
import Tests.Collab.Random
import Tests.Server.Check

/-! Compares what `git` makes of something with what this server makes of it. -/

namespace Tests.Repositories

open Git
open Collab (Text)
open CollabTests (Gen below pick)
open Tests.Server
open System (FilePath)

/-- Runs a script in a folder, without the settings that `git` has from whoever runs this. -/
def run (folder : FilePath) (script : String) (arguments : Array String := #[]) (input : ByteArray := .empty) : IO ByteArray := do
  IO.FS.writeBinFile (folder / "input") input
  let child ← IO.Process.spawn {
    cmd := "sh", args := #["-c", s!"exec < input; {script}", "sh"] ++ arguments, cwd := folder, stdout := .piped
    env := #[("GIT_CONFIG_GLOBAL", some "/dev/null"), ("GIT_CONFIG_NOSYSTEM", some "1")] }
  let said ← child.stdout.readBinToEnd
  let status ← child.wait
  unless status == 0 do throw <| .userError s!"{script} ends with status {status}"
  return said

def linesOf (said : ByteArray) : Array String :=
  (((String.fromUTF8! said).splitOn "\n").filter (· != "")).toArray

/-! ## Texts that two people changed -/

/-- A line that is nowhere else, so that nobody can take one line for another, and what comes `after` it. -/
def newLine (after : String := "") : StateT Nat Gen String :=
  modifyGet fun count => (s!"Line {count}.\n{after}", count + 1)

/-- What someone makes of each line: others come before it, and it stays, changes or goes. -/
abbrev Version := Array (List String × Option String)

def Version.text (version : Version) : String :=
  String.join (version.toList.flatMap fun (before, line) => before ++ line.toList)

/-- Changes some lines. Now and then it is what `other` did, too. -/
def changed (base : Array String) (other : Version) (after : String) : StateT Nat Gen Version :=
  base.mapIdxM fun index line => do
    if (← below 8) == 0 then
      if let some same := other[index]? then return same
    let before ← if (← below 9) == 0 then List.singleton <$> newLine after else pure []
    match ← below 12 with
    | 0 => return (before, none)
    | 1 => return (before, some (← newLine after))
    | _ => return (before, some line)

/-- A text and what two people made of it. The last line of each can lack its end. -/
def threeTexts (after : String) : StateT Nat Gen (String × String × String) := do
  let base ← (Array.range (← below 14)).mapM fun _ => newLine after
  let ours ← changed base #[] after
  let theirs ← changed base ours after
  let cut (text : String) : StateT Nat Gen String := return if (← below 6) == 0 then (text.dropEnd 1).copy else text
  return (← cut (String.join base.toList), ← cut ours.text, ← cut theirs.text)

/-- Compares merges with those of Git. At `most` so many may differ: where lines are the same, a change can be in several places. -/
def merges (folder : FilePath) (kind after : String) (runs most : Nat) : Checks Unit := do
  let ((texts, _), _) := (((Array.range runs).mapM fun _ => threeTexts after).run 0).run (mkStdGen 1)
  for ((base, ours, theirs), index) in texts.zipIdx do
    for (name, text) in [("base", base), ("ours", ours), ("theirs", theirs)] do IO.FS.writeFile (folder / s!"{name}{index}") text
  let statuses := linesOf <| ← run folder "for i in $(seq 0 $1); do git merge-file -p -q ours$i base$i theirs$i > merged$i; echo $?; done"
    #[toString (runs - 1)]
  let mut clean := 0
  let mut failures := #[]
  for ((base, ours, theirs), index) in texts.zipIdx do
    let expected ← if statuses[index]? == some "0" then some <$> IO.FS.readFile (folder / s!"merged{index}") else pure none
    if expected.isSome then clean := clean + 1
    let merged := (Merge.merge base ours theirs).toOption.bind fun op => (op.apply (.ofString theirs)).map (·.toString)
    unless merged == expected do
      failures := failures.push s!"{repr base}\n  ours   {repr ours}\n  theirs {repr theirs}\n  git    {repr expected}\n  here   {repr merged}"
  check s!"of {runs} texts {kind} that two people changed, {failures.size} come out otherwise than with Git, {clean} without a conflict"
    (failures.size ≤ most)
  if most < failures.size then failures.toList.take 3 |>.forM fun failure => IO.println failure

/-! ## Packs -/

/-- What `git fast-import` makes a repository from: some files, of which one or two change with each commit. -/
def history (commits : Nat) : StateT Nat Gen ByteArray := do
  let paths := #["main.tex", "chapters/one.tex", "chapters/two.tex", "chapters/parts/three.tex", "a.b", "a/b", "a-b"]
  let mut files ← paths.mapM fun _ => (Array.range 300).mapM fun _ => newLine
  let mut out := ""
  let data (text : String) := s!"data {text.utf8ByteSize}\n{text}\n"
  for commit in [0:commits] do
    let changing ← if commit == 0 then pure (Array.range paths.size) else (Array.range (1 + (← below 2))).mapM fun _ => below paths.size
    out := out ++ s!"commit refs/heads/main\ncommitter Ada <ada@example.org> {1700000000 + commit} +0000\n" ++ data s!"Commit {commit}"
    for index in changing do
      let place ← below 290
      let next := place + (← below 5)
      let line ← newLine
      files := files.modify index fun lines => lines.extract 0 place ++ #[line] ++ lines.extract next
      out := out ++ s!"M 100644 inline {paths[index]!}\n" ++ data (String.join files[index]!.toList)
  return out.toUTF8

def unpacked (pack : ByteArray) (limits : Limits := { largest := 2 ^ 20, whole := 2 ^ 26 }) : IO (Except String (Array Arrival)) :=
  (unpack pack 0 limits 0 (fun _ => none) fun _ => throw "This is not in the pack.").run

def packs (folder : FilePath) : Checks ByteArray := do
  let ((stream, _), _) := ((history 60).run 0).run (mkStdGen 2)
  discard <| run folder "git init -q --bare . && git fast-import --quiet && git repack -adfq --depth=50 --window=50" (input := stream)
  let expected := linesOf <| ← run folder
    "git cat-file --batch-all-objects --batch-check='%(objectname) %(objecttype) %(objectsize)'"
  let mut last := .empty
  for (name, option) in [("by its place", "--delta-base-offset"), ("by its name", "--no-delta-base-offset")] do
    let pack ← run folder s!"git pack-objects -q --all --stdout {option}"
    let found := (← unpacked pack).toOption.getD #[]
    let listed := found.map fun { id, kind, size, .. } => s!"{id} {kind.name} {size}"
    check s!"a pack where a delta has its base {name} holds {expected.size} objects" (listed.qsort (· < ·) == expected)
    let deltas := found.countP (·.base.isSome)
    check s!"{deltas} of them are deltas" (expected.size < 2 * deltas)
    last := pack
  for (limits, problem) in [
      ({ largest := 2 ^ 10, whole := 2 ^ 26 }, "There is a file that is larger than"),
      ({ largest := 2 ^ 20, whole := 2 ^ 16 }, "All versions of all files are larger than")] do
    let isRefused := match ← unpacked last limits with
      | .error said => said.startsWith problem
      | .ok _ => false
    check s!"a pack can be too large: {problem}..." isRefused
  return last

/-! ## Damage -/

/-- Changes some bytes. -/
def spoil (data : ByteArray) (first last : Nat) : Gen ByteArray := do
  let mut data := data
  for _ in [0:1 + (← below 3)] do
    data := data.set! (first + (← below (last - first))) (← below 256).toUInt8
  return data

/-- Reads packs and requests that are damaged in a way that no hash shows. -/
def readDamaged (pack : ByteArray) (runs : Nat) : IO Unit := do
  let mut gen := mkStdGen 3
  let id := "0123456789abcdef0123456789abcdef01234567"
  let push := Wire.line s!"{id} {id} refs/heads/main\x00report-status side-band-64k".toUTF8 ++ Wire.flush
  let fetch := Wire.textLine s!"want {id} thin-pack" ++ Wire.textLine "deepen 3" ++ Wire.flush ++ Wire.textLine s!"have {id}" ++
    Wire.textLine "done"
  for _ in [0:runs] do
    let (damaged, next) := (spoil pack 8 (pack.size - 20)).run gen
    let (requests, next) := ([push, fetch].mapM fun request => spoil request 0 request.size).run next
    gen := next
    let damaged := damaged.extract 0 (pack.size - 20)
    discard <| unpacked (damaged ++ Store.sha1 damaged)
    for request in requests do
      if (PushRequest.parse? request).isSome && (Fetch.parse request).isOk then IO.println "This is both a push and a fetch."

/-- Runs that in a program of its own, which ends as soon as anything in it panics. -/
def damages (folder : FilePath) (pack : ByteArray) (runs : Nat) : Checks Unit := do
  IO.FS.writeBinFile (folder / "pack") pack
  let { exitCode, stderr, .. } ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #["damaged", (folder / "pack").toString, toString runs]
    env := #[("LEAN_ABORT_ON_PANIC", some "1")] }
  check s!"{runs} damaged packs and {2 * runs} damaged requests do no harm" (exitCode == 0)
  unless exitCode == 0 do IO.println (stderr.take 400)

/-! ## Folders and deltas -/

/-- Files whose names are close to each other, because a folder is not where its name would be among those of files. -/
def someFiles : Gen Files := do
  let mut files : Files := ∅
  for _ in [0:1 + (← below 12)] do
    let parts ← (List.range (1 + (← below 3))).mapM fun _ => pick #["a", "a.b", "a-b", "a0", "ab", "A", "é", "a b", "a.tex"]
    let path := "/".intercalate parts
    let isFree := files.keys.all fun other => !(s!"{other}/").startsWith s!"{path}/" && !(s!"{path}/").startsWith s!"{other}/"
    if isFree then
      files := files.insert path { blob := idOf .blob path.toUTF8, isProgram := (← below 4) == 0 }
  return files

def folders (folder : FilePath) (runs : Nat) : Checks Unit := do
  let (several, _) := ((Array.range runs).mapM fun _ => someFiles).run (mkStdGen 4)
  let all : Files := several.zipIdx.foldl (init := ∅) fun all (files, index) =>
    files.foldl (init := all) fun all path file => all.insert s!"{index}/{path}" file
  let list := all.toList.map fun (path, { blob, isProgram }) => s!"{if isProgram then "100755" else "100644"} {blob}\t{path}\x00"
  let expected ← run folder "git init -q . && git update-index -z --add --index-info && git write-tree --missing-ok"
    (input := (String.join list).toUTF8)
  let made : IO Git.Id := all.write fun _ content => return idOf .tree content
  checkEq s!"{runs} folders have the same names as Git gives them" #[toString (← made)] (linesOf expected)

/-- Whether a small change makes a small delta. That it is right has a proof. -/
def deltas (runs : Nat) : Checks Unit := do
  let letters (count : Nat) : Gen ByteArray := do
    (List.range count).foldlM (init := .empty) fun out _ => return out.push (32 + (← below 95)).toUInt8
  let work : Gen (Array (Nat × Nat)) := (Array.range runs).mapM fun _ => do
    let base ← letters (2000 + (← below 60000))
    let edits := 1 + (← below 5)
    let mut target := base
    let mut new := 0
    for _ in [0:edits] do
      let place ← below target.size
      let more ← letters (← below 40)
      new := new + more.size
      target := target.extract 0 place ++ more ++ target.extract (place + (← below 40)) target.size
    return (((Delta.make? base target).map (·.size)).getD target.size, new + 24 * (edits + 1))
  let (sizes, _) := work.run (mkStdGen 5)
  let large := sizes.filter fun (size, most) => most < size
  check s!"{runs} small changes make small deltas" large.isEmpty
  unless large.isEmpty do IO.println (repr (large.extract 0 5))

end Tests.Repositories

open Tests.Repositories in
def main (args : List String) : IO UInt32 := do
  if let ["damaged", pack, runs] := args then
    readDamaged (← IO.FS.readBinFile pack) (runs.toNat?.getD 0)
    return 0
  let inFolder {α : Type} (work : System.FilePath → Tests.Server.Checks α) : Tests.Server.Checks α := do
    let folder ← IO.FS.createTempDir
    try work folder finally IO.FS.removeDirAll folder
  let ((), failed) ← StateRefT'.run (s := 0) do
    inFolder (merges · "where all lines differ" "" 300 0)
    inFolder (merges · "with empty lines between the others" "\n" 300 3)
    let pack ← inFolder packs
    inFolder (damages · pack 400)
    inFolder (folders · 200)
    deltas 60
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
