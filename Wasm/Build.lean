import Lean
import Std.Async.System
import Wasm.Version

/-!
Compiles a Lean module and everything it imports to WebAssembly, and puts it in a folder with the
JavaScript shim, ready to serve:

    lake exe build-web [module] [folder]

The first run downloads Emscripten and the source of Lean's runtime and takes about two minutes. Later
runs compile only what changed, and say nothing if nothing did.
-/

open Lean System

namespace Wasm

/-- The version of Python that this Emscripten brings along for a Mac. -/
def pythonVersion : String := "3.13.3"

/-- How many compilers run at once: `LEAN_NUM_THREADS`, or one for each processor. -/
def countWorkers : IO Nat := do
  match (← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat? with
  | some count => return count
  | none => return max 1 (← Std.Async.System.getCPUInfo).size

def cache : FilePath := ".lake" / "build" / "wasm" / Lean.versionString

def run (command : FilePath) (arguments : Array String) (folder : Option FilePath := none)
    (environment : Array (String × Option String) := #[]) : IO Unit := do
  let result ← IO.Process.output
    { cmd := command.toString, args := arguments, cwd := folder, env := environment }
  if result.exitCode ≠ 0 then
    let line := " ".intercalate (command.toString :: arguments.toList)
    throw <| .userError s!"{line}\n{result.stdout}{result.stderr}"

/-- Prints a line at once, also into a file or a pipe. -/
def say (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- Works through the items with a few threads. After an error it starts no more of them. -/
def inParallel {α : Type} (items : Array α) (work : α → IO Unit) : IO Unit := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      let index ← next.modifyGet fun index => (index, index + 1)
      let some item := items[index]? | break
      try work item catch error => next.set items.size; throw error
  let tasks ← (List.range (← countWorkers)).mapM fun _ => IO.asTask worker .dedicated
  for task in tasks do
    IO.ofExcept (← IO.wait task)

/-- Does short pieces of work at the same time and returns what came of each. -/
def mapAtOnce {α β : Type} (items : Array α) (work : α → IO β) : IO (Array β) := do
  let tasks ← items.mapM fun item => IO.asTask (work item)
  tasks.mapM fun task => do IO.ofExcept (← IO.wait task)

def writeFile (path : FilePath) (text : String) : IO Unit := do
  if let some folder := path.parent then IO.FS.createDirAll folder
  IO.FS.writeFile path text

/-- Writes a file unless it is the same already. Browsers ask for one again if it is newer. -/
def writeChanged (target : FilePath) (bytes : ByteArray) : IO Unit := do
  if ← target.pathExists then
    if (← IO.FS.readBinFile target) == bytes then return
  IO.FS.writeBinFile target bytes

def copyChanged (source target : FilePath) : IO Unit := do
  writeChanged target (← IO.FS.readBinFile source)

/-- Whether there is a file with exactly this name. A Mac also finds `LICENSE` when it looks for `License`. -/
def isNamed (file : FilePath) : IO Bool := do
  let folder := file.parent.getD "."
  return (← folder.isDir) && (← folder.readDir).any (·.fileName == file.fileName)

/-- The terms of everything in here as one text: `NOTICE`, and below it the files that it names. The ones with data say theirs in the
comment at their beginning, and `NOTICE` itself says what holds for Lean files. -/
def readTerms : IO String := do
  let notice ← IO.FS.readFile "NOTICE"
  let mut terms := notice
  for word in (notice.split fun (c : Char) => c.isWhitespace || "(),:".contains c).toList.eraseDups do
    let word := word.dropEndWhile '.'
    let file : FilePath := word.copy
    let isThere ← isNamed file
    if word.contains '/' && word.front.isUpper && !isThere then
      throw <| .userError s!"NOTICE names {file}, which is not there."
    unless file.extension == some "lean" || !isThere || (← file.isDir) do
      let lines := (← IO.FS.readFile file).splitOn "\n"
      let comment := lines.takeWhile (·.startsWith "#")
      let title := file.toString
      terms := terms ++ "\n".intercalate (["", "", title, "".pushn '=' title.length, ""] ++ if comment.isEmpty then lines else comment)
  return terms

/-- Whether `file` was made with this key, which stands for everything that goes into it. -/
def isMade (file : FilePath) (key : String) : IO Bool := do
  let stamp := file.addExtension "key"
  unless (← file.pathExists) && (← stamp.pathExists) do return false
  return (← IO.FS.readFile stamp) == key

/-- Makes `file` and keeps its key beside it. There is no key if the work was cut short. -/
def make (file : FilePath) (key : String) (work : IO Unit) : IO Unit := do
  let stamp := file.addExtension "key"
  if ← stamp.pathExists then IO.FS.removeFile stamp
  if let some folder := file.parent then IO.FS.createDirAll folder
  work
  IO.FS.writeFile stamp key

/-! ### Tools and sources from elsewhere -/

structure Emscripten where
  tools : FilePath
  environment : Array (String × Option String)

def Emscripten.run (emscripten : Emscripten) (tool : String) (arguments : Array String) : IO Unit :=
  Wasm.run (emscripten.tools / tool) arguments (environment := emscripten.environment)

/-- Where Emscripten belongs: in the folder that `EMSDK` names, or else in `~/.cache/typeproof/emsdk`. -/
def emscriptenFolder : IO FilePath := do
  if let some folder ← IO.getEnv "EMSDK" then return folder
  let some home ← IO.getEnv "HOME" | throw <| .userError "Set EMSDK to the folder for Emscripten."
  return FilePath.mk home / ".cache" / "typeproof" / "emsdk"

/-- Where Emscripten has its own Python on a Mac. -/
def pythonFolder (root : FilePath) : FilePath := root / "python" / s!"{pythonVersion}_64bit"

/-- Installs Emscripten's Python on a Mac. Emscripten would do so by itself, but it needs a Python for that which is later than
the one in Apple's command line tools. -/
def installPython (root : FilePath) : IO Unit := do
  let folder := pythonFolder root
  let architecture := if System.Platform.target.startsWith "x86_64" then "x86_64" else "arm64"
  let archive := s!"python-{pythonVersion}-0-macos-{architecture}.tar.gz"
  run "curl" #["--fail", "--silent", "--show-error", "--location", "--remote-name",
    s!"https://storage.googleapis.com/webassembly/emscripten-releases-builds/deps/{archive}"] (folder := root)
  IO.FS.createDirAll folder
  run "tar" #["-xf", (root / archive).toString, "-C", folder.toString, "--strip-components", "1"]
  IO.FS.removeFile (root / archive)
  IO.FS.writeFile (folder / ".emsdk_version") s!"python-{pythonVersion}-64bit"

/-- Finds Emscripten in its folder, and installs it there if it is missing, unfinished, or another version. -/
def findEmscripten : IO Emscripten := do
  let root ← emscriptenFolder
  let tools := root / "upstream" / "emscripten"
  let version := tools / "emscripten-version.txt"
  let installed ← try IO.FS.readFile version catch _ => pure ""
  let config := root / ".emscripten"
  let writtenLast := #[root / "upstream" / ".emsdk_version", config]
  unless installed.contains emscriptenVersion && (← writtenLast.allM (·.pathExists)) do
    say s!"Installing Emscripten {emscriptenVersion} in {root}"
    IO.FS.createDirAll root
    let git (arguments : Array String) := run "git" arguments (folder := root)
    git #["init", "--quiet"]
    git #["fetch", "--quiet", "--depth=1", "https://github.com/emscripten-core/emsdk", "tag", emscriptenVersion]
    git #["checkout", "--quiet", emscriptenVersion]
    if System.Platform.isOSX then installPython root
    run (root / "emsdk") #["install", emscriptenVersion]
    run (root / "emsdk") #["activate", emscriptenVersion]
  let mut environment := #[("EM_CONFIG", some config.toString), ("EMCC_CORES", some (toString (← countWorkers)))]
  let python := pythonFolder root / "bin" / "python3"
  if ← python.pathExists then environment := environment.push ("EMSDK_PYTHON", some python.toString)
  return { tools, environment }

/-- Fetches the C++ source of the runtime for exactly this version of Lean. -/
def findRuntime : IO FilePath := do
  let patch ← IO.FS.realPath ("Wasm" / "runtime" / "lean.patch")
  let folder := cache / s!"lean4-{hash (← IO.FS.readFile patch)}"
  unless ← folder.pathExists do
    say "Fetching the source of Lean's runtime"
    let unfinished := folder.addExtension "unfinished"
    if ← unfinished.pathExists then IO.FS.removeDirAll unfinished
    IO.FS.createDirAll cache
    run "git" #["clone", "--quiet", "--filter=blob:none", "--no-checkout", "--depth=1",
      s!"--branch=v{Lean.versionString}", "https://github.com/leanprover/lean4",
      unfinished.toString]
    let git (arguments : Array String) := run "git" arguments (folder := unfinished)
    git #["sparse-checkout", "set", "src/include", "src/runtime", "src/util"]
    git #["checkout", "--quiet", Lean.githash]
    git #["apply", patch.toString]
    IO.FS.rename unfinished folder
  return folder / "src"

/-! ### From Lean to C -/

/-- Whether a module comes with Lean. Its C does not, so that has to be made. -/
def isTheirs (module : Name) : Bool := module.getRoot ∈ [`Init, `Std]

/-- A module and what it needs when it runs, with every module after its own imports. -/
partial def withImports (root : Name) : IO (Array Name) := do
  let (_, _, modules) ← (visit root).run ({}, #[])
  return modules
where
  visit (module : Name) : StateT (NameSet × Array Name) IO Unit := do
    if (← get).1.contains module then return
    modify fun (seen, modules) => (seen.insert module, modules)
    let (data, _) ← readModuleData (← findOLean module)
    for dependency in data.imports do
      unless dependency.isMeta do visit dependency.module
    modify fun (seen, modules) => (seen, modules.push module)

/-- Functions that the C++ of the runtime calls, by their names in C. -/
def calledByRuntime : Array Name := #[`lean_io_error_to_string, `lean_io_eprintln, `lean_list_to_array, `lean_stream_of_handle]

/-- A function in the form from which Lean makes C, or a name in C that stands for one of another module. -/
structure Function where
  /-- The module whose C has it. -/
  module? : Option Name := none
  isConstant : Bool := false
  calls : Array Name

partial def callsIn (body : IR.FnBody) (found : Array Name := #[]) : Array Name :=
  match body with
  | .vdecl _ _ (.fap function _) rest | .vdecl _ _ (.pap function _) rest => callsIn rest (found.push function)
  | .jdecl _ _ body rest => callsIn rest (callsIn body found)
  | .case _ _ _ branches => branches.foldl (fun found branch => callsIn branch.body found) found
  | body => if body.isTerminal then found else callsIn body.body found

unsafe def readFunctions (module : Name) : IO (Array (Name × Function)) := do
  let olean ← findOLean module
  let code := olean.withExtension "ir"
  let outside ← readModuleDataParts #[olean]
  let inside ← if ← code.pathExists then readModuleDataParts #[code.addExtension "sig", code] else pure outside
  let entries (parts : Array (ModuleData × CompactedRegion)) (extension : Name) : Array EnvExtensionEntry :=
    ((parts.back?.bind (·.1.entries.find? (·.1 == extension))).map (·.2)).getD #[]
  let declarations : Array IR.Decl := unsafeCast (entries inside IR.declMapExt.name)
  -- What `initialize` has made: constants, each with the function that sets it.
  let setters : Array (Name × Name) := unsafeCast (entries inside regularInitAttr.ext.name)
  let setters := Std.HashMap.ofArray setters
  let exports : Array (Name × Name) := unsafeCast (entries outside exportAttr.ext.name)
  let functions := declarations.map fun
    | .fdecl name parameters _ body _ =>
      (name, { module? := module, isConstant := parameters.isEmpty, calls := callsIn body setters[name]?.toArray })
    | .extern name _ _ data =>
      let nameInC := match getExternEntryFor data `c with
        | some (.standard _ nameInC) => #[.mkSimple nameInC]
        | _ => #[]
      (name, { calls := nameInC })
  return functions ++ exports.map fun (name, nameInC) => (nameInC, { calls := #[name] })

/-- Leaves out the modules of Init and Std that have nothing for the others to call. Nearly nine in ten have only proofs, or what
other programs need. -/
unsafe def withoutIdle (modules : Array Name) : IO (Array Name) := do
  let mut functions : Std.HashMap Name Function := {}
  let mut constants : Std.HashMap Name (Array Name) := {}
  let mut called := calledByRuntime
  for module in modules do
    let own ← readFunctions module
    functions := functions.insertMany own
    if isTheirs module then constants := constants.insert module ((own.filter (·.2.isConstant)).map (·.1))
    else called := called ++ own.map (·.1)
  let mut seen := Std.HashSet.ofArray called
  let mut busy : NameSet := {}
  repeat
    let some name := called.back? | break
    called := called.pop
    let some { module?, calls, .. } := functions[name]? | continue
    let mut next := calls
    if let some module := module? then
      -- A module sets all of its constants at the start.
      unless busy.contains module do next := next ++ constants.getD module #[]
      busy := busy.insert module
    for name in next do
      unless seen.contains name do
        seen := seen.insert name
        called := called.push name
  return modules.filter fun module => !isTheirs module || busy.contains module

/--
Cuts a module's initializer down to the module's own declarations, and says what it is called unless
that leaves nothing to do. The generated one starts with those of all its imports. The finished
program calls each initializer itself, in order, and the chains would take up half of it.
-/
def isolateInitializer (c : String) : String × Option String := Id.run do
  let lines := (c.splitOn "\n").toArray
  let some first := lines.findIdx? fun line =>
      line.endsWith "(uint8_t builtin) {" &&
        (line.startsWith "LEAN_EXPORT lean_object* initialize_" ||
          line.startsWith "LEAN_EXPORT lean_object* runtime_initialize_")
    | return (c, none)
  let name := (lines[first]!.drop "LEAN_EXPORT lean_object* ".length).takeWhile (· != '(')
  let mut kept := lines.extract 0 (first + 1)
  let mut steps := 0
  let mut index := first + 1
  while index < lines.size do
    let line := lines[index]!
    if line.startsWith "res = " && line.endsWith "(builtin);" then
      index := index + 3
    else
      kept := kept.push line
      steps := steps + 1
      index := index + 1
      if line == "}" then break
  let boilerplate := 6
  return ("\n".intercalate kept.toList, if steps > boilerplate then some name.toString else none)

/-- Writes the C for each module and returns the initializers to call, in order. -/
def generateC (modules : Array Name) (folder : FilePath) : IO (Array String) := do
  let sysroot ← findSysroot
  let sources := sysroot / "src" / "lean"
  let generated (module : Name) := modToFilePath (".lake" / "build" / "ir") module "c"
  let missing ← modules.filterM fun module => do
    if isTheirs module then return !(← (modToFilePath folder module "c").pathExists)
    unless ← (generated module).pathExists do
      throw <| .userError s!"Only Init and Std work in a browser, but something imports {module}."
    return false
  unless missing.isEmpty do
    say s!"Generating C for {missing.size} modules of Init and Std"
  inParallel missing fun module => do
    let target := modToFilePath folder module "c"
    let whole := target.addExtension "whole"
    if let some parent := target.parent then IO.FS.createDirAll parent
    run (sysroot / "bin" / "lean") #["-j1", s!"--root={sources}", s!"--c={whole}",
      (modToFilePath sources module "lean").toString]
    IO.FS.writeFile whole (isolateInitializer (← IO.FS.readFile whole)).1
    IO.FS.rename whole target
  let initializers ← mapAtOnce modules fun module => do
    let target := modToFilePath folder module "c"
    if isTheirs module then return (isolateInitializer (← IO.FS.readFile target)).2
    let (c, initializer) := isolateInitializer (← IO.FS.readFile (generated module))
    writeFile target c
    return initializer
  return initializers.filterMap id

/-- The C function that initializes every module. -/
def initializeAll (initializers : Array String) : String :=
  let declarations := initializers.map fun name => s!"lean_object* {name}(uint8_t builtin);"
  "\n".intercalate <| #["#include <lean/lean.h>"].toList ++ declarations.toList ++ [
    "typedef lean_object* (*initializer)(uint8_t builtin);",
    s!"static const initializer initializers[] = \{{", ".intercalate initializers.toList}};",
    "lean_object* bridge_initialize_modules(void) {",
    "for (size_t i = 0; i < sizeof(initializers) / sizeof(initializer); i++) {",
    "lean_object* res = initializers[i](1);",
    "if (lean_io_result_is_error(res)) return res;",
    "lean_dec_ref(res);",
    "}",
    "return lean_io_result_mk_ok(lean_box(0));",
    "}",
    ""]

/-! ### From C to WebAssembly -/

/-- The parts of the runtime that work in a browser. `Wasm/runtime` stands in for the others. -/
def runtimeFiles : Array String :=
  #["alloc", "apply", "byteslice", "exception", "hash", "interrupt", "memory", "mpn", "mpz",
    "object", "object_ref", "platform", "sharecommon", "stackinfo", "thread", "utf8"]

structure Job where
  tool : String := "emcc"
  source : FilePath
  object : FilePath
  flags : Array String

def Job.key (job : Job) (headers : Array String) : IO String :=
  return toString <| hash (emscriptenVersion, headers, job.flags, ← IO.FS.readFile job.source)

def Job.run (job : Job) (emscripten : Emscripten) : IO Unit :=
  emscripten.run job.tool <|
    job.flags ++ #["-c", job.source.toString, "-o", job.object.toString]

unsafe def build (root : Name) (output : FilePath) : IO Unit := do
  let emscripten ← findEmscripten
  let runtime ← findRuntime
  run "lake" #["build", root.toString]
    (environment := #[("LEAN_NUM_THREADS", toString (← countWorkers))])
  let sysroot ← findSysroot
  initSearchPath sysroot [".lake" / "build" / "lib" / "lean"]
  let modules ← withoutIdle (← withImports root)
  let initializers ← generateC modules (cache / "c")
  let entry := cache / "entry" / s!"{root}.c"
  writeFile entry (initializeAll initializers)

  let own : FilePath := "Wasm" / "runtime"
  let flags := #["-O2", "-DNDEBUG", "-DLEAN_EMSCRIPTEN", "-mtail-call", s!"-I{own / "include"}",
    s!"-I{sysroot / "include"}"]
  let cppFlags := flags ++ #["-std=c++20", "-DLEAN_BUILD_TYPE=Release",
    s!"-DLEAN_GITHASH=\"{Lean.githash}\"", s!"-I{runtime}"]
  let object (group name : String) := cache / "o" / group / s!"{name}.o"
  let jobs : Array Job :=
    modules.map (fun module => {
      source := modToFilePath (cache / "c") module "c"
      object := modToFilePath (cache / "o" / "lean") module "o"
      flags }) ++
    runtimeFiles.map (fun name => {
      tool := "em++"
      source := runtime / "runtime" / s!"{name}.cpp"
      object := object "runtime" name
      flags := cppFlags }) ++
    #["bridge", "io", "mimalloc"].map (fun name => {
      tool := "em++"
      source := own / s!"{name}.cpp"
      object := object "runtime" name
      flags := cppFlags }) ++
    #[{ source := entry, object := object "entry" root.toString, flags }]
  let headers := (← (own / "include").walkDir).filter (·.extension == some "h")
  let headers ← (headers.qsort (·.toString < ·.toString)).mapM IO.FS.readFile
  let jobs ← mapAtOnce jobs fun job => return (job, ← job.key headers)
  let changed ← jobs.filterM fun (job, key) => return !(← isMade job.object key)
  unless changed.isEmpty do
    say s!"Compiling {changed.size} files to WebAssembly"
    inParallel changed fun (job, key) => make job.object key (job.run emscripten)

  let objects := cache / "entry" / s!"{root}.txt"
  let wasm := cache / "entry" / s!"{root}.wasm"
  let linking := #["-O2", "-mtail-call", s!"@{objects}", "-o", wasm.toString,
    "-sSTANDALONE_WASM", "--no-entry", "-sALLOW_MEMORY_GROWTH", "-sSTACK_SIZE=1MB",
    "-Wl,--stack-first,--fatal-warnings",
    "-sEXPORTED_FUNCTIONS=_typeproof_start,_typeproof_dispatch,_typeproof_unpack"]
  let key := toString <| hash (linking, jobs.map fun (job, key) => (job.object.toString, key))
  unless ← isMade wasm key do
    IO.FS.writeFile objects <| "\n".intercalate (jobs.map (·.1.object.toString)).toList
    make wasm key (emscripten.run "em++" linking)
    say s!"The browser client has {(← wasm.metadata).byteSize} bytes."
  IO.FS.createDirAll output
  copyChanged wasm (output / "typeproof.wasm")
  for file in ← FilePath.readDir "shim" do
    copyChanged file.path (output / file.fileName)
  writeChanged (output / "licences.txt") (← readTerms).toUTF8

end Wasm

unsafe def main (arguments : List String) : IO UInt32 := do
  let (root, output) ← match arguments with
    | [] => pure ("Web", ".lake/build/web")
    | [root] => pure (root, s!".lake/build/{root}")
    | root :: output :: _ => pure (root, output)
  Wasm.build root.toName output
  return 0
