import Tex.PdfTeX.System
import Tex.XeTeX.Codes

/-!
# Files

TeX reads a file whole when it opens it, and writes one whole when it closes it, all through `FileAccess`.
-/

namespace Tex.Engine

/-- §519. The name of a file whose parts are numbered strings. -/
def fileName (name area ext : StrNumber) : TexM String := do
  return decode ((← stringBytes area) ++ (← stringBytes name) ++ (← stringBytes ext))

/-- The contents of a file, or `none` if it cannot be read. Packages take a system without `/dev/null` for Windows. -/
def readBytes (name : String) : TexM (Option ByteArray) := do
  if name == "/dev/null" then return some .empty
  match ← ((← env).files.read name).toBaseIO with
  | .ok bytes => return bytes
  | .error _ => return none

/-- The file that a name stands for in extended mode, with its contents. If there is one with `.tex` after the name, that
is it. -/
def findInput (name : String) : TexM (Option (String × ByteArray)) := do
  if !name.endsWith ".tex" then
    if let some bytes ← readBytes s!"{name}.tex" then return some (s!"{name}.tex", bytes)
  return (← readBytes name).map (name, ·)

/-- Asks something about the file that a name stands for in extended mode. LaTeX finds out by its size whether there is one, so that of
`/dev/null` is 0. -/
def askInput {α : Type} (question : FileAccess → String → IO (Option α)) (name : String) : TexM (Option α) := do
  let files := (← env).files
  let files := { files with size := fun name => if name == "/dev/null" then return some 0 else files.size name }
  let ask (name : String) : TexM (Option α) := return (← (question files name).toBaseIO).toOption.join
  if !name.endsWith ".tex" then
    if let some answer ← ask s!"{name}.tex" then return some answer
  ask name

/-- Writes a file, and returns whether that worked. -/
def writeBytes (name : String) (bytes : ByteArray) : Proc Bool := proc do
  return (← ((← env).files.write name bytes).toBaseIO) matches .ok _

/-- What `TextFile.source` and `TextFile.origins` are for the file that `FileAccess` knows by this name. A file of the project
gets its places when it is opened for the first time. -/
private def sourceOf (name : String) (bytes : ByteArray) (reading : Nat) : TexM (SourcePlace × Origins) := do
  let env ← env
  if let some origins := (← env.origins.get)[name]? then return (ownSource, origins)
  let path := (← (env.files.path name).toBaseIO).toOption.getD name
  if path.startsWith "/" || path.startsWith "|" then return (0, {})
  let (file, version, room) ← match env.knowledge?, reading with
    | some knowledge, reading + 1 => do
      let { path := file, version, .. } := (← knowledge.dealings.get).readings[reading]!
      pure (file, version, roomFor bytes)
    | _, _ => pure ("", 0, bytes.size + 1)
  let sources ← env.sources.get
  if let some source := sources.find? fun source => source.path == path && source.version == version && source.edits.isEmpty then
    return (source.start, {})
  let lines := (XeTex.lineStarts bytes).push (bytes.size + 1)
  let source : SourceFile := { path, file, version, first := firstFreePlace sources, room, lines, opener := ← currentPlace }
  env.sources.set (sources.push source)
  return (source.start, {})

/-- An encoding by its number, and its name if ICU has one for it; `none` if it is up to the start of a file. -/
def encodingOf? (mode : Int32) (name : StrNumber) : TexM (Option XeTex.Encoding) := do
  if mode == inputAuto then return none
  if mode == inputUtf8 then return some .utf8
  if mode == inputUtf16BE || mode == inputUtf16LE then return some (.utf16 (mode == inputUtf16BE))
  if mode == inputBytes then return some .bytes
  return some ((XeTex.Encoding.ofName? (decode (← stringBytes name))).getD .bytes)

/-- The encoding of a file that is being opened, and how many bytes at its start only say that. -/
private def encodingFor (bytes : ByteArray) : TexM (XeTex.Encoding × Nat) := do
  if !(← isXeTeX.get) then return (.utf8, 0)
  if let some encoding ← encodingOf? (← xeTeXDefaultInputMode.get) (← xeTeXDefaultInputEncoding.get) then return (encoding, 0)
  return XeTex.Encoding.ofStart bytes

/-- Notes how much the job has used of a file that it is about to close. -/
private def leave (files : IO.Ref (Array TextFile)) (k : Int32) : Proc Unit := proc do noteUse (← files.get)[k.toNatClampNeg]!

/-- §27. Opens a text file for reading, and returns the name that it has, or `none` if there is no such file. What a program
prints can be read like a file whose name is the command after a `|`. -/
def openIn (files : IO.Ref (Array TextFile)) (k : Int32) (name : String) : TexM (Option String) := do
  let found? ← if let some command := name.dropPrefix? "|" then do pure ((← outputOf command.copy).map (name, ·))
    else if ← eTeXMode.get then findInput name
    else do pure ((← readBytes name).map (name, ·))
  let some (name, bytes) := found? | return none
  let { shell, hasShell, knowledge?, .. } ← env
  if shell.isNeededBy name bytes then hasShell.set true
  let reading ← if name.startsWith "|" then pure 0 else knowledge?.elim (pure 0) fun knowledge => return (← knowledge.dealings.get).latest
  let (source, origins) ← if ← marksSources.get then sourceOf name bytes reading else pure (0, {})
  let (encoding, next) ← encodingFor bytes
  -- The first bytes can say what the encoding is.
  if reading > 0 then knowledge?.forM (·.start reading (if ← isXeTeX.get then 4 else 0))
  leave files k
  files.modify (·.set! k.toNatClampNeg { bytes, encoding, next, source, origins, reading })
  return some name

/-- §28 -/
def closeIn (files : IO.Ref (Array TextFile)) (k : Int32) : Proc Unit := proc do
  leave files k
  files.modify (·.set! k.toNatClampNeg {})

/-- §27. Opens the file of a `\write` stream, which empties it. -/
def openOut (stream : Int32) (name : String) : Proc Bool := proc do
  let isOpen ← writeBytes name .empty
  if isOpen then (← env).writeFile.modify (·.set! stream.toNatClampNeg { name })
  return isOpen

/-- §28. Writes out what a `\write` stream has collected. -/
def closeOut (stream : Int32) : Proc Unit := proc do
  let env ← env
  let { name, bytes, origins } := (← env.writeFile.get)[stream.toNatClampNeg]!
  discard (writeBytes name bytes)
  if ← marksSources.get then env.origins.modify (·.insert name origins)
  env.writeFile.modify (·.set! stream.toNatClampNeg {})

end Tex.Engine
