namespace Tex

/-- What TeX Live calls a file in the current folder. -/
def pathInFolder (name : String) : String := if name.startsWith "./" then name else s!"./{name}"

/-- The name of a file that was found at `path`, where the case of the letters may be different. -/
def nameOnDisk (name path : String) : String :=
  let file := (path.splitOn "/").getLastD path
  let found := s!"{name.dropEnd file.length}{file}"
  if found.toLower == name.toLower then found else name

structure FileAccess where
  read : String → IO (Option ByteArray)
  write : String → ByteArray → IO Unit
  /-- Every file with this name, the one that `read` finds first. Each tree of fonts has a `pdftex.map`. -/
  readAll : String → IO (Array ByteArray) := fun name => return (← read name).toArray
  /-- When the file that `read` finds was last changed, in seconds since the start of 1970 in UTC. -/
  modified : String → IO (Option Int) := fun _ => return none
  /-- How many bytes the file has that `read` finds. -/
  size : String → IO (Option Nat) := fun name => return (← read name).map (·.size)
  /-- What the file that `read` finds is called where people look for it: by its path in the project, or by an absolute path
  if it is not part of that. -/
  path : String → IO String := pure
  /-- Where TeX Live would say that the file is that `read` finds. -/
  pathInTexLive : String → IO String := fun name => return pathInFolder name
  /-- The files of the project whose names have one of these endings, by their paths in it. Capital letters make no difference. -/
  ownFiles : List String → IO (Array String) := fun _ => return #[]
  /-- The names of such files in the TeX trees, without their folders. -/
  treeFiles : List String → IO (Array String) := fun _ => return #[]
  /-- Deletes a file from the output folder, if it is there. Folders stay. -/
  remove : String → IO Unit := fun _ => return
  /-- Gives a file in the output folder another name. It is as old as before then, which some packages go by. -/
  rename : String → String → IO Unit := fun source target => do
    let some bytes ← read source | return
    write target bytes
    remove source
  /-- The names of the files in a folder of the output folder, sorted. There are none if the folder is missing. -/
  list : String → IO (Array String) := fun _ => return #[]
  /-- Looks at all files again, because they may have changed since the last pass. -/
  renew : IO Unit := return

/-- A program that documents can run with `\write18`, or with a `|` before the command where a name of a file could be. It
gets its arguments, and reads and writes only through `FileAccess`. If it fails, it returns what to tell the author. -/
abbrev Program := FileAccess → List String → IO (Option String)

/-- The file to which a program writes what it prints. That is what a document reads through `|`. -/
def standardOutput : String := "/dev/stdout"

/-- Runs something that can print, and returns what it has printed, too. -/
def FileAccess.printedBy {α : Type} (files : FileAccess) (run : FileAccess → IO α) : IO (α × ByteArray) := do
  let output ← IO.mkRef ByteArray.empty
  let result ← run { files with write := fun name bytes =>
    if name == standardOutput then output.modify (· ++ bytes) else files.write name bytes }
  return (result, ← output.get)

end Tex
