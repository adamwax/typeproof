import Collab.FileTree
import Web.Effect

/-! Files and folders that someone brings to a project. The browser only tells what is directly in a folder, so each is read on its own. -/

namespace Web

open Collab (DocId isClutter)

/-- Something to say about a file that somebody uploads. The words may name it themselves. -/
structure Remark where
  name : Option String := none
  words : String
deriving Repr, Inhabited

namespace Remark

/-- A list in words. Only the first of many are in it. -/
private def listed : List String → String
  | [] => ""
  | [one] => one
  | [one, other] => s!"{one} and {other}"
  | [one, other, last] => s!"{one}, {other} and {last}"
  | one :: other :: rest => s!"{one}, {other} and {rest.length} others"

/-- Says all of it. Files with the same thing to say about them are named together. -/
def told (remarks : List Remark) : String :=
  " ".intercalate <| (remarks.map (·.words)).eraseDups.map fun words =>
    let names := remarks.filterMap fun remark => if remark.words == words then remark.name else none
    if names.isEmpty then words else s!"{listed names}: {words}"

/-- Says of files that they stay here. -/
def leftOut (names : List String) (reason : String) : Option Remark :=
  if names.isEmpty then none
  else some { words := s!"{listed (names.map (s!"“{·}”"))} {if names.length = 1 then "is" else "are"} left out, because {reason}." }

end Remark

/-- What someone has brought at once. It goes to the project when the browser has read all folders in it. -/
structure Haul where
  /-- The folder of the project that it is for. -/
  parent : Option DocId := none
  /-- The folders that the browser is still reading, each with its path and a slash behind that. -/
  reading : List (FileId × String) := []
  /-- The files, by their paths, and the folders with nothing in them, whose paths end in a slash. -/
  found : Array File := #[]
  /-- The paths of what the browser cannot read. -/
  unread : Array String := #[]
  /-- How many files and folders there are, as far as that is known. -/
  count : Nat := 0
deriving Inhabited

namespace Haul

/-- The most files and folders that someone can bring at once. A zip can have as many. -/
def most : Nat := 5000

def isDone (haul : Haul) : Bool := haul.reading.isEmpty

def isTooMuch (haul : Haul) : Bool := most < haul.count

/-- Takes in files and folders that are in the folder at `path`, and has the browser read these folders. -/
def add (files : Array File) (path : String := "") : Act Haul Unit := do
  for file in files do
    let name := path ++ file.name
    if isClutter name then cause (.forgetFile file.id)
    else if file.isFolder then
      modify fun haul => { haul with reading := (file.id, s!"{name}/") :: haul.reading, count := haul.count + 1 }
      cause (.readFolder file.id)
    else modify fun haul => { haul with found := haul.found.push { file with name }, count := haul.count + 1 }

/-- Takes in what the browser has found in a folder. -/
def unfold (folder : FileId) (inside : Array File) (unread : Array String) : Act Haul Unit := do
  let haul ← get
  let path := (haul.reading.lookup folder).getD ""
  set { haul with reading := haul.reading.filter (·.1 != folder), unread := haul.unread ++ unread.map (path ++ ·) }
  if unread.isEmpty && inside.all (isClutter ·.name) then
    modify fun haul => { haul with found := haul.found.push { id := folder, name := path, size := 0, mediaType := "", isFolder := true } }
  else cause (.forgetFile folder)
  add inside path

/-- Lets go of everything in it. -/
def drop (haul : Haul) : Act Haul Unit := do
  for file in haul.found do cause (.forgetFile file.id)
  for (folder, _) in haul.reading do cause (.forgetFile folder)

end Haul

end Web
