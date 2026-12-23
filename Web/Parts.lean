import Collab.FileTree
import Collab.Index
import Web.Highlight

/-! Which files a document is made of, and in which language each of them is. -/

namespace Web.Parts

open Collab (DocId FileIndex pathFrom?)
open Std (HashMap)

private def folderOf (path : String) : String := "/".intercalate (path.splitOn "/").dropLast

/-- How many files are followed at most, because files can read each other. -/
private def most : Nat := 1000

/-- The files that a document is made of, in the order in which it reads them, and each as often. With each comes the dictionary
for its language, unless that is the main one. `root` is the main file, and `index` says what is in a file. Like TeX, this looks
next to the main file first and then at the top, and takes a file whose name differs in its capitals if there is no other. -/
partial def of (paths : Array (DocId × String)) (root : DocId) (index : DocId → FileIndex) : Array (DocId × Option String) :=
  let alike := paths.foldl (init := ({} : HashMap String DocId)) fun files (doc, path) => files.insert path.toLower doc
  let files := paths.foldl (init := alike) fun files (doc, path) => files.insert path doc
  let folders : HashMap DocId String := .ofArray (paths.map fun (doc, path) => (doc, folderOf path))
  let find? (reader : DocId) (name : String) : Option DocId :=
    [folders.getD root "", "", folders.getD reader ""].findSome? fun folder =>
      [s!"{name}.tex", name].findSome? fun name => do
        let path ← pathFrom? folder name
        files[path]? <|> files[path.toLower]?
  let rec go (doc : DocId) (language : Option String) (readers : List DocId) (parts : Array (DocId × Option String)) :
      Array (DocId × Option String) :=
    if readers.contains doc || most ≤ parts.size then parts
    else
      let { reads, language := own, .. } := index doc
      let language := own <|> language
      reads.foldl (init := parts.push (doc, language)) fun parts (name, changed) =>
        ((find? doc name).map (go · (changed <|> language) (doc :: readers) parts)).getD parts
  go root none [] #[]

/-- Whether a file is a package or a class, which has little for readers. -/
private def isCode (path : String) : Bool := [".sty", ".cls", ".def", ".clo"].any (path.toLower.endsWith ·)

/-- The dictionary for each source that has something for readers, once it is known what is in it. One that is no part of the
document can choose a language of its own. A document can leave that to a package or a class. -/
def dictionaries (paths : Array (DocId × String)) (parts : Array (DocId × Option String)) (index? : DocId → Option FileIndex) :
    HashMap DocId String :=
  let chosen? (doc : DocId) : Option String := (index? doc).bind (·.mainLanguage)
  let (code, sources) := (paths.filter fun (_, path) => Highlight.Language.ofPath path == .tex).partition (isCode ·.2)
  let main? := parts[0]?.bind (·.2) <|> parts.reverse.findSome? (chosen? ·.1) <|> code.findSome? (chosen? ·.1)
  let main := main?.getD Latex.usualDictionary
  let read := parts.foldl (init := ({} : HashMap DocId String)) fun all (doc, language) => all.insertIfNew doc (language.getD main)
  .ofArray <| sources.filterMap fun (doc, _) => (index? doc).map fun { language, .. } =>
    (doc, (read[doc]? <|> language <|> chosen? doc).getD main)

end Web.Parts
