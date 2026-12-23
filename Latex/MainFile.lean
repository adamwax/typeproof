import Collab.FileTree
import Latex.Argument

/-!
Which file of a project is the one to compile. A document needs a class and a text, which start with `\documentclass` and
`\begin{document}`. Either can be in a file that the main one reads.

A few files are only there to compile a document in another way, such as `\def\isDraft{}\input{main}`. They are not what most people
want to see first, unless that document cannot do without what they define.
-/

namespace Latex

open Argument
open Collab (pathFrom?)
open Std (HashMap HashSet)
open Web.Highlight (isLetter)
open Web.Text (between byteAt scan)

/-- How a file mentions a name: it reads a file, or it defines or uses a command. One that asks for a command as `\ifdefined` does can do
without it, and so that counts as defining it. -/
inductive Mention
  | reads
  | defines
  | uses
deriving BEq, Hashable

/-- What a TeX file says about its part in a document. -/
structure Source where
  path : String
  /-- How long its text is. -/
  length : Nat
  hasClass : Bool := false
  hasText : Bool := false
  names : HashSet (Mention × String) := ∅
deriving Inhabited

/-- How many bytes of names are taken from the files of a project. Large projects need less than half of that, and a hostile one cannot
hold up the server. -/
private def mostNames : Nat := 1000000

/-- The TeX files of a project. -/
structure Sources where
  files : Array Source := #[]
  /-- How many bytes of names are still taken from them. -/
  room : Nat := mostNames

namespace Sources

/-- Commands that define the next one or ask for it. -/
private def introductions : List String := [
  "def", "gdef", "edef", "xdef", "let", "newif", "newcommand", "providecommand", "DeclareRobustCommand", "NewDocumentCommand",
  "ProvideDocumentCommand", "DeclareDocumentCommand", "ifdefined", "ifdef", "ifundef", "ifx"]

/-- Reads on from the byte offset `index`. The last two commands before it are `last` and `before`. -/
private partial def read (text : String) (index : Nat) (last before : String) (source : Source) (room : Nat) : Source × Nat :=
  let start := scan text (fun byte => byte == 0x5C || byte == 0x25) index
  if text.utf8ByteSize ≤ start then (source, room)
  else if byteAt text start == 0x25 then read text (scan text (fun byte => byte == 0x0A || byte == 0x0D) start) last before source room
  else
    let stop := scan text (!isLetter ·) (start + 1)
    if stop == start + 1 then read text (start + 2) last before source room
    else
      let command := between text (start + 1) stop
      let take (mentions : List Mention) (name : String) : Source × Nat :=
        mentions.foldl (init := (source, room)) fun (source, room) mention =>
          if room < name.utf8ByteSize || source.names.contains (mention, name) then (source, room)
          else ({ source with names := source.names.insert (mention, name) }, room - name.utf8ByteSize)
      let (source, room) := match command with
        | "documentclass" | "documentstyle" => ({ source with hasClass := true }, room)
        | "begin" =>
          ({ source with hasText := source.hasText || (braces? text stop).any (Argument.of text · == "document") }, room)
        | "input" | "include" | "subfile" | "subfileinclude" =>
          let file := match braces? text stop with
            | some file => file.of text
            | none => between text stop (scan text (fun byte => byte < 0x20 || byte == 0x25 || byte == 0x5C || byte == 0x7D) stop)
          take [.reads] file.trimAscii.copy
        | _ => take (if introductions.contains last || before == "ifx" then [.uses, .defines] else [.uses]) command
      read text stop command last source room

/-- Looks into a single file. -/
def _root_.Latex.Source.of (path text : String) : Source := (read text 0 "" "" { path, length := text.utf8ByteSize } mostNames).1

/-- Looks into a file, if it is a TeX file. No main file is in more than ten folders. -/
def add (sources : Sources) (path : String) (content : ByteArray) : Sources :=
  if !path.toLower.endsWith ".tex" || 10 < (path.splitOn "/").length then sources
  else
    let (source, room) := read (String.fromUTF8Lossy content) 0 "" "" { path, length := content.size } sources.room
    { files := sources.files.push source, room }

/-- The files of a project, and which of them read which others. -/
private structure Reading where
  sources : HashMap String Source
  parts : HashMap String (Array String)
  readers : HashMap String (Array String) := ∅

/-- The file that another one reads as `name`. LaTeX starts from the folder of the main file, which is that of the reader or one further
out. -/
private def find? (sources : HashMap String Source) (reader name : String) : Option String :=
  let folder := (reader.splitOn "/").dropLast
  (List.range (folder.length + 1)).findSome? fun steps => [s!"{name}.tex", name].findSome? fun name =>
    (pathFrom? ("/".intercalate (folder.take (folder.length - steps))) name).filter sources.contains

private def Reading.of (files : Array Source) : Reading :=
  let sources := .ofArray (files.map fun source => (source.path, source))
  let parts := .ofArray <| files.map fun { path, names, .. } =>
    (path, names.toArray.filterMap fun (mention, name) => if mention == .reads then find? sources path name else none)
  { sources, parts, readers := parts.fold (init := ∅) fun all reader parts =>
      parts.foldl (init := all) fun all part => all.alter part fun readers => some ((readers.getD #[]).push reader) }

/-- What can be reached from some files over the `next` ones. They are only in it themselves if something leads back to them. -/
private partial def reached (next : HashMap String (Array String)) (waiting : List String) (found : HashSet String := ∅) :
    HashSet String :=
  match waiting with
  | [] => found
  | path :: waiting =>
    let (waiting, found) := (next.getD path #[]).foldl (init := (waiting, found)) fun (waiting, found) path =>
      if found.contains path then (waiting, found) else (path :: waiting, found.insert path)
    reached next waiting found

/-- A file with all that it reads. -/
private def Reading.whole (reading : Reading) (path : String) : HashSet String := (reached reading.parts [path]).insert path

/-- The files that have something in them, or in what they read. -/
private def Reading.with (reading : Reading) (has : Source → Bool) : HashSet String :=
  let own := reading.sources.valuesArray.filterMap fun source => if has source then some source.path else none
  (reached reading.readers own.toList).insertMany own

/-- Whether a document uses commands that only the files around it define. -/
private def Reading.lacks (reading : Reading) (path : String) (around : HashSet String) : Bool :=
  let inside := reading.whole path
  let commands (mention : Mention) (paths : HashSet String) : HashSet String := paths.fold (init := ∅) fun all path =>
    (reading.sources[path]?).elim all fun { names, .. } => names.fold (init := all) fun all (other, name) =>
      if other == mention then all.insert name else all
  let (used, defined) := (commands .uses inside, commands .defines inside)
  (commands .defines (around.filter (!inside.contains ·))).any fun command => used.contains command && !defined.contains command

/-- How the names of documents start that only go with another one, or that a program has made of it. Some are longer than that. -/
private def companions : List String :=
  ["supp", "append", "cover", "title", "letter", "response", "reply", "rebuttal", "highlight", "diff"]

/-- What people try first: a file that is further out, then a document that does not go with another one, and then `main.tex`. -/
private def rank (path : String) : Nat :=
  let names := path.splitOn "/"
  let words := ((names.getLastD "").toLower.split (!·.isAlpha)).toList.map (·.copy)
  let isCompanion := words.any fun word => ["si", "sm"].contains word || companions.any (word.startsWith ·)
  4 * names.length + (if isCompanion then 2 else 0) + (if names.getLast? == some "main.tex" then 0 else 1)
    + if names.any (·.startsWith ".") then 10000 else 0

/-- How many files are followed for each question, because every one can read all others. -/
private def mostFollowed : Nat := 30

/-- The main file, if one of the files can be it. If several can, `main.tex` goes first, then what `rank` says, and then the longest one. -/
def main? (sources : Sources) : Option String := Id.run do
  let { files, .. } := sources
  let reading := Reading.of files
  let (withClass, withText) := (reading.with (·.hasClass), reading.with (·.hasText))
  let starting := files.filter fun { path, .. } => withClass.contains path && withText.contains path
  let (documents, others) := starting.partition fun source => source.hasClass || source.hasText
  -- What a document reads is a part of it, even if it can also be compiled alone.
  let mut excluded := reached reading.parts (documents.map (·.path)).toList
  let mut found := documents
  let shorter := compareLex (compareOn (·.path.length)) (compareOn (·.path))
  for { path := wrapper, .. } in ((others.filter (!excluded.contains ·.path)).qsort (shorter · · |>.isLT)).take mostFollowed do
    let around := reading.whole wrapper
    let inside := (starting.map (·.path)).filter fun path => path != wrapper && around.contains path
    -- Of several ways to compile the same document, the one with the shortest name stands for all.
    let isMain := match inside.filter (!excluded.contains ·) with
      | #[] => inside.isEmpty
      | #[document] => reading.lacks document around
      | _ => false
    if isMain then
      found := found.push reading.sources[wrapper]!
      excluded := excluded.insertMany inside
  if reading.sources.contains "main.tex" && !excluded.contains "main.tex" then return "main.tex"
  let isFree (source : Source) : Bool := !excluded.contains source.path
  let choices := [found.filter isFree, files.filter fun source => source.hasText && isFree source, files.filter (·.hasClass)]
  let choices := (choices.find? (!·.isEmpty)).getD #[] |>.map (·.path)
  let best := (choices.map rank).foldl min 100000
  let nearest := ((choices.filter (rank · == best)).qsort (· < ·)).take mostFollowed
  let length (path : String) : Nat :=
    (reading.whole path).fold (init := 0) fun sum path => sum + (reading.sources[path]?).elim 0 (·.length)
  return (nearest.foldl (init := (0, none)) fun (longest, main?) path =>
    let length := length path
    if main?.isNone || longest < length then (length, some path) else (longest, main?)).2

end Sources

end Latex
