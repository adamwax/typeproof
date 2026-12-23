import Std.Data.HashSet
import Web.TexLog

/-! Finds errors and warnings in the log that BibTeX writes. The server puts it after TeX's. -/

namespace Web.BibLog

def heading : String := "\nThis is BibTeX"

/-- The log of a compile as TeX's part and BibTeX's. The last heading counts, because a document can print
one, too. -/
def divide (log : String) : String × String :=
  match (log.splitOn heading).reverse with
  | bibtex :: tex@(_ :: _) => (heading.intercalate tex.reverse, bibtex)
  | _ => (log, "")

/-- Whether a line goes on with the message in the line before. -/
def continues (line : String) : Bool :=
  ["--line ", "---line ", "while executing-", "refers to entry "].any (line.startsWith ·)

/-- The lines of a log, with each message on a line of its own. -/
def messages (log : String) : List String :=
  (log.splitOn "\n").foldr (init := []) fun line rest =>
    match rest with
    | next :: others =>
      if continues next then (line ++ (if next.startsWith "-" then "" else " ") ++ next) :: others
      else line :: rest
    | [] => [line]

/-- What a message says before it ends in a place, such as `--line 5 of file refs.bib`, and that place. -/
def place? (message : String) : Option (String × Nat × String) :=
  match (message.splitOn "--line ").reverse with
  | last :: before@(_ :: _) => do
    let (line, rest) ← TexLog.leadingNumber last
    let file ← rest.dropPrefix? " of file "
    return ("--line ".intercalate before.reverse, line, file.copy)
  | _ => none

/-- The line that BibTeX quotes after a message. It breaks it where it stopped reading. -/
def quoted : List String → String
  | first :: second :: _ =>
    if first.startsWith " : " && second.startsWith " : " then
      ((first.drop 3).copy ++ (second.drop first.length).copy).trimAscii.copy
    else ""
  | _ => ""

/-- What a message tells the author, if it is one. `rest` is what follows it in the log. If BibTeX makes several bibliographies for a
document, this is not the `only` one. -/
def problem? (message : String) (rest : List String) (only : Bool := true) : Option Problem := do
  if let some reason := message.dropPrefix? "! " then
    return { severity := .error, message := reason.copy }
  let (text, place) := match place? message with
    | some (text, line, file) => (text, some (line, file))
    | none => (message, none)
  let (severity, text) ←
    if let some warning := text.dropPrefix? "Warning--" then some (.warning, warning.copy)
    else if place.isSome && text.endsWith "-" then some (Severity.error, (text.dropEnd 1).copy)
    else match text.splitOn "---while reading file " with
      -- Nothing is wrong with a document that does not cite anything yet.
      | [missing, file] =>
        some (if missing.contains "\\citation" then .warning else .error, if only then missing else s!"{missing} in {file}")
      | _ =>
        let isError := text.startsWith "A bad cross reference-" || text.startsWith "Sorry-" ||
          text.endsWith "---this can't happen"
        if isError then some (.error, text) else none
  -- With `chapterbib`, what the main file asks for comes after what each chapter does.
  guard (only || !text.startsWith "Illegal, another \\bib")
  let text := (text.dropSuffix? " while executing").elim text (·.copy)
  let hint := if rest[2]? == some "(Error may have been on previous line)" then
    " (error may have been on previous line)" else ""
  let problem : Problem := { severity, message := s!"BibTeX: {text}{hint}" }
  -- LaTeX writes the auxiliary files, so their lines mean nothing to the author.
  match rest.head?.bind TexLog.placeIn?, place.filter fun (_, file) => !file.endsWith ".aux" with
  | some (file, line, excerpt), _ => return { problem with file := some file, line := some line, excerpt }
  | none, some (line, file) => return { problem with file := some file, line := some line, excerpt := quoted rest }
  | none, none => return problem

/-- Everything worth telling the author, in the order BibTeX found it. The same is told once, because a style can make a mistake
several times, and several bibliographies can have the same entry. -/
def problems (log : String) : Array Problem :=
  let messages := messages log
  go (messages.countP (·.startsWith "The top-level auxiliary file: ") ≤ 1) messages ∅ #[]
where
  go (only : Bool) : List String → Std.HashSet Problem → Array Problem → Array Problem
    | [], _, out => out
    | message :: rest, told, out =>
      match problem? message rest only with
      | some problem =>
        let (isTold, told) := told.containsThenInsert problem
        go only rest told (if isTold then out else out.push problem)
      | none => go only rest told out

/-- The key that has no entry in any database. -/
private def missing? (problem : Problem) : Option String := do
  return (← (← problem.message.dropPrefix? "BibTeX: I didn't find a database entry for \"").copy.dropSuffix? "\"").copy

/-- The key that LaTeX or a package for citations knows nothing about. LaTeX puts it between ` and ', biblatex between two of the latter.
A key can have an apostrophe in it, but no space. -/
private def undefined? (problem : Problem) : Option String := do
  guard (problem.message.endsWith " undefined")
  let _ :: said :: _ := problem.message.splitOn "Citation " | none
  return ((said.drop 1).copy.splitOn "' ").headD ""

/-- Leaves out the keys that LaTeX knows although BibTeX has found no entry for them. `tex` is what is wrong for TeX. A document can have its
references in itself. With REVTeX, BibTeX is asked for them all the same, and only gets a database with the notes. -/
def withoutKnown (tex problems : Array Problem) : Array Problem :=
  let undefined := Std.HashSet.ofArray (tex.filterMap undefined?)
  problems.filter fun problem => (missing? problem).all fun key => key.isEmpty || undefined.contains key

end Web.BibLog
