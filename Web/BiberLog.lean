import Web.IndexLog

/-! Finds what is wrong with a bibliography in the log of Biber. The server puts it after TeX's. -/

namespace Web.BiberLog

/-- What Biber says in a line, after the time and the name of the program. -/
def said? (line : String) : Option String := do
  guard (line.startsWith "[")
  let _ :: rest@(_ :: _) := line.splitOn "> " | none
  return "> ".intercalate rest

/-- What is wrong, if a line says so together with the next one, in which the server says where that is. -/
def problem? (line : String) (next : String) : Option Problem := do
  let said ← said? line
  let (severity, message) ← match said.dropPrefix? "ERROR - ", said.dropPrefix? "WARN - " with
    | some message, _ => some (Severity.error, message.copy)
    | none, some message => some (.warning, message.copy)
    | none, none => none
  let place := TexLog.placeIn? next
  let mark := s!", line {place.elim 0 (·.2.1)}, "
  let message := match message.startsWith "BibTeX subsystem: ", message.splitOn mark with
    | true, _ :: rest@(_ :: _) => mark.intercalate rest
    | _, _ => message
  -- Nobody can run Biber with an option here.
  let message := s!"Biber: {(message.splitOn " - run biber with ").headD message}"
  match place with
  | some (file, line, excerpt) => return { severity, file := some file, line := some line, message, excerpt }
  | none => return { severity, message }

/-- Everything that is wrong, in the order Biber found it. -/
def problems (log : String) : Array Problem :=
  let lines := log.splitOn "\n"
  ((lines.zip (lines.drop 1)).filterMap fun (line, next) => problem? line next).toArray

/-- Leaves out what the package `biblatex` only repeats from Biber, and that it wants Biber to run, which is up to the server. -/
def withoutRepeats (log : String) (problems : Array Problem) : Array Problem :=
  let isRepeated (problem : Problem) : Bool :=
    ["biblatex: Biber reported the following issues", "biblatex: The following entry could not be found",
      "biblatex: Please (re)run Biber"].any ((problem.message.dropPrefix TexLog.inBibliography).startsWith ·)
  if (log.splitOn "\n").any fun line => (said? line).any (·.startsWith "INFO - This is Biber ") then
    problems.filter (!isRepeated ·)
  else problems

end Web.BiberLog
