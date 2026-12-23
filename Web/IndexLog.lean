import Web.TexLog

/-! Finds what is wrong with an index in the transcripts of makeindex. The server puts them after TeX's log. -/

namespace Web.IndexLog

/-- What is wrong, if a line says so together with those that follow it. -/
def problem? (line : String) (rest : List String) : Option Problem := do
  if (rest.headD "").startsWith "Usage: makeindex [" then return { severity := .error, message := s!"makeindex: {line}" }
  let details := (rest.takeWhile (·.startsWith TexLog.placeStart)).map fun line => (line.drop TexLog.placeStart.length).copy
  let message := s!"makeindex: {details.headD ""}"
  if let some style := line.dropPrefix? "** Input style error (file = " then
    -- The author can only change styles of the project. Some of TeX Live's have mistakes, too.
    let (file, line, _) ← TexLog.place? (← style.dropPrefix? "./").copy ", line = " "):"
    return { severity := .error, file := some file, line := some line, message }
  let severity ← if line.startsWith "!! Input index error (" then some Severity.error
    else if line.startsWith "## Warning (input = " then some .warning else none
  match details[1]?.bind (TexLog.place? · ", line " ": ") with
  | some (file, line, excerpt) => return { severity, file := some file, line := some line, message, excerpt }
  | none => return { severity, message }

/-- Everything that is wrong, in the order makeindex found it. -/
def problems (log : String) : Array Problem :=
  go (log.splitOn "\n") #[]
where
  go : List String → Array Problem → Array Problem
    | [], out => out
    | line :: rest, out => go rest (match problem? line rest with
      | some problem => out.push problem
      | none => out)

end Web.IndexLog
