import Std.Data.HashMap

/-! Finds errors and warnings in the log that TeX writes. -/

namespace Web

inductive Severity where
  | error
  | warning
  /-- A line or a page that did not come out well. -/
  | layout
deriving BEq, DecidableEq, Hashable, Repr, Inhabited

structure Problem where
  severity : Severity
  /-- As TeX names it, without a leading `./`. -/
  file : Option String := none
  line : Option Nat := none
  /-- The page of the PDF, counted from one, if this is about how that was put together. Nothing in the source leads there. -/
  page : Option Nat := none
  message : String
  /-- What TeX had read of the line when it stopped. Dots stand for the start of a long one. -/
  excerpt : String := ""
deriving BEq, Hashable, Repr, Inhabited

/-- The excerpt as it stands in the source. -/
def Problem.passage (problem : Problem) : String := (problem.excerpt.dropPrefix "...").copy

namespace TexLog

/-- TeX breaks log lines after this many characters. -/
def lineLimit : Nat := 79

/-- Whether two lines show what TeX has read when it stops, up to that place and from there on. The second can be as long as
those that TeX breaks, but it is whole. -/
def isPassage (first second : String) : Bool :=
  !first.isEmpty && second.startsWith ("".pushn ' ' first.length)

/-- What a line starts with that says where in the source the line before it is about. -/
def placeStart : String := "   -- "

/-- The lines of a log, with those that TeX broke for length put back together. -/
def joinLines (log : String) : Array String :=
  let (out, current, _) := ((log.replace "\r\n" "\n").splitOn "\n").foldl (init := ((#[] : Array String), "", ""))
    fun (out, current, last) line =>
      if line.startsWith placeStart then ((if current.isEmpty then out else out.push current).push line, "", line)
      else if line.length == lineLimit && !isPassage last line then (out, current ++ line, line)
      else (out.push (current ++ line), "", line)
  if current.isEmpty then out else out.push current

/-- The number that starts `text`, and what follows it. -/
def leadingNumber (text : String) : Option (Nat × String) :=
  let digits := (text.takeWhile Char.isDigit).copy
  digits.toNat?.map fun number => (number, (text.drop digits.length).copy)

/-- The file and the line at the start of a text such as `main.tex, line 7: \index{a@b@c}`, and what comes after `after`. -/
def place? (text before after : String) : Option (String × Nat × String) := do
  let file :: rest := text.splitOn before | none
  let (line, rest) ← leadingNumber (before.intercalate rest)
  return (file, line, (← rest.dropPrefix? after).copy)

/-- The place that a line gives for the one before it, and what stands there in the source. -/
def placeIn? (line : String) : Option (String × Nat × String) := do
  place? (← line.dropPrefix? placeStart).copy ", line " ": "

/-- The number after the last appearance of `marker`. -/
def numberAfter (text marker : String) : Option Nat :=
  match text.splitOn marker with
  | [_] | [] => none
  | parts => (leadingNumber (parts.getLastD "")).map (·.1)

/-- A file name at the start of `text`: something with an extension, up to a space or a bracket. -/
def fileName (text : String) : Option String :=
  let name := (text.takeWhile fun c =>
    !c.isWhitespace && c != '(' && c != ')' && c != '{' && c != '}' && c != '[' && c != ']' && c != '"').copy
  let base := (name.splitOn "/").getLastD ""
  if name.length < 3 || (base.splitOn ".").length < 2 || base.startsWith "." || base.endsWith "." then none
  else some (if name.startsWith "./" then (name.drop 2).copy else name)

/-- Files that are open, innermost first. An unrelated bracket is kept as `none` to match its partner. -/
abbrev Open := List (Option String)

/-- Follows the files opened and closed in a line. -/
partial def follow (open_ : Open) (text : String) : Open :=
  match text.toList.dropWhile fun c => c != '(' && c != ')' with
  | '(' :: rest =>
    let rest := String.ofList rest
    let quoted := if rest.startsWith "\"" then (rest.drop 1).copy else rest
    follow (fileName quoted :: open_) rest
  | ')' :: rest => follow open_.tail (String.ofList rest)
  | _ => open_

def currentFile (open_ : Open) : Option String :=
  open_.findSome? id

/-- How many pages were finished in a line. TeX writes their numbers in brackets, as in ` [12]`, and pictures can follow the number. A
class can give a page more than one, with dots between them. -/
def pagesIn (text : String) : Nat :=
  ((text.splitOn "[").drop 1).countP fun rest =>
    let numbers := (rest.takeWhile fun c => c.isDigit || c == '.' || c == '-').copy
    let after := rest.drop numbers.length
    (numbers.splitOn ".").all (·.toInt?.isSome) && (after.isEmpty || [' ', ']', '<', '{', '('].contains after.front)

/-- An error in the form `file:line: message`. -/
def fileLineError (text : String) : Option Problem := do
  let first :: second :: rest := text.splitOn ":" | none
  let file ← fileName first
  guard (file.length + (if first.startsWith "./" then 2 else 0) == first.length)
  let line ← second.toNat?
  return { severity := .error, file := some file, line := some line
           message := (":".intercalate rest).trimAscii.copy }

/-- An error's message without the name that LaTeX or a package puts before it. Its other lines are those from `index` on that start with
such a name in brackets, or with as many spaces as LaTeX's own has letters. -/
def wholeMessage (lines : Array String) (index : Nat) (message : String) : String :=
  match message.splitOn " Error: " with
  | [source, first] =>
    let name := if source == "LaTeX" then "" else (source.splitOn " ").getLastD source
    let mark := if name.isEmpty then "".pushn ' ' "! LaTeX Error: ".length else s!"({name})"
    let others := (lines.extract index (index + 8)).toList.takeWhile (·.startsWith mark)
    let text := (first :: others.map (·.drop mark.length |>.trimAscii.copy)).filter (!·.trimAscii.isEmpty)
    (if name.isEmpty then "" else s!"{name}: ") ++ " ".intercalate text
  | _ => message

/-- Where the lines after an error show the source, up to the place that TeX had reached. The line below that shows what comes
next. A text that a macro reads like a file has lines of its own, and is shown right before the file. -/
def quoteAt? (lines : Array String) (index : Nat) : Option Nat := do
  let start := index + (← (lines.extract index (index + 16)).findIdx? (·.startsWith "l."))
  return if lines[start + 2]?.any (·.startsWith "l.") then start + 2 else start

/-- The line number and the source quoted in the lines after an error. -/
def quoted (lines : Array String) (index : Nat) : Option (Nat × String) := do
  let line ← lines[← quoteAt? lines index]?
  let (number, rest) ← leadingNumber (line.drop 2).copy
  return (number, rest.trimAscii.copy)

/-- The files that have the settings of `latexmk`. The server warns about what it leaves out of them. -/
def settingsFiles : List String := ["latexmkrc", ".latexmkrc"]

/-- What a warning starts with, up to and including its colon. -/
def warningStart (line : String) : Option (String × String) :=
  match line.splitOn " Warning: " with
  | source :: first :: rest =>
    if (["LaTeX", "Package", "Class", "leantex"] ++ settingsFiles).any (source.startsWith ·) then
      some (source, " Warning: ".intercalate (first :: rest))
    else none
  | _ => none

/-- A message from `source` that starts with `first` and can run over several lines, up to an empty one. A package repeats its name in
brackets at the start of each, and so does the part of LaTeX that finds the fonts. LaTeX itself leaves it out. -/
def continued (lines : Array String) (index : Nat) (source first : String) : String × Nat :=
  go index first 8
where
  mark : String := s!"({(source.splitOn " ").getLastD source})"
  /-- LaTeX says that it has no such font in one line, and what it takes instead in the next. -/
  pause (said : String) : String := if [" undefined", " not available"].any (said.endsWith ·) then ", " else " "
  go (index : Nat) (out : String) : Nat → String × Nat
    | 0 => (out, index)
    | fuel + 1 =>
      match lines[index]? with
      | none => (out, index)
      | some line =>
        if line.trimAscii.isEmpty then (out, index)
        else if line.startsWith mark then
          go (index + 1) (out ++ pause out ++ (line.drop mark.length).trimAscii.copy) fuel
        else if source.startsWith "LaTeX" then go (index + 1) (out ++ line) fuel
        else (out, index)

/-- The place that our engine puts before a message about a picture, as in `main.tex:12: `, and the rest of it. -/
def placed? (message : String) : Option (String × Nat × String) := do
  let file :: line :: first :: rest := message.splitOn ":" | none
  return (file, ← line.toNat?, (":".intercalate (first :: rest)).trimAscii.copy)

def withoutLine (message : String) : String :=
  let message := ((message.splitOn " on input line ").headD message).trimAscii.copy
  if message.endsWith "." then (message.dropEnd 1).copy else message

/-- Whether TeX only says that it gives up, which is worth telling if there is no other error to blame. -/
def isLastWord (problem : Problem) : Bool :=
  problem.line.isNone && ["Emergency stop.", "==> Fatal error occurred"].any (problem.message.trimAsciiStart.startsWith ·)

/-- Everything worth telling the author in the log of one run, in the order TeX found it. -/
partial def problemsOf (log : String) : Array Problem :=
  let all := go (joinLines log) 0 [] 0 #[]
  if all.any fun problem => problem.severity == .error && !isLastWord problem then all.filter (!isLastWord ·) else all
where
  /-- Goes on from the line at `index`, before which so many `pages` were finished. -/
  go (lines : Array String) (index : Nat) (open_ : Open) (pages : Nat) (out : Array Problem) : Array Problem :=
    match lines[index]? with
    | none => out
    | some line =>
      if line.startsWith "! " then
        let message := wholeMessage lines (index + 1) (line.drop 2).copy
        let place := quoted lines (index + 1)
        let problem : Problem := {
          severity := .error, file := currentFile open_, line := place.map (·.1), message
          excerpt := (place.map (·.2)).getD "" }
        go lines (skipError lines (index + 1)) open_ pages (out.push problem)
      else if let some problem := fileLineError line then
        let excerpt := ((quoted lines (index + 1)).map (·.2)).getD ""
        go lines (skipError lines (index + 1)) open_ pages
          (out.push { problem with message := wholeMessage lines (index + 1) problem.message, excerpt })
      else if let some (source, first) := warningStart line then
        let name := if source.startsWith "LaTeX" then "" else (source.splitOn " ").getLastD ""
        let (message, next) := continued lines (index + 1) source first
        let shown := withoutLine message
        let isAboutSettings := settingsFiles.contains source
        let shown := if name.isEmpty || name == "leantex" || isAboutSettings then shown else s!"{name}: {shown}"
        match (if name == "leantex" then placed? shown else none), lines[next]?.bind placeIn? with
        | some (file, line, message), _ =>
          go lines next open_ pages (out.push { severity := .warning, file := some file, line := some line, message })
        | none, some (file, line, excerpt) =>
          go lines (next + 1) open_ pages
            (out.push { severity := .warning, file := some file, line := some line, message := shown, excerpt })
        | none, none =>
          go lines next open_ pages (out.push {
            severity := .warning, file := if isAboutSettings then some source else currentFile open_
            line := numberAfter message " on input line ", message := shown })
      else if line.startsWith "Overfull \\" || line.startsWith "Underfull \\" then
        let ends := [" in paragraph", " detected at line", " in alignment", " has occurred while"]
        let problem : Problem := { severity := .layout, message := ends.foldl (fun message mark => (message.splitOn mark).headD message) line }
        let problem := if line.contains " while \\output is active" then { problem with page := some (pages + 1) }
          else { problem with file := currentFile open_, line := numberAfter line " at lines " <|> numberAfter line " at line " }
        go lines (skipBox lines (index + 1)) open_ pages (out.push problem)
      else
        go lines (index + 1) (follow open_ line) (pages + pagesIn line) out
  /-- The line after an error's quoted source, or the next one when there is none. -/
  skipError (lines : Array String) (index : Nat) : Nat :=
    (quoteAt? lines index).elim index (· + 2)
  /-- The line after what TeX shows of a box. It has words of the document in it, and their brackets have nothing to do with files. -/
  skipBox (lines : Array String) (index : Nat) : Nat :=
    index + ((lines.extract index (index + 4)).findIdx? (·.trimAscii.isEmpty)).getD 0

/-- What the server puts after TeX's log if TeX complains about a bibliography that BibTeX or Biber has made. Below it, there is a
line for each place in that. -/
def originsStart : String := "The bibliography is made from the databases. This is where its lines come from:"

/-- Says where in a database a place in such a bibliography comes from, in the words that follow `placeStart`. -/
def originLine (file : String) (line : Nat) (origin? : Option String) : String :=
  s!"{placeStart}{file}, line {line}: {origin?.getD "from no entry"}"

private def originsIn (log : String) : Std.HashMap (String × Nat) (Option (String × Nat × String)) :=
  match log.splitOn originsStart with
  | _ :: rest@(_ :: _) =>
    -- The logs of other programs come after that, and have places of their own in them.
    let lines := (((rest.getLastD "").splitOn "\n").drop 1).takeWhile (·.startsWith placeStart)
    lines.foldl (init := ∅) fun origins line =>
      (placeIn? line).elim origins fun (file, line, origin) => origins.insert (file, line) (place? origin ", line " ": ")
  | _ => ∅

/-- What a problem starts with that is in such a bibliography, but comes from no entry. -/
def inBibliography : String := "In the bibliography: "

/-- Leads to the entry that a problem comes from, and nowhere if there is none. The project can have a bibliography with the same
name, but that has other lines. -/
private def traced (origins : Std.HashMap (String × Nat) (Option (String × Nat × String))) (problem : Problem) : Problem :=
  match problem.file.bind fun file => origins[(file, problem.line.getD 0)]? with
  | none => problem
  | some none => { problem with file := none, line := none, message := inBibliography ++ problem.message }
  | some (some (file, line, excerpt)) => { problem with file := some file, line := some line, excerpt }

/-- Whether TikZ complains that it could not make a PDF of a picture. -/
def isAboutPicture (problem : Problem) : Bool :=
  problem.message.contains "did NOT result in a usable output file"

/-- Everything worth telling the author. If the PDF of a picture could not be made, the log of that comes after the one of the
document, and says why. That takes the place of TikZ's complaint. TeX then typesets the picture with the document, and finds the
same error again, but cannot say in which line of the picture it is. -/
def problems (log : String) : Array Problem :=
  let logs := log.splitOn "\nThis is Typeproof TeX, Version "
  let errors := (logs.drop 1).flatMap fun log => (problemsOf log).toList.filter (·.severity == .error)
  let found := if errors.isEmpty then problemsOf log else
    let (before, after) := (problemsOf (logs.headD "")).toList.span (!isAboutPicture ·)
    let after := unexplained errors after
    (before ++ (errors.filter fun error => !(before ++ after).contains error).eraseDups ++ after).toArray
  found.map (traced (originsIn log))
where
  /-- The problems without TikZ's complaints, and without what comes right after one and is known from another log. -/
  unexplained (errors : List Problem) : List Problem → List Problem
    | [] => []
    | problem :: next :: rest =>
      if !isAboutPicture problem then problem :: unexplained errors (next :: rest)
      else if errors.any (·.message == next.message) then unexplained errors rest
      else unexplained errors (next :: rest)
    | [problem] => if isAboutPicture problem then [] else [problem]

/-- The drawing that a document shows like a photo, by its path without `.svg`. LaTeX only says that it doesn't know this extension,
or that there is no file if the document leaves it out. -/
private def drawing? (isThere : String → Bool) (problem : Problem) : Option String :=
  let between? (text before after : String) : Option String := match text.splitOn after with
    | start :: _ :: _ => (start.splitOn before).getLast?
    | _ => none
  if problem.message == "Unknown graphics extension: .svg." then (between? problem.excerpt "{" ".svg").or "drawing"
  else (between? problem.message " in " ".svg (no BoundingBox)").or <|
    (between? problem.message "`" "' not found").filter fun name => isThere s!"{name}.svg"

/-- Says what to do instead, if a problem comes from a drawing in SVG that a document shows like a photo. `isThere` says whether the
project has a file. -/
def explained (log : String) (isThere : String → Bool) (problem : Problem) : Problem :=
  match drawing? isThere problem with
  | none => problem
  | some name =>
    let start := if log.contains "\nPackage: svg " then "Write" else "Add \\usepackage{svg}, and write"
    { problem with message := s!"\\includegraphics cannot show {name}.svg. {start} \\includesvg\{{name}} instead." }

end TexLog

end Web
