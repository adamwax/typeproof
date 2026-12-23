import Std.Data.HashMap
import Tests.PdfSupport
import Tex.Engine.Rerun

/-!
A document that runs LaTeX with `\write18`, as TikZ's library `external` does. That is another job of the engine, with the same
format and the same files.
-/

open Tests Tex

/-- A document with two errors. -/
def flawed : String := "\\wrong \\shipout\\hbox{}\\wronger \\end"

/-- Runs a command from a document with one page, and returns what is in a file after that. In place of a PDF, there is the number
of its pages. -/
def runs (command : String) (isQuick : Bool := false) : IO (String → Option String) := do
  let there ← IO.mkRef <| Std.HashMap.ofList [("inner.pdf", "old".toUTF8), ("flawed.tex", flawed.toUTF8),
    ("job.tex", s!"\\immediate\\write18\{{command}}\\shipout\\hbox\{}\\end".toUTF8)]
  let job : Engine.Job := {
    files := {
      read := fun name => return (← there.get)[name]?
      write := fun name bytes => there.modify (·.insert name bytes)
      remove := fun name => there.modify (·.erase name) }
    terminal := { write := fun _ => return, readLine := return none }
    writePdf? := some fun document => return ((toString document.pages.size).toUTF8, #[])
    shell.isNeededBy := fun _ _ => true }
  let format := "*\\catcode`\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\dump"
  discard { job with config.initex := true, firstLine? := some format.toUTF8 }.run
  let job := { job with format? := (← there.get)["texput.fmt"]? }
  let knowledge ← Knowledge.new false
  knowledge.isQuick.set isQuick
  discard { job with
    shell.programs := job.latexPrograms (return {}) knowledge
    firstLine? := some "job.tex".toUTF8, interaction? := some Engine.nonstopMode }.run
  let files ← there.get
  return fun name => files[name]?.map String.fromUTF8Lossy

/-- The errors in a log, and what the engine says about commands. -/
def problemsIn (log : Option String) : List String :=
  (log.elim [] (·.splitOn "\n")).filterMap fun line =>
    (line.dropPrefix? "! " <|> line.dropPrefix? "leantex Warning: " <|> (line.dropPrefix? "LaTeX found ")).map (·.copy)

def undefined : String := "Undefined control sequence."

/-- Commands, the pages in the PDF of the job `inner` after them, what is wrong in its log, and what is wrong in that of the
document. -/
def cases : List (String × String × Option String × List String × List String) := [
  ("errors do not end a run", "pdflatex -interaction=nonstopmode -jobname=inner flawed", "1", [undefined, undefined],
    ["errors. They are in inner.log."]),
  ("unless it is told to", "pdflatex -halt-on-error -interaction=batchmode -jobname inner flawed", none,
    [undefined, " ==> Fatal error occurred, no output PDF file produced!"], ["errors. They are in inner.log."]),
  ("a text can take the place of a file",
    "pdflatex -jobname \"inner\" \"\\def\\noexpand\\wrong{}\\let\\noexpand\\wronger\\noexpand\\wrong\\noexpand\\input flawed\"",
    "1", [], []),
  ("a run starts no other one", "pdflatex -jobname=inner job", "1", ["there is no program pdflatex."], []),
  ("without a name, a run has that of its file", "pdflatex flawed", "old", [], ["errors."]),
  ("latex makes a PDF if it is told to", "latex --output-format pdf -jobname=inner '\\shipout\\hbox{}\\end'", "1", [], []),
  ("latex makes nothing else", "latex -jobname=inner flawed", "old", [],
    -- The rest of it is in the next line.
    ["latex can only make a PDF here, with the option -output-format"])]

def main : IO UInt32 := runTests do
  for (name, command, pages, inner, outer) in cases do
    let file ← runs command
    check name (file "inner.pdf" == pages) s!"{file "inner.pdf"}"
    check s!"{name}: its log" (problemsIn (file "inner.log") == inner) s!"{problemsIn (file "inner.log")}"
    check s!"{name}: the log of the document" (problemsIn (file "job.log") == outer) s!"{problemsIn (file "job.log")}"
    check s!"{name}: the document" (file "job.pdf" == some "1") s!"{file "job.pdf"}"
  let file ← runs "pdflatex -jobname=inner flawed" (isQuick := true)
  check "a quick pass takes the picture that is there" (file "inner.pdf" == some "old" && (file "inner.log").isNone)
  let file ← runs "pdflatex -jobname=inner '\\def\\noexpand\\tikzexternalrealjob{job}\\noexpand\\input flawed'" (isQuick := true)
  check "or lets TikZ typeset it" ((file "inner.pdf").isNone && (file "inner.dpth").isSome && (file "inner.log").isNone)
