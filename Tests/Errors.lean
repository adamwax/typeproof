import Tests.PdfSupport
import Tex.Engine.Run
import Tex.Project

/-!
Documents with mistakes in them. TeX has to report each one and come to an end. The errors here are those of TeX Live's
`pdftex`, unless it says so.
-/

open Tests Tex

/-- Typesets a text, and returns the lines of the log. -/
def logOf (text : String) (isXeTeX : Bool := false) : IO (List String) := do
  let log ← IO.mkRef ByteArray.empty
  let job : Engine.Job := {
    config := { initex := true, isXeTeX }
    files := {
      read := fun name => return if name == "text.tex" then some text.toUTF8 else none
      write := fun name bytes => if name == "text.log" then log.set bytes else return }
    terminal := { write := fun _ => return, readLine := return none }
    firstLine? := some "*text.tex".toUTF8
    interaction? := some Engine.nonstopMode
    writePdf? := some fun _ => return (.empty, #[]) }
  discard job.run
  return (String.fromUTF8! (← log.get)).splitOn "\n"

/-- LaTeX's settings for paragraphs that end without `\par`, and a `\par` that does nothing, which LaTeX has around tables. -/
def openParagraphs : String := "\\catcode`\\{=1 \\catcode`\\}=2 \\catcode`\\#=6 \\let\\bgroup={ \\let\\egroup=} \\partokencontext=2
  \\let\\endgraf\\par \\def\\par{} \\hsize=100pt \\hbadness=10000 "

def cases : List (String × String × List String) := [
  ("a table entry that ends in a paragraph and in a group",
    s!"{openParagraphs}\\halign\{\\vtop\\bgroup#\\egroup\\cr \\begingroup\\let\\par\\endgraf b\\cr}\\end",
    ["Extra }, or forgotten \\endgroup.", "Missing \\endgroup inserted.", "Missing } inserted."]),
  ("an output routine that ends while it skips text",
    "\\catcode`\\{=1 \\catcode`\\}=2 \\output={\\setbox0\\box255 \\iffalse}\\hbox{}\\penalty-10000 \\end", ["Emergency stop."]),
  ("an output routine that closes its group too early",
    "\\catcode`\\{=1 \\catcode`\\}=2 \\let\\egroup=} \\output={\\setbox0\\box255 \\expandafter\\egroup\\relax}\\hbox{}\\penalty-10000 \\end",
    ["Unbalanced output routine.", "Too many }'s.", "Emergency stop."]),
  ("a \\write that ends while it skips text", "\\catcode`\\{=1 \\catcode`\\}=2 \\immediate\\write-1{\\iffalse}\\end", ["Emergency stop."]),
  ("a \\write with a brace too many",
    "\\catcode`\\{=1 \\catcode`\\}=2 \\immediate\\write-1{\\number1\\iffalse{\\fi}}\\end", ["Unbalanced write command."]),
  ("a missing file whose name comes after \\relax", "\\input\\relax \\relax nothing \\end", ["I can't find file `nothing'.", "Emergency stop."]),
  ("a job that has only begun and has random numbers", "\\catcode`\\{=1 \\catcode`\\}=2 \\ifnum\\pdfelapsedtime>6553600 \\errmessage{late}\\fi
    \\ifnum\\pdfuniformdeviate1000000000=\\pdfuniformdeviate1000000000 \\errmessage{twice the same}\\fi \\end", []),
  -- TeX Live says these in other words.
  ("a line that is too long", "".pushn 'a' 3000000, ["TeX capacity exceeded, sorry [buffer size=200000]."]),
  ("a program in Lua", "\\catcode`\\{=1 \\catcode`\\}=2 \\directlua{}\\def\\a{\\latelua{}}\\a \\undefined \\catcode`|=13 |\\end",
    ["\\directlua needs LuaTeX, which is not here.", "\\latelua needs LuaTeX, which is not here.", "Undefined control sequence.",
      "Undefined control sequence."]) ]

/-- LaTeX asks for the size of a file to see whether there is one, and some classes leave out the ending. The list of a TeX tree also
has the folders that packages are in. -/
def testFolder : TestM Unit := IO.FS.withTempDir fun tree => do
  let package := tree / "tex" / "latex" / "beramono"
  IO.FS.createDirAll package
  IO.FS.writeFile (package / "beramono.sty") "text"
  IO.FS.writeFile (tree / "ls-R") "./tex/latex:\nberamono\n\n./tex/latex/beramono:\nberamono.sty\n"
  let project : Project := { input := s!"{tree}/in", output := s!"{tree}/out", root := "text.tex", trees := ← Trees.load [tree.toString] true }
  let files ← project.access
  check "a folder is no file" ((← files.size "beramono") == none)
  check "what is in it is one" ((← files.size "beramono.sty") == some 4)

def main : IO UInt32 := runTests do
  for (name, text, errors) in cases do
    let found := (← logOf text).filterMap fun line => (line.dropPrefix? "! ").map (·.copy)
    check s!"{name} is reported like that" (found == errors) s!"{found}"
  let log ← logOf "\\catcode`\\{=1 \\catcode`\\}=2 \\shipout\\hbox{}\\input nothing" true
  check "XeTeX leaves the pages so far after a fatal error" (log.contains "Output written on text.pdf (1 page).")
  testFolder
