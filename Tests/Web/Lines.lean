import Tests.Web.Buffer
import Web.Lines

open Web

namespace WebTests

def rowTexts (text : String) (columns : Nat) : Array String :=
  (Layout.rows text columns).map fun row => Text.between text row.startByte row.stopByte

/-- Cells used by a row, leaving out the spaces that may hang past the edge. -/
def usedCells (text : String) (row : Row) : Nat :=
  let shown := (Text.between text row.startByte row.stopByte).trimAsciiEnd.copy
  if shown.isEmpty then 0 else row.cellAt (row.start + shown.length)

def layoutTests : Check Unit := do
  for (text, columns, rows) in ([
      ("", 10, #[""]),
      ("hello world foo", 8, #["hello ", "world ", "foo"]),
      ("exactly ten", 11, #["exactly ten"]),
      ("trailing space ", 14, #["trailing space "]),
      ("abcdefghij", 4, #["abcd", "efgh", "ij"]),
      ("漢字漢字", 5, #["漢字", "漢字"]),
      ("ab漢字", 3, #["ab", "漢", "字"]),
      ("  indented words wrap here", 14, #["  indented ", "words wrap ", "here"]),
      ("  keywords={theorem,def,by,simp}", 16, #["  keywords={", "theorem,def,", "by,simp}"]),
      ("    \\exp\\left(-\\frac{x}{2}\\right)", 14, #["    \\exp\\left(", "-\\frac{x}{", "2}\\right)"]),
      ("  漢字{theorem,def", 12, #["  漢字", "{theorem,", "def"]),
      ("  é{theorem,definition", 14, #["  é{theorem,", "definition"]),
      ("a,abcdefghijkl", 10, #["a,abcdefgh", "ijkl"]),
      ("\\\\\\\\\\\\", 5, #["\\\\\\\\\\", "\\"]),
      ("a\tb", 10, #["a\tb"])] : List (String × Nat × Array String)) do
    expect s!"rows of {repr text} at {columns}" (rowTexts text columns) rows

  let cells (text : String) : Nat :=
    match (Layout.rows text 1000)[0]? with
    | some row => row.cellAt text.length
    | none => 0
  for (text, width) in ([
      ("plain", 5), ("e\u0301", 1), ("漢字", 4), ("👩‍👩‍👧", 2), ("🇫🇷🇩🇪", 4), ("❤\uFE0F", 2), ("\t", 4), ("ab\tc", 5),
      ("한글", 4), ("ｆｕｌｌ", 8)] : List (String × Nat)) do
    expect s!"width of {repr text}" (cells text) width

  for (text, stops) in ([
      ("abc", [0, 1, 2, 3]),
      ("e\u0301x", [0, 2, 3]),
      ("a👩‍👩‍👧b", [0, 1, 6, 7]),
      ("🇫🇷🇩🇪", [0, 2, 4]),
      ("\u0301a", [0, 1, 2])] : List (String × List Nat)) do
    let mut position := 0
    let mut forward := [0]
    while position < text.length do
      position := Layout.nextOffset text position
      forward := forward ++ [position]
    expect s!"stops of {repr text}" forward stops
    let mut backward := [position]
    while position > 0 do
      position := Layout.previousOffset text position
      backward := position :: backward
    expect s!"stops of {repr text} backwards" backward stops

  for round in [0:300] do
    let text := (← randomText (← random 0 60)).replace "\n" "\t"
    let columns ← random 4 40
    let rows := Layout.rows text columns
    expect s!"rows cover the line {round}" (String.join (rowTexts text columns).toList) text
    for row in rows do
      check s!"row fits {round}" (usedCells text row ≤ columns) fun _ => s!"{repr text} at {columns}: {repr row}"
      for offset in [row.start:row.stop] do
        let found := row.offsetAt (row.cellAt offset).toFloat true
        check s!"cell and offset agree {round}" (found ≤ offset && row.cellAt found == row.cellAt offset) fun _ =>
          s!"{repr text} at {columns}, offset {offset}: found {found}"

  for round in [0:300] do
    let mut text := ""
    for _ in [0:(← random 0 30)] do
      text := text ++ (← pick #["a", "word", " ", "  ", "longerword", "{x}"])
    let columns ← random 4 40
    let hang := min (Layout.indentation text) (columns / 2)
    expect s!"both ways of wrapping agree {round}" (Layout.wrapPlain text columns hang 0 0 #[])
      (Layout.wrap text columns hang 0 0 {} #[])

def styled (language : Highlight.Language) (text : String) (state : Highlight.State) :
    List (Highlight.Style × String) :=
  let (pieces, _) := (Highlight.tokens language text state).foldl (init := ([], 0))
    fun (pieces, start) token =>
      (pieces ++ [(token.style, Text.between text start token.stop)], token.stop)
  pieces

def highlightTests : Check Unit := do
  for (text, pieces) in ([
      ("Plain words.", [(.text, "Plain words.")]),
      ("50\\% off % really", [(.text, "50"), (.command, "\\%"), (.text, " off "), (.comment, "% really")]),
      ("\\section{On $x$}", [(.keyword, "\\section"), (.brace, "{"), (.heading, "On "), (.delimiter, "$"),
        (.math, "x"), (.delimiter, "$"), (.brace, "}")]),
      ("\\begin{align} a &= b", [(.keyword, "\\begin"), (.brace, "{"), (.environment, "align"), (.brace, "}"),
        (.math, " a "), (.symbol, "&"), (.math, "= b")]),
      ("see \\cite[p. 3]{knuth}.", [(.text, "see "), (.command, "\\cite"), (.brace, "["), (.text, "p. 3"),
        (.brace, "]{"), (.reference, "knuth"), (.brace, "}"), (.text, ".")]),
      ("$\\text{if } x$", [(.delimiter, "$"), (.command, "\\text"), (.brace, "{"), (.text, "if "),
        (.brace, "}"), (.math, " x"), (.delimiter, "$")]),
      ("\\verb|$a$| b", [(.command, "\\verb"), (.verbatim, "|$a$|"), (.text, " b")]),
      ("\\'e", [(.command, "\\'"), (.text, "e")]),
      ("\\caption{Of $x_{i}$ too} b", [(.command, "\\caption"), (.brace, "{"), (.text, "Of "), (.delimiter, "$"),
        (.math, "x"), (.symbol, "_"), (.brace, "{"), (.math, "i"), (.brace, "}"), (.delimiter, "$"),
        (.text, " too"), (.brace, "}"), (.text, " b")]),
      ("$$a, & {if $b$} $$ c", [(.delimiter, "$$"), (.math, "a, "), (.symbol, "&"), (.math, " "), (.brace, "{"),
        (.math, "if "), (.delimiter, "$"), (.math, "b"), (.delimiter, "$"), (.brace, "}"), (.math, " "),
        (.delimiter, "$$"), (.text, " c")]),
      ("$x_{i$ and", [(.delimiter, "$"), (.math, "x"), (.symbol, "_"), (.brace, "{"), (.math, "i"),
        (.delimiter, "$"), (.text, " and")])] :
      List (String × List (Highlight.Style × String))) do
    expect s!"tokens of {repr text}" (styled .tex text []) pieces

  let states (text : String) : List Highlight.State :=
    ((lines text).foldl (init := ([], [])) fun (states, state) line =>
      let next := Highlight.after .tex line state
      (states ++ [next], next)).1
  expect "math runs on to the closing dollar" (states "a $x\n+ y$ b") [[.math "$"], []]
  expect "a blank line ends math left open" (states "a $x\n\nb") [[.math "$"], [], []]
  expect "verbatim ignores markup" (states "\\begin{verbatim}\n$ % \\end{x}\n\n\\end{verbatim} $a$")
    [[.verbatim "verbatim"], [.verbatim "verbatim"], [.verbatim "verbatim"], []]
  expect "text boxes in a display" (states "$$ \\cases{\n a & if $b$ \\cr\n} \\hbox{for $c$}\n$$\nd")
    [[.argument .math 0, .math "$$"], [.argument .math 0, .math "$$"], [.math "$$"], [], []]
  expect "an array in a formula, and a table outside of one"
    (states "\\[ \\begin{array}{cc}\n a & b \\end{array}\n\\] \\begin{tabular}{l}\n\\end{tabular}")
    [[.math "\\]"], [.math "\\]"], [.part .cell "tabular"], []]
  expect "braces that are deep inside others stay in balance"
    (Highlight.after .tex (String.join (List.replicate 90 "\\emph{") ++ "".pushn '}' 88) []).length 2
  expect "a heading that spans lines" (states "\\section{One\ntwo}\nthree") [[.argument .heading 0], [], []]

  for (line, heading) in ([
      ("  \\subsection*{A {nested} title} % note", some (some 3, "A {nested} title")),
      ("\\begin{frame}<beamer>[<+->][t, fragile]{A {nested} title}{And another}", some (none, "A {nested} title")),
      ("\\begin{frame}{A title that goes on", some (none, "A title that goes on")),
      ("\\begin{frame} \\frametitle<presentation>{First}", some (none, "First")),
      ("\\frame[t]{\\frametitle[Short]{Second}", some (none, "Second")),
      ("  \\frametitle{Third}", some (none, "Third")),
      ("\\begin{frame}{}", none), ("\\begin{frame}[label=a] % {b}", none), ("\\frame{\\titlepage}", none), ("\\begin{frames}{x}", none),
      ("\\section{ }", none), ("\\sectionmark{x}", none), ("See \\section{x}", none)] : List (String × Option (Option Nat × String))) do
    expect s!"heading in {repr line}" ((Highlight.heading line).map fun { level, title } => (level, title)) heading
  let deck := "\\begin{frame}{One}\n\\part{A}\n\\begin{frame}{Two}\n\\subsection{B}\n\\begin{frame}{Three}\n\\section{C}\n\\frametitle{Four}"
  let listed := (Lines.build .tex 80 (.ofString deck)).headings 0 9
  expect "a slide goes below the section that it is in" (listed.map fun { depth, title, .. } => (depth, title))
    #[(0, "One"), (0, "A"), (1, "Two"), (3, "B"), (4, "Three"), (2, "C"), (3, "Four")]

  expect "bibliography field" (styled .bib "  title = {On $x$}," [])
    [(.command, "  title "), (.symbol, "="), (.text, " {On $x$},")]

  for round in [0:200] do
    let mut text := ""
    for _ in [0:(← random 0 20)] do
      text := text ++ (← pick #["\\begin{verbatim}", "\\end{verbatim}", "$", "$$", "{", "}", "\\[", "\\]", "%",
        "\\section", "[", "]", "é漢", " ", "word", "\\", "\\verb|", "\\end{align}", "\\begin{align}"])
    let state ← pick #[[], [.math "$"], [.verbatim "verbatim"], [.argument .heading 1]]
    expect s!"tokens cover the line {round}" (String.join ((styled .tex text state).map (·.2))) text

def sameLines (name : String) (actual expected : Lines) : Check Unit := do
  let rows (lines : Lines) := lines.tree.toArray.map (·.rows)
  let states (lines : Lines) := lines.tree.toArray.map (·.state)
  let headings (lines : Lines) := (lines.tree.toArray.map (·.heading), lines.tree.total.level, lines.tree.total.last)
  expect s!"{name}: rows" (rows actual) (rows expected)
  expect s!"{name}: states" (states actual) (states expected)
  expect s!"{name}: headings" (headings actual) (headings expected)
  let ids := actual.tree.toArray.map (·.id)
  expect s!"{name}: ids are unique" (ids.toList.mergeSort.eraseReps).length ids.size

def linesTests : Check Unit := do
  let fragments := #["$", "$$", "\n", "\n\n", "\\begin{verbatim}\n", "\\end{verbatim}", "some longer words that wrap",
    "\\section{Title}\n", "\\subsection{Part}\n", "\\begin{frame}{Slide}\n", "{", "}", "x", "\\[", "\\]\n"]
  for round in [0:60] do
    let mut text := ""
    for _ in [0:(← pick #[5, 80, 300])] do
      text := text ++ (← pick fragments)
    let mut buffer := Buffer.ofString text
    let mut table := Lines.build .tex 20 buffer
    for step in [0:12] do
      let start ← random 0 buffer.length
      let stop ← random start (min buffer.length (start + (← pick #[0, 0, 5, 300])))
      let inserted ← pick (fragments.push "")
      let first := buffer.lineAt start
      let removed := buffer.lineAt stop - first + 1
      buffer := buffer.replace start stop inserted
      let added := buffer.lineAt (start + inserted.length) - first + 1
      table := table.replace buffer first removed added
      sameLines s!"edited lines {round}.{step}" table (.build .tex 20 buffer)
    for _ in [0:10] do
      let row ← random 0 (table.rowCount - 1)
      let (line, within) := table.lineAtRow row
      expect s!"row {row} belongs to its line {round}" (table.rowsBefore line + within) row
    let infos := table.tree.toArray
    let headings := table.headings 0 infos.size
    let titles := (infos.mapIdx fun line info => info.heading.map ((line, ·.title))).filterMap id
    expect s!"every heading is listed {round}" (headings.map fun { line, title, .. } => (line, title)) titles
    for _ in [0:10] do
      let (line, count) := (← random 0 (table.lineCount - 1), ← random 0 9)
      expect s!"{count} lines from line {line} on {round}" ((table.infos line count).map (·.id))
        ((infos.extract line (line + count)).map (·.id))
      expect s!"headings up to line {line} {round}" (table.headingsUpTo line) (headings.countP (·.line ≤ line))
      let first ← random 0 headings.size
      expect s!"{count} headings from number {first} on {round}" (table.headings first count) (headings.extract first (first + count))

def linesTimings : Check Unit := do
  let copies ← random (1024 * 1024 / paragraph.length) (1024 * 1024 / paragraph.length)
  let text := String.join (List.replicate copies paragraph)
  let buffer := Buffer.ofString text
  let built : Lines ← timed "build the line table" 1 fun _ => do
    let built := Lines.build .tex 70 buffer
    IO.println s!"  {built.lineCount} lines in {built.rowCount} rows"
    return built
  let _ : Lines ← timed "wrap again" 1 fun _ => do
    let wrapped := built.rewrap 60 buffer
    IO.println s!"  {wrapped.rowCount} rows"
    return wrapped
  let middle := buffer.lineStart 5000
  let _ : Lines ← timed "open verbatim in the middle" 1 fun _ => do
    let buffer := buffer.replace middle middle "\\begin{verbatim}"
    let changed := built.replace buffer 5000 1 1
    IO.println s!"  last line is in {repr (changed.info (changed.lineCount - 2)).state}"
    return changed

end WebTests
