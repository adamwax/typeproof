import Tests.Web.Client
import Tests.Web.Editor

/-! What is offered at the caret, and what becomes of the text when it is taken. -/

open Web Collab

namespace WebTests

private def files : List (DocId × String × String) := [
  ("chapter", "chapters/intro.tex", "\\section{Why}\\label{sec:why}\n\\begin{figure}\\caption{A plot}\\label{fig:plot}\\end{figure}\n"),
  ("main", "main.tex", "\\newcommand{\\norm}[2][2]{x}\n\\section{Start}\\label{sec:start}\n\\norm{a} \\norm{b} \\infty\n\n\n" ++
    "\\begin{equation}\\label{eq:one}a = b\\end{equation}\n\\newenvironment{remark}{}{}\n"),
  ("plot", "figures/plot.PDF", ""),
  ("refs", "refs.bib", "@book{knuth84, author = {Donald E. Knuth}, title = {The {\\TeX}book}, year = 1984}\n" ++
    "@article{erdos, author = {Erd{\\H o}s, Paul}, title = {On sets}, year = {1951}}\n"),
  ("own", "style.sty", "")]

private def vocabulary : Vocabulary :=
  let paths := (files.map fun (doc, path, _) => (doc, path)).toArray
  let empty : Vocabulary := { Vocabulary.start with paths := .pure paths }
  empty.learn (files.map fun (doc, path, source) => (doc, 1, Latex.index path source))

private def completionIn (text : String) (asked : Bool := false) : Option Completion :=
  Completion.at? vocabulary "main" (marked text) asked

private def names (completion : Option Completion) : List String :=
  ((completion.map (·.offers)).getD #[]).toList.map (·.name)

/-- The text after the offer of this name was taken and some keys were pressed. -/
private def taking (text name : String) (keys : List Action := []) (asked : Bool := false) : String := Id.run do
  let some completion := completionIn text asked | "nothing is offered"
  let some offer := completion.offers.find? (·.name == name) | s!"offered are {names completion}"
  let (editor, _) := (marked text).complete completion.slot offer
  show_ (keys.foldl (fun editor key => (editor.perform key).1) editor)

private def offerTests : Check Unit := do
  for (text, expected) in ([
      ("\\inc|", ["\\includegraphics", "\\include", "\\includeonly"]),
      ("\\nor|", ["\\norm", "\\normalsize", "\\ignorespaces"]),
      ("\\Del|", ["\\Delta", "\\delta", "\\DeclarePairedDelimiter", "\\models"]),
      ("\\del|", ["\\delta", "\\Delta", "\\DeclarePairedDelimiter", "\\models"]),
      ("\\graphics|", ["\\graphicspath", "\\includegraphics"]),
      ("\\incgr|", ["\\includegraphics"]),
      ("\\tbf|", ["\\textbf"]),
      ("\\alpha|", []),
      ("\\zzz|", []),
      ("\\begin{rem|}", ["remark", "theorem"]),
      ("\\begin{ali|}", ["align", "align*", "aligned"]),
      ("\\begin{a}\\begin{b}\\end{b}\\end{|}", ["a"]),
      ("\\begin{a} % \\begin{b}\n\\end{|}", ["a"]),
      ("\\end{|}", []),
      ("\\ref{|}", ["sec:start", "eq:one", "sec:why", "fig:plot"]),
      ("\n\n\n\n\\ref{|}", ["eq:one", "sec:start", "sec:why", "fig:plot"]),
      ("\\cref{plo|}", ["fig:plot"]),
      ("\\cite{|}", ["knuth84", "erdos"]),
      ("\\cite{texbook|}", ["knuth84"]),
      ("\\cite{1984 knuth|}", ["knuth84"]),
      ("\\cite{Erdos 19|}", ["erdos"]),
      ("\\cite{erdős|}", ["erdos"]),
      ("\\cite{erdos|}", []),
      ("\\input{|}", ["chapters/intro"]),
      ("\\includegraphics{plo|}", ["figures/plot.PDF"]),
      ("\\addbibresource{|}", ["refs.bib"]),
      ("\\bibliography{|}", ["refs"]),
      ("\\usepackage{sty|}", ["style", "algorithm2e"]),
      ("\\usepackage{ams|}", ["amsmath", "amssymb", "amsthm", "amsfonts"]),
      ("\\usepackage{hyperr|}", ["hyperref"]),
      ("\\documentclass{bea|}", ["beamer"]),
      ("\\bibliographystyle{unsr|}", ["unsrt", "unsrtnat"])] : List (String × List String)) do
    expect s!"what is offered in {repr text}" (names (completionIn text)) expected
  expect "the packages that most documents use come first" ((names (completionIn "\\usepackage{|}")).take 3)
    ["style", "amsmath", "graphicx"]
  expect "what the project uses often comes first" ((names (completionIn "\\in|")).head?) (some "\\infty")
  expect "a publication is shown with its author, year, and title"
    ((completionIn "\\cite{knu|}").bind (·.offers[0]?) |>.map (·.detail)) (some "Knuth 1984 · The TeXbook")
  expect "a label with what it is for"
    ((completionIn "\\ref{plo|}").bind (·.offers[0]?) |>.map (·.detail)) (some "Figure · A plot")
  for text in ["\\|", "\\inc|lude", "\\ref{sec|:why}", "\\in|\n\\in|", "\\inc<l|"] do
    check s!"nothing comes up by itself in {repr text}" (completionIn text).isNone
  check "all commands can be asked for" (10 < (names (completionIn "\\|" (asked := true))).length)
  let list : Vocabulary := vocabulary.withCommands
    "% 1\n\\begin{tablenotes}{}\n\\frac{}{}\n\\incline[]{}\n\\norm[]{}\n\\Incline"
  let after (text : String) : List String := names (Completion.at? list "main" (marked text))
  expect "after a compile, what the document has comes before other common commands" (after "\\inc|")
    ["\\incline", "\\includegraphics", "\\include", "\\includeonly", "\\Incline"]
  expect "and so do its environments" (after "\\begin{tab|}") ["tablenotes", "table", "tabular", "table*", "tabularx"]

private def takingTests : Check Unit := do
  for (text, name, tabs, expected) in ([
      ("a \\fr|", "\\frac", 0, "a \\frac{|}{}"),
      ("a \\fr| b", "\\frac", 1, "a \\frac{}{|} b"),
      ("a \\fr| b", "\\frac", 2, "a \\frac{}{}| b"),
      ("a \\fr| b", "\\frac", 3, "a \\frac{}{} | b"),
      ("\\graphics|", "\\includegraphics", 0, "\\includegraphics{|}"),
      ("\\Del|", "\\delta", 0, "\\delta|"),
      ("\\fr|{a}{b}", "\\frac", 0, "\\frac|{a}{b}"),
      ("\\renewcommand{\\nor|}", "\\norm", 0, "\\renewcommand{\\norm|}"),
      ("\\nor|", "\\norm", 0, "\\norm{|}"),
      ("  \\begin{ali|}", "align", 0, "  \\begin{align}\n    |\n  \\end{align}"),
      ("\\begin{ali|", "align", 0, "\\begin{align}\n  |\n\\end{align}"),
      ("\\begin{item|}", "itemize", 0, "\\begin{itemize}\n  \\item |\n\\end{itemize}"),
      ("\\begin{tabul|}", "tabular", 0, "\\begin{tabular}{|}\n  \n\\end{tabular}"),
      ("\\begin{tabul|}", "tabular", 1, "\\begin{tabular}{}\n  |\n\\end{tabular}"),
      ("\\begin{tabul|}{ll}\n\\end{tabular}", "tabular", 0, "\\begin{tabular}|{ll}\n\\end{tabular}"),
      ("\\begin{ali|}\n  a\n\\end{equation}", "align", 0, "\\begin{align}|\n  a\n\\end{equation}"),
      ("\\begin{itemize}\n\\begin{item|}\n\\end{itemize}", "itemize", 0,
        "\\begin{itemize}\n\\begin{itemize}\n  \\item |\n\\end{itemize}\n\\end{itemize}"),
      ("\\begin{document}\n\\begin{ali|}\n\\end{document}", "align", 0,
        "\\begin{document}\n\\begin{align}\n  |\n\\end{align}\n\\end{document}"),
      ("\\begin{a}\n\\end{|}", "a", 0, "\\begin{a}\n\\end{a}|"),
      ("\\cite{knu|}", "knuth84", 0, "\\cite{knuth84|}"),
      ("\\cite{knu|} b", "knuth84", 1, "\\cite{knuth84}| b"),
      ("\\cite{knuth84, erd|}", "erdos", 0, "\\cite{knuth84, erdos|}"),
      ("\\cite{knu|, erdos} b", "knuth84", 0, "\\cite{knuth84|, erdos} b"),
      ("\\cite{knu|, erdos} b", "knuth84", 1, "\\cite{knuth84, erdos}| b"),
      ("\\cite{knu|", "knuth84", 0, "\\cite{knuth84|}"),
      ("\\cite{knu| for more", "knuth84", 1, "\\cite{knuth84}| for more"),
      ("\\cite{knu|, and \\emph{more}", "knuth84", 0, "\\cite{knuth84|}, and \\emph{more}"),
      ("\\cite{knu| {or} so", "knuth84", 0, "\\cite{knuth84|} {or} so"),
      ("\\input{intr|}", "chapters/intro", 0, "\\input{chapters/intro|}")] : List (String × String × Nat × String)) do
    expect s!"taking {name} in {repr text}, and {tabs} times Tab" (taking text name (List.replicate tabs .indent)) expected
  expect "the rest of a word goes" (taking "\\inc|lude" "\\includegraphics" (asked := true)) "\\includegraphics{|}"

  for (text, name, next, expected) in ([
      ("\\cite{knu|}", "knuth84", " so", "\\cite{knuth84} so|"),
      ("\\cite{knu| for", "knuth84", ". B", "\\cite{knuth84}. B| for"),
      ("\\cite{knu|}", "knuth84", "} so", "\\cite{knuth84} so|"),
      ("\\cite{knu|}", "knuth84", "b c", "\\cite{knuth84b c|}"),
      ("\\cite{knu|}", "knuth84", ", e", "\\cite{knuth84, e|}"),
      ("\\cite{knu|, erdos}", "knuth84", " ", "\\cite{knuth84 |, erdos}"),
      ("\\cref{plo|}", "fig:plot", ",", "\\cref{fig:plot,|}"),
      ("\\ref{plo|}", "fig:plot", ", a", "\\ref{fig:plot}, a|"),
      ("\\ref{plo|}", "fig:plot", "--\\", "\\ref{fig:plot}--\\|"),
      ("(\\ref{plo|})", "fig:plot", ")", "(\\ref{fig:plot})|)"),
      ("\\fr|", "\\frac", " a", "\\frac{ a|}{}")] : List (String × String × String × String)) do
    expect s!"typing {repr next} after taking {name} in {repr text}" (taking text name (typing next)) expected
  expect "Enter leaves the braces, too" (taking "\\usepackage{amsm|}" "amsmath" [.newline]) "\\usepackage{amsmath}\n|"
  expect "but not after the caret was elsewhere"
    (taking "\\cite{knu|}" "knuth84" ([.move .left false, .move .right false] ++ typing " ")) "\\cite{knuth84 |}"
  expect "nor once it is taken back" (taking "\\cite{knu|}" "knuth84" (.undo :: typing " ")) "\\cite{knu |}"

  let some completion := completionIn "a \\fr|" | check "a fraction is offered" false
  let some offer := completion.offers[0]? | check "a fraction is offered" false
  let (taken, edit) := (marked "a \\fr|").complete completion.slot offer
  expect "only what is new is sent" edit.op [.retain 5, .insert "ac{}{}"]
  let typed (text : String) : String := show_ ((typing text).foldl (fun editor action => (editor.perform action).1) taken)
  expect "braces that are typed all the same do no harm" (typed "x}{y}z") "a \\frac{x}{y}z|"
  expect "an empty pair of them goes at once" (show_ (taken.perform (.erase .left)).1) "a \\frac|{}"
  expect "taking is one step to undo" (show_ (taken.perform .undo).1) "a \\fr|"
  let moved := ((taken.perform (.move .rowStart false)).1.perform .indent).1
  expect "Tab indents again once the caret was elsewhere" (show_ moved) "  |a \\frac{}{}"
  let some completion := completionIn "\\cite{knu| for" | check "a citation is offered" false
  let some offer := completion.offers[0]? | check "a citation is offered" false
  let (taken, _) := (marked "\\cite{knu| for").complete completion.slot offer
  expect "a brace that was added is typed over" (show_ (taken.perform (.input { back := 0, text := "}" })).1)
    "\\cite{knuth84}| for"
  expect "but stays when the end of the name goes" (show_ (taken.perform (.erase .left)).1) "\\cite{knuth8|} for"

/-- The thesis with its caret in an empty line. -/
private def openLine (backend : Backend := thesis) : Session :=
  let docs := backend.docs.insert "d1" (.ofText (.ofString "\n\n\n\\label{here}\n"))
  (openThesis { backend with docs }).press "ArrowDown"

private def line (session : Session) : String :=
  ((session.text.splitOn "\n").find? (·.contains '|')).getD ""

private def listed (session : Session) : List String :=
  (session.elements fun _ element => element.settings.lookup "role" == some "option").map (session.words ·)

/-- The list in front of someone who types. -/
private def listTests : Check Unit := do
  let session := openLine.write "\\inc"
  expect "typing brings the list" (listed session) ["\\includegraphics{}Tab", "\\include{}", "\\includeonly{}"]
  let taken := session.press "Tab"
  expect "Tab takes the first" (line taken) "\\includegraphics{|}"
  expect "and what belongs in the braces is offered" (listed taken) ["plot.pngTab"]
  let filled := (taken.press "Tab").press "Tab"
  expect "a second and a third Tab take that and go on" (line filled, listed filled) ("\\includegraphics{plot.png}|", [])
  expect "all of it reaches the server" ((filled.settle.stored "d1").splitOn "\n")[1]? (some "\\includegraphics{plot.png}")
  expect "Enter makes a new line when nothing was chosen" (session.press "Enter").text "\n\\inc\n|\n\n\\label{here}\n"
  let second := (session.press "ArrowDown").press "ArrowDown"
  expect "the arrow keys go through the list" (listed second) ["\\includegraphics{}", "\\include{}⏎", "\\includeonly{}"]
  expect "and then Enter takes what they went to" (line (second.press "Enter")) "\\include{|}"
  expect "they lead back to the text" (listed ((second.press "ArrowUp").press "ArrowUp")) (listed session)
  let left := session.press "ArrowUp"
  check "and out of the list" (left.text.startsWith "|" && (listed left).isEmpty)
  let clicked := match second.elements fun _ element => element.settings.lookup "role" == some "option" with
    | first :: _ => second.dispatch .mouseDown first (.pointer { x := 5, y := 5, offsetX := 1, offsetY := 1 })
    | [] => second
  check "a press with the mouse takes one, too" (line clicked == "\\includegraphics{|}" &&
    clicked.browser.focused == second.browser.focused && clicked.browser.other.contains .preventDefault)

  let searching := (openLine.press "f" command).dispatch .focus ((openLine.called "Source").getD 0) .none
  let searching := { searching with browser := { searching.browser with focused := searching.called "Source" } }
  let closed := (searching.write "\\inc").press "Escape"
  check "Escape closes the list and nothing else" ((listed closed).isEmpty && closed.workspace.source.finder.isSome)
  expect "and typing on brings it back" (listed (closed.write "l")) (listed session)
  check "taking a letter back brings more" ((listed session).length < (listed (session.press "Backspace")).length)
  expect "leaving the text does" (listed (session.dispatch .blur ((session.called "Source").getD 0) .none)) []
  expect "so does going elsewhere" (listed (session.press "ArrowLeft")) []
  let middle := (((openLine.write "\\include{a}").press "Home").press "ArrowRight").press "ArrowRight"
  expect "nothing comes up inside of a word" (listed (middle.write "x")) []
  expect "unless someone asks for it" (listed (middle.press " " { control := true })).head? (some "\\itemTab")
  let reader := openLine { thesis with projects := [{ id := "p1", name := "Thesis", role := .viewer }] }
  expect "those who only read are offered nothing" (listed ((reader.write "\\inc").press " " { control := true })) []
  expect "no mistakes with the list"
    (filled.browser.mistakes ++ second.browser.mistakes ++ clicked.browser.mistakes ++ closed.browser.mistakes) #[]

/-- The list stays inside what shows of the text, also if that is low. -/
private def placingTests : Check Unit := do
  for (offers, line, top, bottom, expected) in ([
      (20, 100, 0, 600, (122, 218)),
      (3, 100, 0, 600, (122, 88)),
      (20, 500, 0, 600, (282, 218)),
      (3, 500, 0, 600, (412, 88)),
      (20, 140, 0, 300, (4, 136)),
      (20, 1120, 1000, 1300, (1142, 154)),
      (20, 0, 0, 30, (22, 36))] : List (Nat × Nat × Nat × Nat × (Nat × Nat))) do
    expect s!"where {offers} offers go for the row at {line} if {top} to {bottom} shows"
      (CaretList.placed offers line top bottom) expected

/-- What is offered while others work on the same project. -/
private def sharedTests : Check Unit := do
  let written := (openLine.remote "grace" "d3" [.insert "\\section{Why}\\label{sec:why}\n"]).settle
  let session := written.write "\\ref{"
  expect "at first, what is known is offered" (listed session) ["hereTab"]
  let session := session.settle
  expect "and soon what others have written elsewhere" (listed session) ["hereTab", "sec:whySection · Why"]
  let chosen := (session.press "ArrowDown").press "ArrowDown"
  let changed := (chosen.remote "grace" "d1" [.insert "\\label{early}\n"]).settle
  expect "a choice stays while others write" (listed changed) ["here", "sec:whySection · Why⏎"]
  expect "and goes to the right place" (line (changed.press "Enter").settle) "\\ref{sec:why|}"
  let own := (((openLine.write "\\newcommand{\\norm}{}").settle.happen (.timer Alarm.readIndex.timer)).settle.press "Enter").write "\\no"
  expect "a command can be used soon after it is defined" (listed own).head? (some "\\normTab")
  let compiled := openLine { thesis with commands := some "% 1\n\\incline[]{}\n\\section*[]{}\n" }
  expect "what the last compile found counts" (listed (compiled.write "\\inc")).head? (some "\\incline[]{}Tab")
  expect "no mistakes with others around" (changed.browser.mistakes ++ own.browser.mistakes ++ compiled.browser.mistakes) #[]

def completionTests : Check Unit := do
  offerTests
  takingTests
  listTests
  placingTests
  sharedTests

end WebTests
