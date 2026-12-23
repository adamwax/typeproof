import Tests.Web.Selecting

/-! The list of what went wrong, and where its entries lead. -/

open Web

namespace WebTests

/-- A box that TeX made for a page has no place in the source, but one in the PDF. -/
def pageProblemTests : Check Unit := do
  let log := "(./main.tex [1] [2]\nOverfull \\vbox (30.0pt too high) has occurred while \\output is active []\n\n [3])\n"
  let session := openThesis { thesis with log, pdf := some (paperWith [["One"], ["Two"], ["Three"]]) }
  let pane := (session.elements fun _ element => element.settings.contains ("aria-label", "PDF")).headD 0
  let session := session.dispatch .resize pane (.view {
    left := 0, top := 0, width := 636, height := 700, contentWidth := 636, contentHeight := 1900 })
  let session := (session.press "Enter" command).settle
  check "a page is named as the place" (session.says "page 3") fun _ => session.words
  let chosen := (session.click "Overfull \\vbox (30.0pt too high)").settle
  let page (session : Session) : Nat := session.workspace.viewer.currentPage session.workspace.viewer.places
  expect "and shown" (page session, page chosen, chosen.workspace.tab == .pdf) (0, 2, true)
  expect "while the source stays as it was" (chosen.text, chosen.workspace.source.current) (session.text, session.workspace.source.current)
  expect "no mistakes on the way" chosen.browser.mistakes #[]

/-- Whoever clicks into TeX's log searches that with the keyboard. -/
def logSearchTests : Check Unit := do
  let text := "(./main.tex\nLaTeX Warning: One.\n\nLaTeX Warning: Two.\n\nNo warnings here.\n)\n"
  let opened := ((openThesis { thesis with log := text }).press "Enter" command).settle.click "Full log"
  let pane (session : Session) : NodeId := (session.elements fun _ element => element.settings.contains ("class", "raw")).headD 0
  let marks (session : Session) (name : String) : List String :=
    (session.elements fun _ element => element.settings.contains ("class", name)).map (session.words ·)
  let moveTo (session : Session) (node : NodeId) : Session := session.moveFocus (some node)
  let fieldOf (session : Session) : NodeId := (session.called "Find in the log").getD 0
  let log := moveTo opened (pane opened)
  expect "the log has the keyboard at once" opened.browser.focused (some (pane opened))
  expect "and keeps it if somebody asks for it again" ((log.click "Full log").browser.focused, (log.click "Full log").workspace.report.isFocused)
    (some (pane log), true)
  let source := opened.called "Source"
  expect "without it, the source has that back" ((log.click "Problems").browser.focused, (log.click "Close").browser.focused) (source, source)
  let pdf := (opened.called "PDF").getD 0
  let there := ((moveTo (log.click "Problems") pdf).click "Full log")
  expect "or the PDF, if that had it before" (((moveTo there (pane there)).click "Close").browser.focused) (some pdf)
  expect "but nothing takes it from somebody who is elsewhere by then" (((moveTo log pdf).click "Close").browser.focused) (some pdf)
  let asked := log.press "f" command
  expect "in the log, the keyboard searches the log" (asked.browser.focused, asked.workspace.source.finder.isNone, asked.workspace.viewer.search.isNone)
    (some (fieldOf asked), true, true)
  let found := (moveTo asked (fieldOf asked)).fill "Find in the log" "warning"
  check "it counts what it finds" (found.says "1 of 3") fun _ => found.words
  expect "and marks it" (marks found "match chosen", marks found "match") (["Warning"], ["Warning", "warning"])
  expect "the log still has all its words" (found.words (pane found)) text
  let next := found.press "Enter"
  expect "Enter goes on" (next.says "2 of 3", marks next "match") (true, ["Warning", "warning"])
  check "as do the keys that work everywhere" (((next.press "g" command).press "F3").says "1 of 3")
  check "and backwards" ((found.press "g" { command with shift := true }).says "3 of 3")
  check "more letters do not lead away" ((next.fill "Find in the log" "warning:").says "2 of 2")
  check "nothing is found that is not there" ((next.fill "Find in the log" "warned").says "No matches")
  let again := ({ next with backend := { next.backend with log := "LaTeX Warning: Two.\n" } }.click "Compile").settle
  check "after a compile it searches the new log" (again.says "1 of 1") fun _ => again.words
  let closed := next.press "Escape"
  expect "Escape leads back to the log" (closed.browser.focused, closed.workspace.report.search.isNone, closed.workspace.report.isOpen)
    (some (pane closed), true, true)
  let inSource := (moveTo closed ((closed.called "Source").getD 0)).press "f" command
  expect "elsewhere the keyboard searches the source as before" (inSource.workspace.report.search.isNone, inSource.workspace.source.finder.isSome) (true, true)
  let left := asked.click "Problems"
  expect "the list of problems has no search" (left.workspace.report.search.isNone, left.workspace.report.isFocused) (true, false)
  expect "no mistakes while searching the log" (next.browser.mistakes ++ closed.browser.mistakes ++ again.browser.mistakes) #[]

def problemsTests : Check Unit := do
  pageProblemTests
  logSearchTests

end WebTests
