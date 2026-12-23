import Collab.Message
import Web.BibLog
import Web.BiberLog
import Web.Controls
import Web.IndexLog
import Web.LogSearch
import Web.MissingFile

/-! What came of the last compile. -/

namespace Web

structure Report where
  succeeded : Option Bool := none
  log : String := ""
  problems : Array Problem := #[]
  isOpen : Bool := false
  /-- Whether the panel shows TeX's own log instead of the problems found in it. -/
  showsLog : Bool := false
  search : Option LogSearch := none
  /-- Whether the keyboard belongs to the log or to the field for what to find in it. -/
  isFocused : Bool := false
deriving Inhabited

namespace Report

inductive Msg where
  | toggle
  /-- Escape was pressed in the panel. -/
  | leave
  | showLog (whole : Bool)
  | choose (problem : Problem)
  | find (message : Search.Msg)
deriving Repr, Inhabited

/-- The report on the next compile. Its problems are listed with the serious ones first, and what went
wrong is shown at once if someone is `waiting` for it. `isThere` says whether the project has a file. -/
def next (report : Report) (succeeded : Bool) (log : String) (waiting : Bool) (isThere : String → Bool := fun _ => false) :
    Report :=
  let problems := if log == report.log then report.problems else find log
  let hasFailed := !succeeded || problems.any (·.severity == .error)
  let search := if log == report.log then report.search else report.search.map fun search => { search with log := .ofString log }.renew
  { report with succeeded := some succeeded, log, problems, search, isOpen := report.isOpen || waiting && hasFailed }
where
  find (log : String) : Array Problem :=
    let (tex, bibtex) := BibLog.divide log
    let own := (TexLog.problems tex).map (TexLog.explained tex isThere)
    let all := MissingFile.joined <| BiberLog.withoutRepeats tex own ++ IndexLog.problems tex ++ BiberLog.problems tex ++
      BibLog.withoutKnown own (BibLog.problems bibtex)
    #[Severity.error, .warning, .layout].flatMap fun severity => all.filter (·.severity == severity)

/-- Whether the server had no room for a PDF. -/
def lacksRoom (report : Report) : Bool := report.problems.any (·.message == Collab.noRoom)

def count (report : Report) (severity : Severity) : Nat :=
  report.problems.countP (·.severity == severity)

/-- Whether the log is on the page. -/
def hasLog (report : Report) : Bool := report.isOpen && report.showsLog

/-- Choosing a problem and finding words are left to the page around the panel. -/
def update (report : Report) : Msg → Report
  | .toggle | .leave => { report with isOpen := !report.isOpen, search := none, isFocused := false }
  | .showLog whole => if whole == report.showsLog then report else { report with showsLog := whole, search := none, isFocused := false }
  | .choose _ | .find _ => report

/-- Changes what is looked for in the log, and brings the chosen match into view. -/
private def seek (change : LogSearch → LogSearch) : Act Report Unit := do
  let report ← get
  if let some search := report.search then
    let search := change search
    set { report with search := some search }
    if search.chosen.isSome then cause (.reveal LogSearch.matchName)

def find : Search.Msg → Act Report Unit
  | .open_ => do
    let report ← get
    let search := report.search.getD { log := .ofString report.log }
    set { report with search := some search }
    cause (.focus LogSearch.fieldName)
    cause (.select LogSearch.fieldName 0 search.query.length)
  | .close => do
    modify ({ · with search := none })
    if (← get).isFocused then cause (.focus LogSearch.logName)
  | .ask change => seek fun search => { search with toQuestion := search.update change }.renew
  | .next => seek (·.goOn false)
  | .previous => seek (·.goOn true)
  | .focused isFocused => modify ({ · with isFocused })

def counted (count : Nat) (what : String) : String :=
  if count = 1 then s!"1 {what}" else s!"{count} {what}s"

/-- What is being done, or else the outcome in a few words, and the class that colours it. -/
def summary (report : Report) (doing : Option String) : String × String :=
  let errors := report.count .error
  let warnings := report.count .warning
  match doing, report.succeeded with
    | some words, _ => (words, "muted")
    | none, none => ("Not compiled yet", "muted")
    | none, some succeeded =>
      if errors > 0 then (counted errors "error", "is-error")
      else if !succeeded then ("Could not compile", "is-error")
      else if warnings > 0 then (counted warnings "warning", "is-warning")
      else ("No problems", "is-good")

variable {μ : Type}

open Html Attribute Controls

/-- Opens and closes the panel from the status bar. -/
def badge (report : Report) (doing : Option String) (tell : Msg → μ) : Html μ :=
  let (words, kind) := report.summary doing
  button #[classes [("action", true), ("on", report.isOpen)], title "Show or hide the problems",
      aria "expanded" (toString report.isOpen), onClick (tell .toggle)] #[
    span #[cls s!"dot {kind}"] #[], textIn "span" #[cls "words"] words]

def problemRow (problem : Problem) (tell : Msg → μ) : Html μ :=
  let kind := match problem.severity with
    | .error => "is-error"
    | .warning => "is-warning"
    | .layout => "muted"
  let place := match problem.page, problem.file, problem.line with
    | some page, _, _ => s!"page {page}"
    | none, some file, some line => s!"{file}:{line}"
    | none, some file, none => file
    | none, none, some line => s!"line {line}"
    | none, none, none => ""
  let excerpt := if problem.excerpt.isEmpty then #[]
    else #[textIn "span" #[cls "excerpt cut"] problem.excerpt]
  button #[cls "problem", onClick (tell (.choose problem))] (#[
    span #[cls s!"dot {kind}"] #[],
    textIn "span" #[] problem.message,
    textIn "span" #[cls "where"] place] ++ excerpt)

/-- How many problems are listed. The log has them all. -/
def rowLimit : Nat := 200

/-- TeX's log. Whoever clicks into it can look for words in it with the keyboard. -/
def logView (report : Report) (tell : Search.Msg → μ) : Html μ :=
  node "pre" #[cls "raw", tabIndex 0, .known LogSearch.logName, .onEvent .focus (tell (.focused true)), .onEvent .blur (tell (.focused false))]
    (report.search.elim #[.text report.log] (·.view))

/-- `finder` is the field for what to find in the log, if that is open. `keepFocus` is sent as soon as the pointer is pressed on the heading. -/
def panel (report : Report) (tell : Msg → μ) (keepFocus : μ) (finder : Array (Html μ)) : Html μ :=
  let rows := (report.problems.extract 0 rowLimit).map (problemRow · tell)
  let rest := report.problems.size - rowLimit
  let list := if report.problems.isEmpty then
      div #[cls "empty"] #[
        textIn "p" #[cls "lead"] (if report.succeeded.isNone then "Nothing compiled yet" else "No problems"),
        textIn "p" #[] "Errors and warnings from TeX are listed here."]
    else
      div #[cls "log-list"] <| rows ++
        if rest > 0 then #[textIn "p" #[cls "muted more-rows"] s!"{rest} more in the full log"] else #[]
  let tools := if report.showsLog then
      #[iconButton "Find in the log" Icon.search (tell (.find .open_)) (isOn := report.search.isSome)]
    else #[]
  let leave (key : Key) : Option μ := if key.key == "Escape" && !key.composing && report.search.isNone then some (tell .leave) else none
  node "section" #[cls "log", label "Problems", tabIndex (-1), onKey leave] <| #[
    div #[cls "heading", .onEvent .mouseDown keepFocus] <| #[
      textIn "h2" #[cls "title grow"] (if report.showsLog then "TeX’s log" else "Problems"),
      textButton (if report.showsLog then "" else "on") "Problems" (tell (.showLog false)),
      textButton (if report.showsLog then "on" else "") "Full log" (tell (.showLog true))] ++ tools ++ #[
      iconButton "Close" Icon.close (tell .toggle)]] ++ finder ++ #[
    if report.showsLog then (report.logView (tell ∘ .find)).keyed "raw"
    else list.keyed "list"]

end Report

end Web
