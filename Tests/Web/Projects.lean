import Tests.Web.Client

/-! The list of projects: when each was changed, what a search finds, new names and copies, and what a new project starts with. -/

open Web Collab

namespace WebTests

def projectListTests : Check Unit := do
  let hour : Time := 60 * 60 * 1000
  -- The clocks here are an hour ahead of UTC.
  let noon : Time := (20000 * 24 + 11) * hour
  let project (id name : String) (role : Role := .owner) (changed : Option LastChange := none) : ProjectInfo :=
    { id, name, role, changed }
  let changed (user : UserId) (ago : Time) : Option LastChange := some { user, time := noon - ago }
  let list (projects : List ProjectInfo) : Session := (Session.start { thesis with user := some "ada", now := noon, projects }).settle
  let field (session : Session) (name : String) : Option String := (session.called name).map session.value
  let pressIn (session : Session) (name key : String) : Session :=
    session.withNode name fun node => session.dispatch .keyDown node (.key { key, code := "", modifiers := {} })

  let session := list [project "p1" "Thesis" .owner (changed "ada" 0), project "p2" "Talk" .editor (changed "grace" (13 * hour)),
    project "p3" "Notes" .viewer]
  check "each project says who changed it last, and when" (session.says "ThesisownerChanged today at 12:00 by you" &&
    session.says "Talkcan editChanged yesterday at 23:00 by grace") fun _ => session.words
  check "unless that is not known" (session.says "Notescan read" && !session.says "readChanged")
  let american := (Session.start session.backend (language := "en-US")).settle
  check "Americans read it as they write it" (american.says "Changed yesterday at 11:00 PM by grace")
  let later := { session with backend := { session.backend with
    now := noon + 24 * hour
    projects := [project "p3" "Notes" .viewer (changed "grace" 0), project "p1" "Thesis" .owner (changed "ada" 0)] } }
  let later := (later.happen (.dom .focus NodeId.window NodeId.window .none)).settle
  check "whoever comes back to the window sees what happened meanwhile"
    (later.says "Notescan readChanged yesterday at 12:00 by graceThesisownerChanged yesterday at 12:00 by you" && !later.says "Talk")
    fun _ => later.words

  let many (count : Nat) : Session := list ((List.range count).map fun index => project s!"p{index}" s!"Übung {index}")
  let search := "Search the projects"
  expect "a list that fits into the window needs no search" (field (many 11) search) none
  expect "a longer one has it" (field (many 12) search) (some "")
  let found := (many 12).fill search " 1 ubung"
  check "it finds words in any order, without their accents"
    (["Übung 1", "Übung 10", "Übung 11"].all found.says && !found.says "Übung 2") fun _ => found.words
  expect "Enter opens the first one" (pressIn found search "Enter").settle.workspace.project.name "Übung 1"
  check "Escape brings all of them back" ((found.press "Escape").says "Übung 2")
  let lost := (many 12).fill search "exam"
  check "it says so if there is none" (lost.says "No project has that in its name." && !lost.says "Übung")
  let aside := ((many 12).click "Rename Übung 3").fill search "7"
  expect "what is being renamed stays in sight" (field aside "New name for Übung 3", aside.says "Übung 7") (some "Übung 3", true)

  let naming := session.click "Rename Thesis"
  let name := "New name for Thesis"
  expect "a new name starts from the old one" (field naming name, naming.browser.selection) (some "Thesis", (0, 6))
  let renamed := ((naming.fill name " Dissertation ").click "Rename").settle
  check "a project gets another name" (renamed.says "Dissertation" && !renamed.says "Thesis" && (renamed.called "Cancel").isNone)
  let long := String.ofList (List.replicate 101 'a')
  let refused := ((naming.fill name long).click "Rename").settle
  expect "a refused name can be changed" (field refused name, refused.says "A project has a name of 1 to 100 characters.") (some long, true)
  let same := (naming.click "Rename").settle
  expect "the same name changes nothing" (field same name, same.backend.requests) (none, session.backend.requests)
  check "Escape keeps the old one" ((naming.press "Escape").says "Thesisowner")
  expect "only owners can rename a project" ((session.called "Rename Talk").isSome, (session.called "Copy Talk").isSome) (false, true)
  let open_ := (openThesis.announce (.renamed "Dissertation")).hear
  check "a new name reaches everyone who has the project open"
    (open_.says "Dissertation" && open_.browser.other.contains (.setTitle "Dissertation · Typeproof"))

  -- What the server says about the projects when someone leaves one only arrives after they have changed something else.
  let late (change : Session → Session) : Session :=
    let left := (openThesis.click "Typeproof, all projects").serveAll
    let changed := (change { left with incoming := [] }).settle
    { changed with incoming := left.incoming }.settle
  let renamedMeanwhile := late fun session => ((session.click "Rename Thesis").fill name "Dissertation").click "Rename"
  check "an answer from before a new name does not bring the old one back"
    (renamedMeanwhile.says "Dissertation" && !renamedMeanwhile.says "Thesis") fun _ => renamedMeanwhile.words
  let deletedMeanwhile := late fun session => (session.click "Delete Thesis").click "Delete project"
  check "nor a project that was deleted" (!deletedMeanwhile.says "Thesis") fun _ => deletedMeanwhile.words

  let copying := session.click "Copy Notes"
  expect "a copy says what it is of" (field copying "Name of the new project") (some "Copy of Notes")
  expect "and opens" (copying.click "Copy").settle.workspace.project.name "Copy of Notes"
  let longest := (list [project "p1" (long.drop 1).copy]).click s!"Copy {long.drop 1}"
  expect "its name is no longer than allowed" ((field longest "Name of the new project").map (·.length)) (some 100)
  expect "no mistakes in the list" (#[later, found, aside, renamed, refused, same, longest, renamedMeanwhile, deletedMeanwhile].flatMap (·.browser.mistakes)) #[]

/-- What a new project starts with. -/
def templateTests : Check Unit := do
  let name := "Name of the new project"
  let start := "What to start with"
  let search := "Search the templates"
  /- The choices on screen, and the headings between them. -/
  let listed (session : Session) : List String :=
    (session.elements fun _ element => (element.settings.lookup "class").any (["group", "choice", "choice chosen"].contains ·)).map (session.words ·)
  let create (session : Session) : Session := ((session.fill name "Notes").click "Create").settle
  let asked (session : Session) (request : String) : Bool := session.backend.requests.contains request
  let article := "Short articleFor notes, or a preprint on arXiv"
  let empty := "Empty projectBlank, for files that you have already"

  let opened := (Session.start { thesis with user := some "ada" }).settle.click "New project"
  let naming := opened.settle
  check "a name is enough for a new project" (asked (create naming) "POST /api/projects/templates/article")
  let choosing := naming.click s!"{start}: Short article"
  expect "it can start with something else" (listed choosing) [article, empty, "Papers", "IEEE conferenceIEEEtran", "IEEE journalIEEEtran",
    "Résumés", "Modern CVmoderncv", "RésuméA student’s CV on one page"]
  for (query, found) in [("journal", ["Papers", "IEEE journalIEEEtran"]), ("conf paper", ["Papers", "IEEE conferenceIEEEtran"]),
      ("resume", ["Résumés", "RésuméA student’s CV on one page", "Modern CVmoderncv"]),
      ("students one-page cv", ["Résumés", "RésuméA student’s CV on one page"]), ("empty", [empty]), ("tran", [])] do
    expect s!"what {query} finds" (listed (choosing.fill search query)) found
  let missing := (choosing.fill search "neurips").press "Enter"
  check "for what is not there, it says why, and what else to do" (missing.says "“Upload a zip” makes a project from it.")

  let chosen := ((naming.fill name "Notes").click s!"{start}: Short article" |>.fill search "journal").press "Enter"
  expect "a choice leads back to the name" (listed chosen, chosen.browser.focused) ([], chosen.called name)
  let made := chosen.click "Create"
  check "what the server lacks is downloaded" (made.says "Downloading…")
  let made := made.settle
  expect "and the project opens" (made.workspace.project.name, asked made "POST /api/projects/templates/ieee-journal") ("Notes", true)
  let near := ((choosing.press "ArrowDown").press "Tab").press "Enter"
  check "nothing else is" (((near.fill name "Notes").click "Create").says "Creating…")
  let empty := create ((choosing.press "ArrowDown").press "Enter")
  check "a project can be empty" (asked empty "POST /api/projects")
  let refused := (create { chosen with backend := { chosen.backend with templates := [.article] } })
  check "if the server cannot do that, it says why" (refused.says "There is no such template.")
  let again := create (((refused.click s!"{start}: IEEE journal").fill search "article").press "Enter")
  expect "and something else can take its place" again.workspace.project.name "Notes"

  let closed := choosing.press "Escape"
  expect "Escape closes the list, and then the form" (listed closed, (closed.called name).isSome, ((closed.press "Escape").called name).isSome)
    ([], true, false)
  let early := opened.click s!"{start}: Short article"
  expect "the usual choices do not wait for the server" (listed early) [article, "Empty projectBlank, for files that you have already"]
  expect "and the others come when they are here" (listed (early.fill search "journal").settle) ["Papers", "IEEE journalIEEEtran"]
  expect "no mistakes with templates" (#[made, near, empty, again, closed, early.settle].flatMap (·.browser.mistakes)) #[]

end WebTests
