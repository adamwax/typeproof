import Net.CommandName

/-!
Which text of a file LaTeX gets while people type. With several people at work, somebody is nearly always in the middle of a
command, and nobody would see anything new if that held up all of them. So an order for pages has what people see already, and the
latest edits of some of them. If there are errors, each of these people gets orders of their own from then on. Whoever has errors
even then gets one without the command that is to blame. For that, they wait until they have typed on or rested, and the others see
what they type all the same.

People are told apart by their sessions, because someone can have the same file open twice. What comes at once has no session, such
as a push with Git, an upload or an earlier version. Nobody is in the middle of that, so every text has it.
-/

namespace Net

open Collab

/-- What pages are ordered for. -/
structure Ask where
  /-- What LaTeX gets to see. -/
  text : Variant
  /-- What the pages lack of that: the revisions that the edits have made, and their sessions. The first edit comes first. -/
  edits : List (Revision × SessionId)
  /-- When the first of these was made that nobody has ordered pages for. -/
  since : Time := 0
  /-- Whether it has all that had errors so far. Somebody may have completed what somebody else has begun. -/
  isTogether : Bool := false
  /-- Whether it lacks the command that somebody's own order had errors with. -/
  isPart : Bool := false
deriving Repr, Inhabited

/-- A file as the pages show it. -/
structure PageText where
  /-- Where it was when the PDF was made. -/
  path : String
  /-- What the PDF was made from. -/
  made : Variant
  /-- What the PDF and its pages have. -/
  shown : Variant := made
  /-- What people may have seen on the pages of earlier PDFs. -/
  seen : Variant := made
  /-- What pages have been ordered for, whatever came of it. -/
  ordered : Variant := made
  /-- What whole passes have had, whatever came of it. After some errors, LaTeX makes no PDF. -/
  passed : Variant := made
  /-- The sessions that get orders of their own, because LaTeX has stumbled over what they have typed. The one without a name is
  for what every text has. -/
  alone : List SessionId := []
  /-- What there have been orders for without a command that had errors, whatever came of them. -/
  parts : Variant := made
  /-- Up to which revision everything that had errors has been tried together. -/
  together : Revision := made.completeTo
deriving Inhabited

namespace PageText

/-- The edits after the last one up to which a variant has all of them, without those that leave the text as it is. -/
private def editsAfter (variant : Variant) (document : Document) : List (Entry × Revision) :=
  (document.between (max document.start variant.completeTo) document.revision).filter fun (entry, _) => !entry.op.isNothing

/-- The edits that the pages lack, with their places in the text as it is now. -/
private def news (page : PageText) (document : Document) : List Placed :=
  (placed (editsAfter page.shown document)).filter (!page.shown.has ·.revision)

/-- Whether LaTeX can do without an edit for now, because somebody may be at it and nobody has seen it on a page. -/
private def isLoose (page : PageText) (revision : Revision) (session : SessionId) : Bool :=
  session != "" && !page.seen.has revision

/-- Whether an edit is in the middle of what another one has brought, or right beside it. -/
private def touches (edit other : Placed) : Bool :=
  other.spans.any fun whole => whole.start < whole.stop && edit.spans.any fun span =>
    span.start ≤ whole.stop && whole.start ≤ span.stop

/-- An order for all news that every text has, and for some others. Whoever types in the middle of something that is left out has
to wait for that. -/
private def ask (page : PageText) (document : Document) (news : List Placed) (isIn : Placed → Bool) : Ask :=
  let left := news.foldl (init := []) fun left edit =>
    let isOut := page.isLoose edit.revision edit.origin.session && (!isIn edit || left.any (touches edit))
    if isOut then left ++ [edit] else left
  let lacks := left.map (·.revision)
  let edits := news.filter (!lacks.contains ·.revision)
  { text := Variant.trim { revision := document.revision, lacks }
    edits := edits.map fun { revision, origin, .. } => (revision, origin.session)
    since := (edits.find? (!page.ordered.has ·.revision)).elim 0 (·.origin.time) }

/-- What every text has, without anything that somebody may be at. -/
def base (page : PageText) (document : Document) : Ask := page.ask document (page.news document) fun _ => false

/-- Who is in the middle of a name: their session, the first edit of that name, and when LaTeX sees it all the same. -/
private def halfTyped (page : PageText) (document : Document) (news : List Placed) (now : Time) :
    List (SessionId × Revision × Time) :=
  let latest := news.filter fun { revision, origin, .. } =>
    page.isLoose revision origin.session && !page.ordered.has revision
  (latest.map (·.origin.session)).eraseDups.filterMap fun session => do
    let own := latest.filter (·.origin.session == session)
    let due := (← own.getLast?).origin.time + CommandName.longestPause
    guard (now < due)
    return (session, ← CommandName.firstEdit? document.text own, due)

/-- What to order pages for now, if there is anything new. The second part says when to look again if nothing happens until
then. -/
def next? (page : PageText) (document : Document) (now : Time) : Option Ask × Option Time :=
  let news := page.news document
  let names := page.halfTyped document news now
  let ask (isIn : SessionId → Revision → Bool) : Ask := page.ask document news fun { revision, origin := { session, .. }, .. } =>
    isIn session revision && !names.any fun (other, first, _) => other == session && first ≤ revision
  let hasNews (ask : Ask) : Bool := ask.edits.any (!page.ordered.has ·.1)
  let part? (session : SessionId) : Option Ask := do
    let own := news.filter fun { revision, origin, .. } => origin.session == session && page.isLoose revision session
    let suspects := CommandName.suspects document.text own
    guard !suspects.isEmpty
    let part := ask fun other revision => other == session && !suspects.contains revision
    let first ← own.find? fun { revision, .. } => !page.parts.has revision && part.edits.any (·.1 == revision)
    return { part with since := first.origin.time, isPart := true }
  let base := ask fun _ _ => false
  -- The next PDF waits for what people have seen, so that comes before everything else.
  if hasNews base then (some { base with since := 0 }, none) else
    let own := page.alone.map fun session => ask fun other _ => other == session
    let asks := page.alone.filterMap part? ++ ((ask fun session _ => !page.alone.contains session) :: own).filter hasNews
    let due? := (names.map (·.2.2)).min?
    match asks.mergeSort (·.since ≤ ·.since) with
    | first :: _ => (some first, due?)
    | [] =>
      let all := ask fun _ _ => true
      let failed := news.filter fun { revision, origin, .. } =>
        page.isLoose revision origin.session && all.edits.any (·.1 == revision)
      let rested := (failed.map (·.origin.time + CommandName.longestPause)).max?.getD 0
      if (failed.map (·.origin.session)).eraseDups.length < 2 || failed.all (·.revision ≤ page.together) then (none, due?)
      else if rested ≤ now then (some { all with isTogether := true }, due?)
      else (none, some (due?.elim rested (min rested)))

/-- Takes in that there is an order. -/
def order (page : PageText) (ask : Ask) : PageText :=
  { page with
    ordered := page.ordered.join ask.text
    parts := if ask.isPart then page.parts.join ask.text else page.parts
    together := if ask.isTogether || ask.text.lacks.isEmpty then max page.together ask.text.revision else page.together }

/-- Takes in that a page shows an edit. -/
def show_ (page : PageText) (edit : Revision) : PageText := { page with shown := page.shown.add edit }

/-- What an order has that others can do without. If there is nothing like that, it is for what every text has. -/
private def tried (page : PageText) (ask : Ask) : List (Revision × SessionId) :=
  ask.edits.filter fun (revision, session) => page.isLoose revision session

private def sessionsOf (tried : List (Revision × SessionId)) : List SessionId :=
  if tried.isEmpty then [""] else (tried.map (·.2)).eraseDups

/-- Takes in that all pages have come for an order. -/
def finish (page : PageText) (ask : Ask) : PageText :=
  let mended := if ask.isPart then [] else sessionsOf (page.tried ask)
  { page with shown := page.shown.join ask.text, alone := page.alone.removeAll mended }

/-- Takes in that there were errors, or that a page took too long. Whoever has typed what the order was for gets orders of their
own from now on. If there are several, nobody knows yet who has made the errors, so each of them gets another try. -/
def fail (page : PageText) (ask : Ask) : PageText :=
  let tried := page.tried ask
  let sessions := sessionsOf tried
  let alone := page.alone.removeAll sessions ++ sessions
  if ask.isTogether || sessions.length < 2 then { page with alone }
  else { page with alone, ordered := page.ordered.without ((tried.map (·.1)).filter (!page.shown.has ·)) }

/-- The same file with the next PDF. -/
def after (page last : PageText) : PageText :=
  { page with
    seen := last.seen.join last.shown, passed := last.passed.join page.made
    alone := last.alone.filter (· != ""), together := max page.together last.together }

/-- What the next PDF does without while people type: all that nobody sees on a page yet, because it may be half a command. Of
those who have `rested`, everything comes, together with what they have typed in the middle of. -/
def leftOut (page : PageText) (document : Document) (rested : List SessionId) : List Placed :=
  Prod.snd <| (page.news document).foldr (init := ([], [])) fun edit (come, left) =>
    if !page.isLoose edit.revision edit.origin.session then (come, left)
    else if rested.contains edit.origin.session || come.any (touches · edit) then (edit :: come, left)
    else (come, edit :: left)

/-- Whether that PDF has anything that no whole pass has had. Nothing is left out of a file that is never on a page, such as a
database. -/
def hasNews (page : PageText) (document : Document) (isShown : Bool) : Bool :=
  (editsAfter page.passed document).any fun ({ origin, .. }, revision) =>
    !page.passed.has revision && (!isShown || page.shown.has revision || !page.isLoose revision origin.session)

/-- When a session has typed last, if no whole pass has had that. -/
def lastEdit? (page : PageText) (document : Document) (session : SessionId) : Option Time :=
  let own := (editsAfter page.passed document).filter fun ({ origin, .. }, revision) =>
    origin.session == session && !page.passed.has revision
  (own.map (·.1.origin.time)).max?

/-- Whether something is missing although pages have been ordered for it. -/
def isBroken (page : PageText) : Bool := !page.shown.covers page.ordered

end PageText

end Net
