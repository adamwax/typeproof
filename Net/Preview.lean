import Net.Engine
import Net.PageSources
import Net.PageText

/-!
Pages whose text is newer than the rest of a PDF. While someone types, an engine that stays makes them in a moment, and they
take the place of those in the last PDF until there is the next one.

What somebody has typed must never disappear from a page again. A PDF is always a little older than the text, so people hear of it
only once the pages are there that have changed since. If one of them cannot be made, whoever has seen newer text than that of the
PDF waits for the next one.
-/

namespace Net

open Collab

/-- An edit that a page can have although the last PDF and its pages did not. -/
structure NewEdit where
  doc : DocId
  revision : Revision
  /-- Whether it is on the page for certain. If somebody else has made an error, other pages for the same order can lack it. -/
  isCertain : Bool := false
  /-- Whether people can see there what it has done. It may be for certain on some page, and still not on this one. -/
  isThere : Bool := false
deriving BEq, Repr, Inhabited

/-- A page that takes the place of one in a PDF. -/
structure FreshPage where
  /-- The number of the pass that this PDF comes from. -/
  pass : Nat
  number : Nat
  newer : Array NewEdit
  /-- Whether text has moved from it to the next page, and there is no new one in the place of that yet. -/
  hasMore : Bool := false
  /-- What its files are called. -/
  build : String

namespace Preview

/-- A page that waits for the next one. -/
structure Waiting where
  page : FreshPage
  /-- Whether people wait for it, because it has what somebody has typed, or what has moved on to it. Any other page only lacks
  something, so nobody should see it without the next one, however long that takes. -/
  isWanted : Bool
  /-- When it does not wait any longer, in milliseconds. That is open while the engine looks for what somebody has typed, because
  that may be on the next page now. -/
  limit : Option Nat
  /-- Whether the next page has new errors, so nobody can see what has moved on to it. Then this one waits for as long as that is
  so. -/
  isBlocked : Bool := false

/-- An order for pages that is under way. -/
structure Order where
  number : Nat
  /-- When it was made, in milliseconds. -/
  began : Nat
  /-- The file that has changed. Without one, it is only for pages that still have to change with others. -/
  file : Option (DocId × Ask)
  /-- Whether it asks for all that has changed there since the last PDF was made. One from before that PDF does not. -/
  isWhole : Bool := true
  /-- Whether a page has new errors. Someone may be in the middle of a command. -/
  isFlawed : Bool := false
  /-- Since when the next order can come, in milliseconds. From then on, there are only pages left that have to change with those
  that came. -/
  freed : Option Nat := none

def Order.isFree (order : Order) : Bool := order.freed.isSome

/-- What to order when a file has changed. -/
structure Change where
  /-- In the order of the text. The engine looks for one after the other, and could pass over one that comes before the last. -/
  places : List Tex.Place
  /-- All files that people have open, as LaTeX gets to see them. -/
  texts : Array Engine.Text
  /-- The file with these places. -/
  file : Option (DocId × Ask)
  /-- Its path, and where the edits are in its text, each with the start of its line. -/
  path : String := ""
  edits : List (Placed × Nat) := []
  /-- The edits of other files that LaTeX gets to see although the pages lack them. -/
  others : Array (DocId × String × List Revision) := #[]

/-- What of that a page has, given where it was read. An engine that does not tell could have put everything on it. -/
def Change.on (change : Change) (sources? : Option Pdf.Sources) : Array NewEdit :=
  let others := change.others.flatMap fun (doc, path, edits) =>
    if sources?.all (shows · path) then edits.toArray.map fun revision => { doc, revision } else #[]
  match change.file with
  | none => others
  | some (doc, _) =>
    let shown := change.edits.filter fun (edit, _) => sources?.any (showsAny · change.path edit.spans)
    others ++ change.edits.toArray.map fun (edit, line) => {
      doc, revision := edit.revision, isCertain := shown.any (·.2 == line)
      isThere := sources?.all (showsChange · change.path edit.spans) }

end Preview

open Preview in
/-- The last PDF of a main file, and the pages that are newer. -/
structure Preview where
  /-- The number of its pass, if that was made by an engine which stays. Without one, there are no pages. -/
  pass : Option Nat
  /-- Where people get the PDF. -/
  pdf : String
  /-- How many pages that has. -/
  length : Nat := 0
  isDraft : Bool
  flaws : Nat
  /-- Whether everybody can have it at once, whatever flaws it has. Nobody is in the middle of what is on it. -/
  isForAll : Bool := false
  files : Std.HashMap DocId PageText
  /-- The latest of each page. Those of the next pass can come before its PDF does. -/
  pages : Array FreshPage := #[]
  /-- Pages that wait for the next one. Without that, a line that has moved on would be on neither of the two for a moment. -/
  waiting : Array Waiting := #[]
  /-- The last order. The engine may still be at the one before if that is free. -/
  order : Option Order := none
  /-- Whether pages may still have to change with others. The engine cannot make them as long as there is an error before them. -/
  isBehind : Bool := false
  /-- Since when a page is missing, in milliseconds. Someone may be in the middle of a command. -/
  broken : Option Nat := none
  /-- Until when the compile waits before it goes on, and how it hears that people know of the PDF. -/
  hold : Option (Nat × IO.Promise Unit) := none

namespace Preview

/-- How many places to ask for at once. -/
private def maxPlaces : Nat := 16

/-- The places to ask for, in the order of the text. The latest edits count most, and of characters in a row the first and the
last. -/
private def placesOf (edits : List Placed) : List Nat :=
  let ofSpan (span : Span) : List Nat :=
    let last := max span.start (span.stop - 1)
    last :: (List.range' span.start (span.length / 2000 + 1) 2000).filter (· < last)
  let all := (edits.reverse.flatMap fun edit => edit.spans.flatMap ofSpan).eraseDups
  let known := Std.HashSet.ofList all
  ((all.filter fun place => !(0 < place && known.contains (place - 1) && known.contains (place + 1))).take maxPlaces).mergeSort

/-- Where the line with a place starts. -/
private partial def lineStart (text : Text) (place : Nat) : Nat :=
  let start := place - 500
  match (text.slice { start, stop := place }).toList.reverse.findIdx? (· == '\n') with
  | some after => place - after
  | none => if start == 0 then 0 else lineStart text start

/-- What to order now, if anything has changed. `documents` are those that people have open, and `isShown` tells which files are
on pages. Each order is about one file, and whoever has waited for longest comes first. The second part says when to look again if
nothing happens until then. -/
def change? (preview : Preview) (documents : Array (DocId × Document)) (isShown : String → Bool) (now : Time) :
    Option Change × Option Time :=
  let known := documents.filterMap fun (doc, document) => do
    let page ← preview.files[doc]?
    guard (isShown page.path)
    return (doc, document, page)
  let asks := known.map fun (doc, document, page) => (doc, page.next? document now)
  let due? := (asks.filterMap (·.2.2)).toList.min?
  let next? := ((asks.filterMap fun (doc, ask?, _) => ask?.map (doc, ·)).toList.mergeSort (·.2.since ≤ ·.2.since)).head?
  if next?.isNone && !(preview.isBehind && preview.order.all (·.isFlawed)) then (none, due?) else
    let asked (doc : DocId) : Option Ask := next?.bind fun (name, ask) => if name == doc then some ask else none
    let texts := known.map fun (doc, document, page) =>
      let text := ((asked doc).getD (page.base document)).text
      let read := Thunk.mk fun _ => (document.read text).getD (document.text, [], [])
      ({ path := page.path, version := { name := doc, text, missing := read.map (·.2.1) }, text := fun _ => read.get.1.toString }
        : Engine.Text)
    let others := known.filterMap fun (doc, document, page) =>
      if (asked doc).isSome then none else some (doc, page.path, (page.base document).edits.map (·.1))
    let change : Change := { places := [], texts, file := next?, others }
    let withPlaces? : Option Change := do
      let (doc, ask) ← next?
      let (_, document, { path, .. }) ← known.find? (·.1 == doc)
      let (first, _) ← ask.edits.head?
      let (text, _, own) ← document.read ask.text (first - 1)
      let edits := (placed own).filter fun edit => ask.edits.any (·.1 == edit.revision)
      return { change with
        path, places := (placesOf edits).map ({ path, position := · })
        edits := edits.map fun edit => (edit, lineStart text ((edit.spans.head?.map (·.start)).getD 0)) }
    (some (withPlaces?.getD change), due?)

/-- Takes in that the engine has an order for a change. -/
def start (preview : Preview) (number : Nat) (change : Change) (now : Nat) : Preview :=
  { preview with
    files := change.file.elim preview.files fun (doc, ask) => preview.files.modify doc (·.order ask)
    order := some { number, began := now, file := change.file } }

/-- How long a page waits for the next one, in milliseconds. It may have what somebody has just typed. -/
private def longestWait : Nat := 100

private def isInPlaceOf (page other : FreshPage) : Bool := page.pass == other.pass && page.number == other.number

/-- Whether something has moved from one page to another that is on neither of the two yet. -/
private def movesTo (page next : FreshPage) : Bool :=
  page.hasMore && page.pass == next.pass && page.number + 1 == next.number

/-- Lets some of the pages go that wait. Pages in a row belong together, so `isReady` is asked about each row. -/
private def letGo (preview : Preview) (isReady : (row : List Waiting) → (last : Waiting) → Bool) : Preview :=
  let sorted := preview.waiting.toList.mergeSort fun { page := one, .. } { page := other, .. } =>
    (compareLex (compareOn (·.pass)) (compareOn (·.number)) one other).isLE
  let rows := sorted.splitBy fun { page := one, .. } { page := next, .. } => one.pass == next.pass && one.number + 1 == next.number
  let ready := (rows.filter fun row => row.getLast?.any (isReady row)).flatten.map (·.page)
  let goes (page : FreshPage) : Bool := ready.any (isInPlaceOf page)
  let settle (page : FreshPage) : FreshPage := { page with hasMore := page.hasMore && !ready.any (movesTo page) }
  { preview with
    pages := (preview.pages.filter (!goes ·) ++ ready).map settle
    waiting := preview.waiting.filter (!goes ·.page) }

/-- Lets the pages go that have waited for long enough, or whose next one is there. -/
def release (preview : Preview) (now : Nat) : Preview :=
  preview.letGo fun row last => !last.isBlocked && (!last.page.hasMore || row.any (·.limit.any (· ≤ now)))

/-- Lets all pages go, except for those that would lack something without the next one. -/
def releaseAll (preview : Preview) : Preview := preview.letGo fun _ last => !last.isBlocked

/-- Until when the next order waits for a page that belongs to the last one. Somebody has typed on the page before that, and
something has moved on from there. Until the other one has that, people see it nowhere, or they will in a moment. It takes about as
long as the page before. -/
def debt? (preview : Preview) : Option Nat := do
  let { began, freed, isFlawed, .. } ← preview.order
  let freed ← freed
  let pages := preview.pages ++ preview.waiting.map (·.page)
  guard (!isFlawed && pages.any fun page => page.newer.any (·.isThere) && page.hasMore && !pages.any (movesTo page))
  return freed + 2 * (freed - began)

/-- Takes in a page that has come for an order. It has no more time to wait than the one that it takes the place of, and none if it
has something that has gone from the page before already. -/
def add (preview : Preview) (order : Nat) (page : FreshPage) (now : Nat) : Preview :=
  let (older, others) := preview.waiting.partition (isInPlaceOf page ·.page)
  let isOpen := preview.order.any fun last => last.number == order && !last.isFree
  let isLate := preview.pages.any (movesTo · page)
  let isWanted := isLate || older.any (·.isWanted) || page.newer.any (·.isThere) || others.any (movesTo ·.page page)
  let limit := if isLate then some now else
    older[0]?.bind (·.limit) <|> if isOpen || !isWanted then none else some (now + longestWait)
  let isShown := some page.pass == preview.pass
  let files := if !isShown then preview.files else page.newer.foldl (init := preview.files) fun files edit =>
    if edit.isCertain then files.modify edit.doc (·.show_ edit.revision) else files
  { preview with
    waiting := others.push { page, isWanted, limit }, files, isBehind := preview.isBehind || page.hasMore }.release now

/-- Takes in for the file of an order what has come of that. One from before the last PDF says nothing about the new one. -/
private def settle (preview : Preview) (order : Order) (change : PageText → Ask → PageText) : Std.HashMap DocId PageText :=
  match order.file with
  | some (doc, ask) => if order.isWhole then preview.files.modify doc (change · ask) else preview.files
  | none => preview.files

/-- Takes in that a page has new errors for an order. If something has moved on to it, that is on none of the pages before it, so
they wait until this one can be made. -/
def flaw (preview : Preview) (order number now : Nat) : Preview :=
  match preview.order.filter (·.number == order) with
  | none => preview
  | some last =>
    let isMoving (number : Nat) : Bool := preview.waiting.any fun { page, .. } => page.number == number && page.hasMore
    let isBefore (page : FreshPage) : Bool :=
      page.number < number && (List.range' page.number (number - page.number)).all isMoving
    let block (last : Waiting) : Waiting := if isBefore last.page then { last with limit := none, isBlocked := true } else last
    { preview with
      waiting := preview.waiting.map block, order := some { last with isFlawed := true }
      files := if last.isFree then preview.settle last .fail else preview.files
      broken := preview.broken <|> some now }

/-- Takes in that the next order can come. Each place of the last one has its page now, unless there are errors, or it `isCut`,
because it has taken too long. Then the next one for this file asks for the same places again. -/
def free (preview : Preview) (isCut : Bool) (now : Nat) : Preview :=
  match preview.order.filter (!·.isFree) with
  | none => preview
  | some order =>
    let files := preview.settle order (if order.isFlawed || isCut then .fail else .finish)
    let isBroken := order.isFlawed || files.any fun _ page => page.isBroken
    { preview with
      files, order := some { order with freed := some now }, broken := if isBroken then preview.broken <|> some now else none
      waiting := preview.waiting.map fun last =>
        if last.isBlocked || !last.isWanted then last else { last with limit := last.limit <|> some (now + longestWait) } }

/-- Takes in that nothing more comes for the last order. If a whole pass has begun since, that still brings the pages that others
wait for. -/
def finish (preview : Preview) (isCut : Bool) (now : Nat) (isCompiling : Bool := false) : Preview :=
  let isFlawed := preview.order.any (·.isFlawed)
  let free := preview.free isCut now
  let ended := if isCompiling then free else free.releaseAll
  { ended with
    order := none, isBehind := preview.isBehind && isFlawed
    -- The next page can look the same although something has moved on to it.
    pages := if isCompiling || isFlawed || isCut then ended.pages else ended.pages.map ({ · with hasMore := false }) }

/-- What the PDF was made from, of the files that people have open. -/
private def openFiles (preview : Preview) (documents : Array (DocId × Document)) (isIn : String → Bool) :
    List (DocId × PageText × Document) :=
  documents.toList.filterMap fun (doc, document) => (preview.files[doc]?.filter (isIn ·.path)).map (doc, ·, document)

/-- What the next PDF does without while people type, except for those who have `rested`. `isShown` tells which files are on
pages. -/
def leftOut (preview : Preview) (documents : Array (DocId × Document)) (isShown : String → Bool) (rested : List SessionId) :
    Std.HashMap DocId (List Placed) :=
  let all := (preview.openFiles documents isShown).map fun (doc, page, document) => (doc, page.leftOut document rested)
  .ofList (all.filter (!·.2.isEmpty))

/-- Whether that PDF has anything that no whole pass has had. `isRead` tells which files it is made from. -/
def hasNews (preview : Preview) (documents : Array (DocId × Document)) (isRead isShown : String → Bool) : Bool :=
  (preview.openFiles documents isRead).any fun (_, page, document) => page.hasNews document (isShown page.path)

/-- Takes in that a whole pass over some files has made no PDF. -/
def miss (preview : Preview) (files : Std.HashMap DocId PageText) : Preview :=
  { preview with files := preview.files.map fun doc page =>
      { page with passed := files[doc]?.elim page.passed (page.passed.join ·.made) } }

/-- Whether an earlier pass had something that the PDF lacks. Then its log does not have all errors that people know of. -/
def isBehindPasses (preview : Preview) : Bool := preview.files.any fun _ page => !page.made.covers page.passed

/-- Everyone who has typed something that no whole pass has had because LaTeX stumbles over it, with the time of their last edit
in any file. What has come at once has no such time. Nobody is still at it. -/
def stumblers (preview : Preview) (documents : Array (DocId × Document)) (isShown : String → Bool) :
    List (SessionId × Time) :=
  let known := (preview.openFiles documents isShown).map (·.2)
  let sessions := known.flatMap fun (page, document) =>
    page.alone.filter fun session => session == "" || (page.lastEdit? document session).isSome
  sessions.eraseDups.map fun session =>
    (session, if session == "" then 0 else (known.filterMap fun (page, document) => page.lastEdit? document session).max?.getD 0)

/-- The pages that belong to the PDF. -/
def ownPages (preview : Preview) : Array FreshPage := preview.pages.filter (some ·.pass == preview.pass)

/-- Whether some pages that people have show what neither the PDF nor its own pages are sure to have. A page that waits for the
next one is not there yet. -/
def lacks (preview : Preview) (pages : Array FreshPage) : Bool :=
  let waiting := Std.HashSet.ofArray (preview.waiting.flatMap (·.page.newer.map fun { doc, revision, .. } => (doc, revision)))
  pages.any (·.newer.any fun { doc, revision, .. } => preview.files[doc]?.any fun { made, seen, shown, .. } =>
    seen.has revision && (!shown.has revision || !made.has revision && waiting.contains (doc, revision)))

/-- Whether nobody has ordered some of that yet for this PDF. -/
def awaits (preview : Preview) (pages : Array FreshPage) : Bool :=
  pages.any (·.newer.any fun { doc, revision, .. } => preview.files[doc]?.any fun { seen, ordered, .. } =>
    seen.has revision && !ordered.has revision)

/-- Whether people who have these pages can hear of the PDF. What they have seen that it lacks has been ordered, and none of it is
on its way or waits for the next page. There may be more pages to come, but while people type, there always are. -/
def isReady (preview : Preview) (pages : Array FreshPage) : Bool :=
  !preview.awaits pages && preview.waiting.all (·.isBlocked) && (preview.order.all (·.isFree) || !preview.lacks pages)

/-- Goes on after the last preview, which was of an earlier pass. -/
def after (preview last : Preview) : Preview :=
  { preview with
    files := preview.files.map fun doc page => last.files[doc]?.elim page page.after
    -- A pass that has only gone over the end again has not counted its pages.
    length := if preview.length == 0 then last.ownPages.foldl (max · ·.number) last.length else preview.length
    pages := last.pages.filter (some ·.pass == preview.pass)
    waiting := last.waiting.filter (some ·.page.pass == preview.pass)
    order := last.order.map ({ · with isWhole := false })
    broken := if preview.pass.isSome then last.broken else none }

end Preview

end Net
