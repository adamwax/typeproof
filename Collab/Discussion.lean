import Std.Data.HashMap
import Std.Data.HashSet
import Collab.Comment
import Collab.Document
import Collab.Excerpt

/-! What people say about the text of a project, and where that text is by now. -/

namespace Collab

/-! ## What people say -/

/-- Something that someone has done with a comment. -/
structure DeedEntry where
  id : DeedId
  comment : CommentId
  user : UserId
  time : Time
  deed : Deed
  /-- What the text was that a new comment is about. -/
  about : Excerpt := default
deriving Repr, BEq, DecidableEq, Inhabited

/-- A comment, with what it takes to find its words. -/
structure Discussion where
  /-- Its file is the one in which it was started. -/
  comment : Comment
  about : Excerpt
  /-- Where the words were at first. -/
  revision : Revision
  span : Span
deriving Repr, Inhabited

abbrev Discussions := Std.HashMap CommentId Discussion

namespace Discussions

/-- How many comments a project can have, and how many remarks a comment. -/
def most : Nat := 5000

private def nameAllowed (name : String) : Bool :=
  !name.isEmpty && name.utf8ByteSize ≤ 100

private def checkText (text : String) : Except String Unit := do
  if text.trimAscii.isEmpty then throw "A comment needs some words."
  if Comment.longest < text.length then throw s!"A comment can have at most {Comment.longest} characters."

/-- Finds out whether someone can do this with a comment, or gives the reason why not. The result says whether it still has to
be done. Someone who has lost the connection sends everything again that may not have arrived. -/
def check (all : Discussions) (user : UserId) (isOwner : Bool) (id : DeedId) (name : CommentId) (deed : Deed) :
    Except String Bool := do
  unless nameAllowed id && nameAllowed name do throw "That comment needs another name."
  let own (remark : Remark) : Bool := remark.author == user
  match deed, all[name]? with
  | .start (text := text) .., none =>
    checkText text
    if most ≤ all.size then throw s!"A project can have at most {most} comments."
    return true
  | .start .., some { comment, .. } =>
    if comment.remarks.head?.any fun first => first.id == id && own first then return false
    throw "That comment needs another name."
  | .withdraw _, none => return false
  | _, none => throw "Somebody has deleted that comment."
  | .answer text, some { comment, .. } =>
    if comment.remarks.any fun remark => remark.id == id && own remark then return false
    checkText text
    if most ≤ comment.remarks.length then throw s!"A comment can have at most {most} answers."
    return true
  | .revise remark text, some { comment, .. } =>
    let some remark := comment.remarks.find? (·.id == remark) | throw "Somebody has deleted that."
    unless own remark do throw "Only whoever wrote something can change it."
    checkText text
    return remark.text != text
  | .withdraw remark, some { comment, .. } =>
    let some remark := comment.remarks.find? (·.id == remark) | return false
    unless own remark || isOwner do throw "Only whoever wrote something can delete it, and the owner of the project."
    return true
  | .settle isDone, some { comment, .. } => return comment.done.isSome != isDone

/-- What people say after somebody has done something that `check` allows. -/
def step (all : Discussions) (entry : DeedEntry) : Option Discussions := do
  let { id, comment := name, user, time, deed, about } := entry
  if let .start doc revision span text := deed then
    let comment := { doc, words := about.words, remarks := [{ id, author := user, time, text }] }
    return all.insert name { comment, about, revision, span }
  let known ← all[name]?
  match known.comment.after id user time deed with
  | some comment => return all.insert name { known with comment }
  | none => return all.erase name

end Discussions

/-! ## Where the text is -/

/-- Where the comments of one file are. -/
structure Placements where
  revision : Revision
  marks : Array (CommentId × Mark) := #[]
  /-- Those that somebody started later than that. -/
  later : Array (Revision × CommentId × Mark) := #[]
deriving Repr, BEq, Inhabited

/-- What the disk has of the comments of a file: the revision at which it knows where they are, and what the words of each were
right before they went. -/
abbrev SavedPlaces := DocId × Revision × List (CommentId × Mark × Option Excerpt)

private def Placements.has (file : Placements) (comment : CommentId) : Bool :=
  file.marks.any (·.1 == comment) || file.later.any (·.2.1 == comment)

/-- Where all comments of a project are. -/
structure Whereabouts where
  files : Std.HashMap DocId Placements := ∅
  /-- What the words of a comment were right before they went. -/
  lost : Std.HashMap CommentId Excerpt := ∅
deriving Inhabited

namespace Whereabouts

/-- Adds a comment to a file. -/
def add (places : Whereabouts) (doc : DocId) (revision : Revision) (comment : CommentId) (mark : Mark) : Whereabouts :=
  { places with files := places.files.alter doc fun
    | none => some { revision, marks := #[(comment, mark)] }
    | some file =>
      if file.revision = revision then some { file with marks := file.marks.push (comment, mark) }
      else if file.revision < revision then some { file with later := file.later.push (revision, comment, mark) }
      else some {
        revision, marks := #[(comment, mark)]
        later := file.later ++ file.marks.map fun (comment, mark) => (file.revision, comment, mark) } }

/-- The file that a comment is in. -/
def fileOf? (places : Whereabouts) (comment : CommentId) : Option DocId :=
  places.files.toList.findSome? fun (doc, file) => if file.has comment then some doc else none

def remove (places : Whereabouts) (comment : CommentId) : Whereabouts :=
  match places.fileOf? comment with
  | none => places
  | some doc => {
    files := places.files.modify doc fun file => { file with
      marks := file.marks.filter (·.1 != comment), later := file.later.filter (·.2.1 != comment) }
    lost := places.lost.erase comment }

/-- Every comment of the project, with its file and its place there if that is known by now. -/
def all (places : Whereabouts) : Array (CommentId × DocId × Option Mark) :=
  places.files.fold (init := #[]) fun found doc file =>
    found ++ file.marks.map (fun (comment, mark) => (comment, doc, some mark)) ++
      file.later.map (fun (_, comment, _) => (comment, doc, none))

/-- What to look for in what an edit has brought to a file, if a comment there or in another file `doc` can be helped by it.
Letters that somebody types come one by one, so they only matter where the words are missing. `hasLeft` tells whether that same
edit has taken the words away. -/
private def soughtFor (places : Whereabouts) (discussions : Discussions) (news : Excerpt.News) (brought : List Replacement)
    (isTyped hasLeft : Bool) (doc : DocId) (comment : CommentId) (mark : Mark) : Option Excerpt.Sought := do
  let near (reach : Nat) : Bool := doc == news.doc && brought.any fun { place, come, .. } =>
    mark.span.start ≤ place + come + reach && place ≤ mark.span.stop + reach
  if mark.isGone then
    guard (!isTyped || near 0)
    let { about, .. } ← discussions[comment]?
    let excerpts := places.lost[comment]?.toList ++ [about]
    -- What takes words away and brings them somewhere else has moved them, wherever there are others like them.
    return { doc, span := mark.span, excerpts := if hasLeft then excerpts.map ({ · with rival := none }) else excerpts }
  else
    guard (near Comment.longest)
    let { about, .. } ← discussions[comment]?
    let length := about.words.length
    guard (mark.span.length < length && near length)
    return { doc, span := { start := mark.span.start - length, stop := mark.span.stop + length }, excerpts := [about] }

/-- What the disk has to know. -/
def saved (places : Whereabouts) : List SavedPlaces :=
  places.files.toList.filterMap fun (doc, { revision, marks, .. }) =>
    if marks.isEmpty then none
    else some (doc, revision, marks.toList.map fun (comment, mark) => (comment, mark, places.lost[comment]?))

/-- Goes on from what the disk knows. A comment that is not in it was started later, and is where it was started. -/
def load (discussions : Discussions) (saved : List SavedPlaces) : Whereabouts :=
  let known := saved.foldl (init := {}) fun places (doc, revision, marks) =>
    marks.foldl (init := places) fun places (comment, mark, last) =>
      if !discussions.contains comment then places
      else
        let places := places.add doc revision comment mark
        match last with
        | some last => { places with lost := places.lost.insert comment last }
        | none => places
  let placed := known.all.foldl (init := (∅ : Std.HashSet CommentId)) fun placed (comment, _) => placed.insert comment
  discussions.fold (init := known) fun places name { comment, revision, span, .. } =>
    if placed.contains name then places else places.add comment.doc revision name { span }

/-- Adds a comment that somebody has started at a revision of a file. It goes along with the edits since then. -/
def start (places : Whereabouts) (doc : DocId) (document : Document) (revision : Revision) (comment : CommentId)
    (span : Span) : Whereabouts :=
  let (mark, last, _) := (document.since revision).foldl (init := (({ span } : Mark), none, revision))
    fun (mark, last, revision) { op, .. } =>
      let next := mark.follow op.replacements
      let last := if next.isGone && !mark.isGone then (document.textAt revision).map (.of · mark.span) else last
      (next, last, revision + 1)
  let places := places.add doc document.revision comment mark
  match last with
  | some last => { places with lost := places.lost.insert comment last }
  | none => places

/-- Looks for the words of comments that are gone in what an edit has brought, and returns those that are back. A comment that
has only a part of its words left gets all of them back in the same way. The words of those in `left` went with that edit. -/
private def seek (places : Whereabouts) (discussions : Discussions) (news : Excerpt.News) (left : Std.HashSet CommentId)
    (revision : Revision) : Whereabouts × Array CommentId :=
  let brought := news.replacements.filter (0 < ·.come)
  if brought.isEmpty then (places, #[]) else
  let isTyped := brought.all (·.come ≤ 1)
  let sought := places.files.fold (init := #[]) fun sought doc { marks, .. } =>
    if isTyped && doc != news.doc then sought
    else marks.foldl (init := sought) fun sought (comment, mark) =>
      match places.soughtFor discussions news brought isTyped (left.contains comment) doc comment mark with
      | some words => sought.push (comment, mark, words)
      | none => sought
  sought.foldl (init := (places, #[])) fun (places, back) (comment, { span, isGone }, words) =>
    match Excerpt.find? words [news] with
    | none => (places, back)
    | some found =>
      let isMore := found.doc == words.doc && found.span.start ≤ span.start && span.stop ≤ found.span.stop
      if isGone || isMore then
        ((places.remove comment).add found.doc revision comment { span := found.span }, back.push comment)
      else (places, back)

/-- Takes in an edit of a file. It leads from the text `before` to `text`, which has this revision. Returns the comments
whose words are back. -/
private def take (places : Whereabouts) (discussions : Discussions) (doc : DocId) (op : Op) (before : Thunk Text)
    (text : Text) (revision : Revision) : Whereabouts × Array CommentId :=
  let replacements := op.replacements
  let (places, left) := match places.files[doc]? with
    | none => (places, ∅)
    | some file =>
      let marks := file.marks.map fun (comment, mark) => (comment, mark.follow replacements)
      let (lost, left) := (file.marks.zip marks).foldl (init := (places.lost, (∅ : Std.HashSet CommentId)))
        fun (lost, left) ((comment, old), _, new) =>
          if new.isGone && !old.isGone then (lost.insert comment (.of before.get old.span), left.insert comment) else (lost, left)
      let (joining, later) := file.later.partition (·.1 ≤ revision)
      ({ files := places.files.insert doc { revision, marks := marks ++ joining.map (·.2), later }, lost }, left)
  seek places discussions { doc, text, replacements } left revision

/-- Takes in the last edit of a file. Returns the comments whose words are back. -/
def edit (places : Whereabouts) (discussions : Discussions) (doc : DocId) (document : Document) :
    Whereabouts × Array CommentId :=
  match document.log.back? with
  | none => (places, #[])
  | some { op, .. } =>
    let before := Thunk.mk fun _ => (document.textAt (document.revision - 1)).getD default
    places.take discussions doc op before document.text document.revision

/-- Takes in all edits of a file since the revision that its comments are known at. The log has to have them. -/
def catchUp (places : Whereabouts) (discussions : Discussions) (doc : DocId) (document : Document) :
    Whereabouts × Array CommentId :=
  match places.files[doc]? with
  | none => (places, #[])
  | some { revision, .. } =>
    let start := (document.textAt revision).getD default
    let (places, back, _, _) := (document.since revision).foldl (init := (places, #[], start, revision))
      fun (places, back, before, revision) { op, .. } =>
        let text := (op.apply before).getD before
        let (places, more) := places.take discussions doc op (.pure before) text (revision + 1)
        (places, back ++ more, text, revision + 1)
    (places, back)

end Whereabouts

end Collab
