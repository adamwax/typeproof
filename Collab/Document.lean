import Collab.Draft

namespace Collab

/-- Who made an edit, and when. -/
structure Origin where
  author : UserId
  session : SessionId
  time : Time
deriving Repr, DecidableEq, Inhabited

/-- An accepted edit. It applies to the file as it was at the revision before it. -/
structure Entry where
  origin : Origin
  op : Op
  effect : Effect := default
deriving Repr, DecidableEq, Inhabited

namespace Entry

def stamp (entry : Entry) : Stamp where
  author := entry.origin.author
  time := entry.origin.time
  effect := entry.effect

/-- Whether this is an upload, a push or a restore. Those come from no session, as decisions about suggestions do. -/
def isWhole (entry : Entry) : Bool := entry.origin.session = "" && !entry.effect.isDecision

/-- Whether this only decides about suggestions that the text has already. -/
def isSilent (entry : Entry) : Bool := entry.effect.isDecision && entry.op.isNothing

/-- How the client with this session hears about the edit that made `revision`. -/
def announce (entry : Entry) (id : DocId) (revision : Revision) (session : SessionId) : ServerMessage :=
  if entry.origin.session = session then .accepted id revision entry.origin.author entry.origin.time
  else .remote id revision entry.op entry.stamp

end Entry

def replay (draft : Draft) : List Entry → Option Draft
  | [] => some draft
  | entry :: entries => (draft.follow entry.op entry.stamp).bind (replay · entries)

theorem replay_append (draft : Draft) (before after : List Entry) :
    replay draft (before ++ after) = (replay draft before).bind (replay · after) := by
  induction before generalizing draft with
  | nil => simp [replay]
  | cons entry before ih => simp only [List.cons_append, replay, ih, Option.bind_assoc]

/--
The server's copy of one file: what it was at revision `start`, the edits accepted since, and what
they lead to. Checkpoints hold the file at every `interval`-th revision after `start`, so reading an
old one replays few edits. Ropes share structure, so checkpoints cost little memory.
-/
structure Document where
  start : Revision
  base : Draft
  log : Array Entry
  /-- The file as it is now. -/
  draft : Draft
  interval : Nat
  checkpoints : Array Draft
  interval_pos : 0 < interval
  size_checkpoints : checkpoints.size = log.size / interval + 1
  checkpoint_eq (index : Nat) (bound : index < checkpoints.size) :
    replay base (log.toList.take (index * interval)) = some checkpoints[index]
  draft_eq : replay base log.toList = some draft

namespace Document

def text (doc : Document) : Text := doc.draft.text

/-- The number of edits accepted over the life of the file. -/
def revision (doc : Document) : Revision :=
  doc.start + doc.log.size

def ofDraft (draft : Draft) (start : Revision := 0) : Document where
  start
  base := draft
  log := #[]
  draft
  interval := 64
  checkpoints := #[draft]
  interval_pos := by decide
  size_checkpoints := by simp
  checkpoint_eq index bound := by
    obtain rfl : index = 0 := by simpa using bound
    simp [replay]
  draft_eq := rfl

def ofText (text : Text) (start : Revision := 0) : Document := ofDraft { text } start

instance : Inhabited Document := ⟨ofText default⟩

/--
Records an edit that turns the file into `draft`. The log is not read any more once the edit is
pushed onto it, or each edit would copy the whole log.
-/
def record (doc : Document) (entry : Entry) (draft : Draft) (applied : doc.draft.follow entry.op entry.stamp = some draft) :
    Document :=
  let checkpoints :=
    if (doc.log.size + 1) % doc.interval = 0 then doc.checkpoints.push draft else doc.checkpoints
  { doc with
    log := doc.log.push entry
    draft
    checkpoints
    size_checkpoints := by
      have size := doc.size_checkpoints
      have := Nat.succ_div (a := doc.log.size) (b := doc.interval)
      simp only [Nat.dvd_iff_mod_eq_zero] at this
      simp only [checkpoints]
      split <;> simp_all
    checkpoint_eq index bound := by
      have size := doc.size_checkpoints
      have old (h : index < doc.checkpoints.size) :
          replay doc.base ((doc.log.push entry).toList.take (index * doc.interval)) =
            some doc.checkpoints[index] := by
        have : index * doc.interval ≤ doc.log.size :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self _ _)
        rw [Array.toList_push, List.take_append_of_le_length (by simpa using this)]
        exact doc.checkpoint_eq index h
      simp only [checkpoints] at bound ⊢
      split at bound
      · rename_i full
        by_cases h : index < doc.checkpoints.size
        · simp only [full, ↓reduceIte, Array.getElem_push_lt h, old h]
        · have last : index = doc.checkpoints.size := by simp at bound; omega
          subst last
          have : doc.checkpoints.size * doc.interval = doc.log.size + 1 := by
            have := Nat.succ_div (a := doc.log.size) (b := doc.interval)
            rw [ite_eq_left (Nat.dvd_of_mod_eq_zero full)] at this
            rw [size, ← this]
            exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero full)
          rw [this, List.take_of_length_le (by simp)]
          simp [full, replay_append, doc.draft_eq, replay, applied]
      · rename_i partway
        simp only [partway, ↓reduceIte, old bound]
    draft_eq := by
      simp [replay_append, doc.draft_eq, replay, applied] }

/-- Adds an edit of the current text. Fails when the edit reaches past the end. -/
def accept (doc : Document) (entry : Entry) : Option Document :=
  match applied : doc.draft.follow entry.op entry.stamp with
  | some draft => some (doc.record entry draft applied)
  | none => none

/-- Rebuilds a document from storage. Fails when an edit does not apply. -/
def load (base : Draft) (log : Array Entry) (start : Revision := 0) : Option Document :=
  log.foldlM accept (ofDraft base start)

/-- The edits accepted after a revision, oldest first. -/
def since (doc : Document) (revision : Revision) : List Entry :=
  (doc.log.extract (revision - doc.start)).toList

/-- Moves an edit past edits that were accepted before it arrived. -/
def rebase (op : Op) : List Entry → Op
  | [] => op
  | entry :: entries => rebase (entry.op.transform op).2 entries

/--
Accepts an edit that a client made at revision `base`. The entry holds the edit as it applies to the
current text. There is no entry, and the document stays as it is, when `base` is not in the log or
the edit reaches past the end.
-/
def submit (doc : Document) (origin : Origin) (base : Revision) (op : Op) (effect : Effect := default) :
    Document × Option Entry :=
  if doc.start ≤ base ∧ base ≤ doc.revision then
    let entry : Entry := { origin, op := rebase op (doc.since base), effect }
    match applied : doc.draft.follow entry.op entry.stamp with
    | some draft => (doc.record entry draft applied, some entry)
    | none => (doc, none)
  else (doc, none)

theorem checkpoint_bound (doc : Document) {offset : Nat} (bound : offset ≤ doc.log.size) :
    offset / doc.interval < doc.checkpoints.size := by
  rw [doc.size_checkpoints]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right bound)

/-- The file as it was at an earlier revision. -/
def draftAt (doc : Document) (revision : Revision) : Option Draft :=
  if inside : doc.start ≤ revision ∧ revision ≤ doc.revision then
    let offset := revision - doc.start
    let index := offset / doc.interval
    have : index < doc.checkpoints.size := doc.checkpoint_bound (Nat.sub_le_of_le_add (by
      rw [Nat.add_comm]; exact inside.2))
    replay doc.checkpoints[index] (doc.log.extract (index * doc.interval) offset).toList
  else none

def textAt (doc : Document) (revision : Revision) : Option Text :=
  (doc.draftAt revision).map (·.text)

/--
The same document without its oldest edits. At least `kept` of them stay, for the clients that have not heard of all
edits yet.
-/
def forget (doc : Document) (kept : Nat) : Document :=
  let index := (doc.log.size - kept) / doc.interval
  let gone := index * doc.interval
  have bound : index < doc.checkpoints.size := doc.checkpoint_bound (Nat.sub_le ..)
  have after (more : Nat) : replay doc.base (doc.log.toList.take (gone + more)) =
      replay doc.checkpoints[index] ((doc.log.extract gone).toList.take more) := by
    rw [List.take_add, replay_append, doc.checkpoint_eq index bound, Array.toList_extract, List.extract_eq_take_drop,
      List.take_of_length_le (i := doc.log.size - gone) (by simp)]
    rfl
  { doc with
    start := doc.start + gone
    base := doc.checkpoints[index]
    log := doc.log.extract gone
    checkpoints := doc.checkpoints.extract index
    size_checkpoints := by
      have := doc.size_checkpoints
      simp only [Array.size_extract, Nat.min_self, gone, Nat.sub_mul_div, Nat.mul_comm index]
      omega
    checkpoint_eq := fun step inside => by
      have inside : index + step < doc.checkpoints.size := by simp at inside; omega
      rw [← after, ← Nat.add_mul, doc.checkpoint_eq _ inside]
      simp
    draft_eq := by
      have := after doc.log.size
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
      rw [← this, doc.draft_eq] }

/-- What a client has to hear stays the same, unless it is more than `kept` edits behind. -/
theorem forget_since (doc : Document) (kept : Nat) {base : Revision} (known : doc.start ≤ base)
    (recent : doc.revision ≤ base + kept) :
    (doc.forget kept).start ≤ base ∧ (doc.forget kept).revision = doc.revision ∧
      (doc.forget kept).since base = doc.since base := by
  let gone := (doc.log.size - kept) / doc.interval * doc.interval
  have small : gone ≤ doc.log.size - kept := Nat.div_mul_le_self ..
  have all : gone ≤ doc.log.size := Nat.le_trans small (Nat.sub_le ..)
  have within (start size base : Nat) (known : start ≤ base) (recent : start + size ≤ base + kept)
      (small : gone ≤ size - kept) : start + gone ≤ base ∧ gone + (base - (start + gone)) = base - start := by omega
  obtain ⟨le, sum⟩ := within _ _ _ known recent small
  refine ⟨le, ?_, ?_⟩
  · show doc.start + gone + (doc.log.extract gone).size = doc.start + doc.log.size
    rw [Array.size_extract, Nat.min_self, Nat.add_assoc, Nat.add_sub_cancel' all]
  · show ((doc.log.extract gone).extract (base - (doc.start + gone))).toList = (doc.log.extract (base - doc.start)).toList
    simp [Array.extract_extract, sum, Nat.add_sub_cancel' all]

/-- The edits with indices in `[first, last)` as one edit. -/
def combine (log : Array Entry) (first last : Nat) : Op :=
  if last ≤ first then []
  else if last = first + 1 then (log[first]?.map (·.op)).getD []
  else
    let middle := (first + last) / 2
    (combine log first middle).compose (combine log middle last)
termination_by last - first

/-- All edits since a revision as one. -/
def changes (doc : Document) (revision : Revision) : Op :=
  combine doc.log (revision - doc.start) doc.log.size

/-- Makes an edit of the file as it is now that belongs to no session. So every client, including the one that asked for it, hears
about it as someone else's edit. -/
def amend (doc : Document) (author : UserId) (time : Time) (op : Op) (effect : Effect) : Document × Option Entry :=
  doc.submit { author, session := "", time } doc.revision op effect

/--
Brings back an earlier revision, with what people suggested then, as a new edit. The edit undoes only
what changed since, so it merges with edits that clients make at the same time.
-/
def restore (doc : Document) (author : UserId) (time : Time) (revision : Revision) :
    Document × Option Entry :=
  match doc.draftAt revision with
  | some draft =>
    -- Servers from before there were suggestions can read the log of a file as long as nobody suggests anything in it.
    let effect := if doc.draft.review.isEmpty && draft.review.isEmpty then default else .restored draft.review
    doc.amend author time ((doc.changes revision).invert draft.text) effect
  | none => (doc, none)

/-- Those of some suggestions that are in the file. -/
def openOnes (doc : Document) (which : List SuggestionId) : List SuggestionId :=
  let ids := Std.HashSet.ofList doc.draft.review.ids
  which.filter ids.contains

/-- Accepts suggestions. The text has them already. -/
def acceptSuggestions (doc : Document) (author : UserId) (time : Time) (which : List SuggestionId) : Document × Option Entry :=
  match doc.openOnes which with
  | [] => (doc, none)
  | which => doc.amend author time [] (.accepted which)

/-- Takes suggestions out of the file. -/
def rejectSuggestions (doc : Document) (author : UserId) (time : Time) (which : List SuggestionId) : Document × Option Entry :=
  match doc.openOnes which with
  | [] => (doc, none)
  | which => doc.amend author time (doc.draft.reject which) (.rejected which)

/-- Takes back that somebody has accepted or rejected suggestions with the edit that made a revision. What has changed since stays. -/
def reopen (doc : Document) (author : UserId) (time : Time) (revision : Revision) : Document × Option Entry :=
  if revision ≤ doc.start then (doc, none) else
  match doc.draftAt (revision - 1), doc.draftAt revision, doc.log[revision - doc.start - 1]? with
  | some old, some decided, some { op, effect := .accepted which, .. }
  | some old, some decided, some { op, effect := .rejected which, .. } =>
    let (op, review) := doc.draft.reopen (Std.HashSet.ofList which).contains old decided op (doc.changes revision)
    doc.amend author time op (.reopened review)
  | _, _, _ => (doc, none)

/-- Edits that the history lists as one version. -/
structure Stretch where
  version : Version
  /-- When the first of them was made. -/
  start : Time
  /-- Whether this is an `Entry.isWhole`. Those stay on their own, so that there is a way back to what was uploaded and to what a
  restore replaced. -/
  isWhole : Bool

namespace Stretch

def of (entry : Entry) (revision : Revision) : Stretch where
  version := { revision, authors := [entry.origin.author], time := entry.origin.time }
  start := entry.origin.time
  isWhole := entry.isWhole

def minute : Time := 60000

/--
Whether an edit still belongs to a version. Whoever has a part in it can pause for ten minutes, and others
join in within one. It ends after half an hour even if nobody has paused, because someone who writes all
day also wants to go back to an hour ago.
-/
def takes (stretch : Stretch) (entry : Entry) : Bool :=
  let { author, time, .. } := entry.origin
  let pause := if stretch.version.authors.contains author then 10 * minute else minute
  !stretch.isWhole && !entry.isWhole && time ≤ stretch.version.time + pause && time ≤ stretch.start + 30 * minute

def add (stretch : Stretch) (entry : Entry) (revision : Revision) : Stretch :=
  let { author, time, .. } := entry.origin
  let authors := stretch.version.authors
  { stretch with
    version := { revision, time, authors := if authors.contains author then authors else authors ++ [author] } }

/-- Adds an edit to the history, newest first. -/
def push (history : List Stretch) (entry : Entry) (revision : Revision) : List Stretch :=
  match history with
  | last :: older =>
    if last.takes entry then last.add entry revision :: older else .of entry revision :: last :: older
  | [] => [.of entry revision]

end Stretch

/-- The revisions to list in the history, oldest first. -/
def versions (doc : Document) : List Version :=
  ((doc.log.zipIdx (doc.start + 1)).foldl (init := []) fun history (entry, revision) =>
    if entry.isSilent then history else Stretch.push history entry revision).reverse.map (·.version)

/-- What a client that has seen `revision` must hear to catch up. -/
def catchUp (doc : Document) (id : DocId) (session : SessionId) (revision : Revision) :
    List ServerMessage :=
  ((doc.since revision).zipIdx (revision + 1)).map fun (entry, revision) =>
    entry.announce id revision session

/-- The server's answer to a message about a file. -/
structure Reply where
  /-- For the client that sent the message, before it hears about `entry`. -/
  messages : List ServerMessage := []
  /-- The edit that was accepted, if any. Everyone who has the file open hears about it. -/
  entry : Option Entry := none
deriving Repr, Inhabited

/--
Accepts an edit unless the log has it already. A client has one edit on its way at a time, so an edit
that its session made after `base` is this one, which the client has also sent on another connection.
-/
def submitOnce (doc : Document) (origin : Origin) (base : Revision) (edit : Submission) :
    Document × Option Reply :=
  if (doc.since base).any (·.origin.session = origin.session) then (doc, some {})
  else
    let (doc, entry) := doc.submit origin base edit.op (.made edit.manner)
    (doc, entry.map fun entry => { entry := some entry })

/--
Handles a message about this file. There is no reply, and the document stays as it is, when the message
does not fit the file's history. The document always comes back, so the caller need not keep a second
reference to it, which would make each edit copy the whole log.
-/
def receive (doc : Document) (id : DocId) (origin : Origin) (message : ClientMessage) : Document × Option Reply :=
  let changed (result : Document × Option Entry) : Document × Option Reply :=
    (result.1, result.2.map fun entry => { entry := some entry })
  match message with
  | .openDoc _ =>
    let snapshot := .snapshot id doc.revision doc.text.toString doc.draft.review
    (doc, some { messages := [snapshot] })
  | .submit _ base edit => doc.submitOnce origin base edit
  | .resume session _ revision fingerprint sent =>
    if (doc.textAt revision).any (·.fingerprint = fingerprint) then
      let messages := doc.catchUp id session revision
      match sent with
      | some edit =>
        let (doc, reply) := doc.submitOnce { origin with session } revision edit
        (doc, reply.map ({ · with messages }))
      | none => (doc, some { messages })
    else (doc, none)
  | .restore _ revision => changed (doc.restore origin.author origin.time revision)
  | .accept _ which => changed (doc.acceptSuggestions origin.author origin.time which)
  | .reject _ which => changed (doc.rejectSuggestions origin.author origin.time which)
  | .reopen _ revision => changed (doc.reopen origin.author origin.time revision)
  | .readHistory _ =>
    let history := .history id doc.versions
    (doc, some { messages := [history] })
  | .readRevision _ revision =>
    let text := doc.textAt revision
    (doc, text.map fun text => { messages := [.revisionText id revision text.toString] })
  | .readChanges _ since =>
    if doc.start ≤ since ∧ since ≤ doc.revision then (doc, some { messages := [.changes id since (doc.changes since)] })
    else (doc, none)
  | _ => (doc, none)

end Document

end Collab
