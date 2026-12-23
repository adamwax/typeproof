import Collab.Client

/-! What clients know of comments: what people say, and where it belongs in their own copy of a file. -/

namespace Collab

/-- What a comment is once `user` has done something with it, or `none` if that deletes it. Doing the same thing twice is like
doing it once. -/
def Comment.after (comment : Comment) (id : DeedId) (user : UserId) (time : Time) : Deed → Option Comment
  | .start .. => some comment
  | .answer text =>
    if comment.remarks.any (·.id == id) then some comment
    -- Whoever answers has not seen that it is done, or does not think so.
    else some { comment with remarks := comment.remarks ++ [{ id, author := user, time, text }], done := none }
  | .revise remark text => some { comment with remarks := comment.remarks.map fun old =>
      if old.id == remark then { old with text, revised := some time } else old }
  | .withdraw remark =>
    if comment.remarks.head?.any (·.id == remark) then none
    else some { comment with remarks := comment.remarks.filter (·.id != remark) }
  | .settle isDone => some { comment with done := if isDone then some (user, time) else none }

/-- Where the comments of a file are for one client. -/
structure ClientMarks where
  /-- In the text that the server had at the client's revision. -/
  known : Array (CommentId × Mark) := #[]
  /-- In the client's own text, which has its unconfirmed edits too. -/
  shown : Array (CommentId × Mark) := #[]
deriving Repr, BEq, Inhabited

namespace ClientMarks

/-- Takes marks along with an edit. -/
def follow (marks : Array (CommentId × Mark)) (op : Op) : Array (CommentId × Mark) :=
  let replacements := op.replacements
  if replacements.isEmpty then marks else marks.map fun (id, mark) => (id, mark.follow replacements)

/-- What is known, and what follows from it once the edits are made that the server has not confirmed. -/
def of (known : Array (CommentId × Mark)) (pending : Pending) : ClientMarks where
  known
  shown := pending.foldl (fun marks edit => follow marks edit.op) known

/-- The client has made an edit. -/
def edit (marks : ClientMarks) (op : Op) : ClientMarks :=
  { marks with shown := follow marks.shown op }

/-- The client has taken in somebody else's edit, which leaves it with these unconfirmed ones. -/
def integrate (marks : ClientMarks) (op : Op) (pending : Pending) : ClientMarks :=
  .of (follow marks.known op) pending

/-- The server has confirmed the edit that was `sent`, which leaves the client with these unconfirmed ones. -/
def acknowledge (marks : ClientMarks) (sent : Op) (pending : Pending) : ClientMarks :=
  .of (follow marks.known sent) pending

/-- The server has said where some comments are. -/
def learn (marks : ClientMarks) (news : Marks) (pending : Pending) : ClientMarks :=
  .of (marks.known.filter (fun (id, _) => !news.any (·.1 == id)) ++ news.toArray) pending

/-- Keeps only some comments. -/
def filter (marks : ClientMarks) (keeps : CommentId → Bool) : ClientMarks where
  known := marks.known.filter (keeps ·.1)
  shown := marks.shown.filter (keeps ·.1)

end ClientMarks

end Collab
