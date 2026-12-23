import Collab.Index
import Collab.Role
import Collab.Span

namespace Collab

abbrev Revision := Nat
abbrev UserId := String
abbrev ProjectId := String
abbrev DocId := String

/-- One open editor. A client keeps its session when it reconnects. -/
abbrev SessionId := String

/-- Milliseconds since the Unix epoch. -/
abbrev Time := Nat

/-- The name of a dictionary, such as `de_DE`. -/
abbrev Language := String

inductive NodeKind where
  | file
  | folder
deriving Repr, DecidableEq, Inhabited

/-- A file or folder. `parent` is `none` at the top of the project. -/
structure Node where
  parent : Option DocId
  name : String
  kind : NodeKind
deriving Repr, DecidableEq, Inhabited

inductive TreeChange where
  | create (id : DocId) (node : Node)
  | rename (id : DocId) (name : String)
  | move (id : DocId) (parent : Option DocId)
  | delete (id : DocId)
  /-- The new file `other` takes the place of a file, which is gone then. As this is one change, a file is always there. -/
  | replace (id other : DocId)
deriving Repr, DecidableEq, Inhabited

/-- A revision worth listing in the history: the last of some edits that followed each other closely. -/
structure Version where
  revision : Revision
  /-- Who made these edits, in the order in which they first did. -/
  authors : List UserId
  time : Time
deriving Repr, DecidableEq, Inhabited

/-- What other programs make of a document for LaTeX. -/
inductive Product where
  | bibliography
  | index
  | glossary
  | nomenclature
  /-- What it has to know of other documents that it refers to. -/
  | labels
deriving Repr, BEq, DecidableEq, Inhabited

/-- How far a compile is. LaTeX goes through a document until every reference in it is right. -/
structure Progress where
  /-- How often it has started on the document. -/
  pass : Nat
  /-- How many pages are done since then. -/
  pages : Nat
  /-- How many the pass before had, if there was one. -/
  whole : Option Nat
  /-- What is being made for the next pass, if this one is over. -/
  making : Option Product
deriving Repr, BEq, DecidableEq, Inhabited

/-- Names something that somebody suggests to change in a file. Its author makes the name up, so it counts only together with
them. -/
structure SuggestionId where
  author : UserId
  name : String
deriving Repr, DecidableEq, Hashable, Inhabited

/-- Something that somebody suggests to change in a file. Everything there that carries the same `id` belongs to it. -/
structure Suggestion where
  id : SuggestionId
  /-- When its author last changed it. -/
  time : Time
deriving Repr, BEq, DecidableEq, Inhabited

/-- A part of a file, with what people suggest about it. -/
inductive Part where
  /-- Characters of the text. If they are only there because somebody suggests to add them, `added` says so. -/
  | here (count : Nat) (added : Option Suggestion)
  /-- Words that somebody suggests to delete. They are not in the text any more, but beside it. If they were only there because
  somebody suggested to add them, `added` says so. -/
  | struck (words : String) (suggestion : Suggestion) (added : Option Suggestion)
deriving Repr, BEq, DecidableEq, Inhabited

/-- What people suggest to change in a file, read from its start. Nobody suggests anything about the text after the last part. -/
abbrev Review := List Part

/-- How somebody means an edit. If it takes back an earlier one, `brings` has what people suggested then about all that it inserts, and
what was struck out at each place that it changes. `Review.taken` finds that. -/
inductive Manner where
  /-- It changes the text for good. -/
  | edit (brings : Review)
  /-- It only suggests what it changes. That is one suggestion with this name, or one for each place if they `areApart`. What
  somebody does at one place that touches an earlier suggestion of theirs becomes a part of that, unless `brings` starts with
  `Review.apart`. -/
  | suggest (name : String) (areApart : Bool) (brings : Review)
deriving Repr, BEq, DecidableEq

instance : Inhabited Manner := ⟨.edit []⟩

/-- Whether an edit changes nothing for good. -/
def Manner.onlySuggests : Manner → Bool
  | .suggest .. => true
  | .edit _ => false

/-- An edit as somebody makes it. -/
structure Submission where
  op : Op
  manner : Manner := default
deriving Repr, BEq, DecidableEq, Inhabited

/-- How many parts it can add to a review at most. -/
def Submission.parts (edit : Submission) : Nat :=
  let brought := match edit.manner with | .edit brings | .suggest _ _ brings => brings.length
  2 * edit.op.length + brought

/-- The most characters that a text can have for people to edit it. -/
def longestText : Nat := 4 * 1024 * 1024

def tooLong : String := s!"A file can have at most {longestText} characters."

/-- What the log of a compile says if the server had no room for a PDF. The document has nothing to do with that. -/
def noRoom : String := "The server's disk is full, so there is no new PDF."

/-- The most bytes that a message from a client can have. An edit that leaves no text longer than that needs up to five for each
character. -/
def largestMessage : Nat := 8 * longestText

/-- What an edit does to the things that people suggest. -/
inductive Effect where
  | made (manner : Manner)
  /-- Whoever made it does not know what is struck out. That stays beside the text, wherever it is. -/
  | merged
  /-- It does nothing to the text, which has what these suggest already. -/
  | accepted (which : List SuggestionId)
  /-- It takes back what these suggest. -/
  | rejected (which : List SuggestionId)
  /-- It takes back that somebody has accepted or rejected something. From then on, people suggest this. -/
  | reopened (review : Review)
  /-- It brings back an earlier revision, at which people suggested this. -/
  | restored (review : Review)
deriving Repr, BEq, DecidableEq

instance : Inhabited Effect := ⟨.made default⟩

/-- Whether it only decides about what people suggest. -/
def Effect.isDecision : Effect → Bool
  | .accepted _ | .rejected _ | .reopened _ => true
  | .made _ | .merged | .restored _ => false

/-- What there is to know about an edit besides what it does to the text. -/
structure Stamp where
  author : UserId
  time : Time
  effect : Effect := default
deriving Repr, BEq, DecidableEq, Inhabited

/-- Names a comment. Whoever starts it makes the name up, and so it can be sent twice without meaning two of them. -/
abbrev CommentId := String

/-- Names something that someone does with a comment, in the same way. -/
abbrev DeedId := String

/-- Something that someone said in a comment. -/
structure Remark where
  /-- What it was said with. -/
  id : DeedId
  author : UserId
  time : Time
  text : String
  /-- When the author last put something else in its place. -/
  revised : Option Time := none
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- What people say about some words of a file. -/
structure Comment where
  doc : DocId
  /-- The words as they were when someone started it. -/
  words : String
  /-- The first one starts it. The others answer. -/
  remarks : List Remark
  /-- Who said that it is done, and when. -/
  done : Option (UserId × Time) := none
deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- How many characters someone can say at once, and how many can be commented on. -/
def Comment.longest : Nat := 10000

/-- What someone does with a comment. -/
inductive Deed where
  /-- Starts it, about the words that are at `span` in a file at a revision. -/
  | start (doc : DocId) (revision : Revision) (span : Span) (text : String)
  | answer (text : String)
  /-- Puts something else in place of what the person said. -/
  | revise (remark : DeedId) (text : String)
  /-- Takes back what the person said. The first remark takes the comment along. -/
  | withdraw (remark : DeedId)
  /-- Says that it is done, or that it is not after all. -/
  | settle (isDone : Bool)
deriving Repr, BEq, DecidableEq, Inhabited

/-- Where comments are in a file. -/
abbrev Marks := List (CommentId × Mark)

inductive ClientMessage where
  | join (project : ProjectId)
  | openDoc (doc : DocId)
  | submit (doc : DocId) (base : Revision) (edit : Submission)
  /-- Tells where this person is: the file on screen, if there is one, and at which position of a revision the caret is, unless the server
  lacks edits that this counts. -/
  | place (doc : Option DocId) (caret : Option (Revision × Nat))
  /-- `utcOffset` is how many minutes the clock of whoever asks is ahead of UTC, because LaTeX can print the date.
  Without it, the clock of the server counts. -/
  | compile (root : DocId) (utcOffset : Option Int)
  | changeTree (change : TreeChange)
  | readHistory (doc : DocId)
  | readRevision (doc : DocId) (revision : Revision)
  | restore (doc : DocId) (revision : Revision)
  /-- Reopens a file after a lost connection. `fingerprint` is the one of the text that the server had at `revision`, and `sent` is the edit
  that was never acknowledged. If the server had another text there, it answers with `differs`. -/
  | resume (session : SessionId) (doc : DocId) (revision : Revision) (fingerprint : UInt64) (sent : Option Submission)
  /-- Chooses the main file, which is the one that everyone compiles. -/
  | setRoot (doc : DocId)
  /-- Asks for a `pong`, to find out whether the connection still works. -/
  | ping
  /-- Asks for an `index` of the files that are not at the revisions in `known`. -/
  | readIndex (known : List (DocId × Revision))
  /-- Takes back every `compile`. One that others wait for goes on. -/
  | stop
  /-- Asks what has changed in a file since a revision. -/
  | readChanges (doc : DocId) (since : Revision)
  /-- Asks for a PDF of this main file as `compile` does, but one that is up to date will do. From then on, the server
  compiles by itself whenever something has changed that the document reads. `none` puts an end to that. -/
  | follow (root : Option DocId) (utcOffset : Option Int)
  /-- Asks which of these words are wrong. They may have hyphens and apostrophes in them. -/
  | checkWords (language : Language) (words : List String)
  /-- Asks what someone may have meant by a word that is wrong. -/
  | suggestWords (language : Language) (word : String)
  /-- Adds a word to those that the project has learned, or takes it out again. -/
  | learnWord (word : String) (isLearned : Bool)
  /-- Does something with a comment. -/
  | comment (id : DeedId) (comment : CommentId) (deed : Deed)
  /-- Accepts what these suggest in a file. -/
  | accept (doc : DocId) (which : List SuggestionId)
  /-- Takes what these suggest out of a file. -/
  | reject (doc : DocId) (which : List SuggestionId)
  /-- Takes back that somebody has accepted or rejected something with the edit that made this revision. -/
  | reopen (doc : DocId) (revision : Revision)
deriving Repr, BEq, DecidableEq, Inhabited

/-- The file that a message brings an edit for. -/
def ClientMessage.edited? : ClientMessage → Option DocId
  | .submit doc _ _ | .resume _ doc _ _ (some _) => some doc
  | _ => none

/-- The file whose text a message wants to change, or say something about. Whoever sends it has to have that file open. -/
def ClientMessage.touched? : ClientMessage → Option DocId
  | .submit doc .. | .restore doc _ | .accept doc _ | .reject doc _ | .reopen doc _ | .comment _ _ (.start doc ..) => some doc
  | _ => none

inductive ServerMessage where
  | joined (user : UserId) (docs : List (DocId × String))
  /-- The whole file, with what people suggest in it. Whoever may not comment does not hear of that. -/
  | snapshot (doc : DocId) (revision : Revision) (text : String) (review : Review)
  /-- The edit that this client has sent is a part of the file now, by this author from this time. -/
  | accepted (doc : DocId) (revision : Revision) (author : UserId) (time : Time)
  /-- Somebody else's edit. Whoever may not comment hears only what it does to the text. -/
  | remote (doc : DocId) (revision : Revision) (op : Op) (stamp : Stamp)
  /-- Where the caret of somebody else is, for whoever has this file open. Comes for everyone who is in it right before a `snapshot`, and
  after the edits that answer `resume`. Later it comes when a caret goes where no edit takes it, as `Presence.follow` says. -/
  | cursor (doc : DocId) (user : UserId) (position : Nat)
  | compiled (succeeded : Bool) (log : String) (pdfPath : Option String)
  | failed (reason : String)
  | tree (nodes : List (DocId × Node))
  | treeChanged (author : UserId) (change : TreeChange)
  | history (doc : DocId) (versions : List Version)
  | revisionText (doc : DocId) (revision : Revision) (text : String)
  | session (session : SessionId)
  /-- The main file that someone chose. It comes after `tree`, unless nobody has chosen one. -/
  | root (doc : DocId)
  /-- The package of TeX Live that a compile waits for while it is installed, or `none` once the compile goes on or is over. -/
  | installing (package : Option String)
  /-- Answers a `ping` at once. -/
  | pong
  /-- The page comes from another build of the client and has to be loaded again. The server reads nothing from it,
  because messages may have changed since. -/
  | outdated
  /-- Where the commands can be read that the document had when it was last compiled. Comes on joining, and when they have
  changed. -/
  | commands (address : String)
  /-- Answers `readIndex` with what each of these files has. -/
  | index (files : List (DocId × Revision × FileIndex))
  /-- Comes now and then during a compile that takes more than a moment. -/
  | progress (progress : Progress)
  /-- Answers `compile`, `stop`, and `follow` with a file, before anything else that comes of them. Whatever was said about
  compiles until then belongs to an earlier one. -/
  | heard
  /-- Answers `readChanges` with all edits since that revision as one. They lead to the text as whoever has the file open
  knows it when this arrives, apart from their own edits that are still on the way. -/
  | changes (doc : DocId) (since : Revision) (op : Op)
  /-- The PDF that a compile has made so far. A draft lacks numbers and references that the next pass fills in, so it is no
  substitute for a PDF that has them. What the compile has found comes later, as `compiled`. -/
  | pages (pdfPath : String) (isDraft : Bool)
  /-- A compile starts that this client has not asked for, but `follow`s. What it finds is about the text as it is now. -/
  | compiling
  /-- The project has another name now. -/
  | renamed (name : String)
  /-- Answers `checkWords` with the same words, and with those of them that are not in the dictionary. That says nothing about
  what the project has learned. In a language without a dictionary, no word is wrong. -/
  | misspelled (language : Language) (words wrong : List String)
  /-- Answers `suggestWords`, with the best suggestion first. -/
  | suggestions (language : Language) (word : String) (suggestions : List String)
  /-- All words that the project has learned, in any language. Comes on joining, after `tree`, and when they have changed. -/
  | learnedWords (words : List String)
  /-- A page as it is with the latest text. It takes the place of the page with this number in the PDF at `pdfPath` until there
  is a whole one again. That is the last PDF that `pages` or `compiled` has told of, or the next one that they will. The page can leave
  out data that the PDF at `sourcePath` has as well, which may be one that nobody has been told of. -/
  | page (pdfPath : String) (number : Nat) (pagePath sourcePath : String)
  /-- What people say, each comment as it is now or `none` if somebody has deleted it. Comes when that changes, and on joining
  with all of them, unless nobody has ever said anything. This and `marks` are only for those who may comment. -/
  | comments (areAll : Bool) (comments : List (CommentId × Option Comment))
  /-- Where these comments of a file are at a revision. Comes for all of them after someone has opened the file, unless nobody has ever
  said anything, and later for those that are at a place where no edit has taken them. Edits take the others along, as `Mark.follow`
  says. It also ends the answer to a `resume`, even if there are none, so that whoever resumes knows that this was everything. -/
  | marks (doc : DocId) (revision : Revision) (marks : Marks)
  /-- Answers `comment`, after the comment as it is then. If the server did not do it, there is a reason. -/
  | settled (id : DeedId) (refusal : Option String)
  /-- What this person may do in the project. Comes on joining, before `tree`, and when somebody has changed it. -/
  | role (role : Role)
  /-- The server does not take the edit of this file that the client has sent. A `snapshot` of the file comes right after
  this, unless the file is gone. -/
  | refused (doc : DocId) (reason : String)
  /-- The server cannot save something right now, because its disk is full, say. The client has to send it again after a while:
  its edit of this file, or if there is none, what it has said. -/
  | postponed (doc : Option DocId)
  /-- Everyone who is here, in the order in which they have come, and the file on their screen. Whoever has several windows is where they
  have last done something. Comes on joining, and when that changes. -/
  | people (people : List (UserId × Option DocId))
  /-- Somebody has come into the project or left it, or may do something else there now. -/
  | membersChanged
  /-- The colour of each member of the project. Comes on joining, before anything that shows one, and when somebody becomes a member or
  is none any more. -/
  | colours (colours : List (UserId × Nat))
  /-- The client does not have this file open as the server has it. Usually somebody has brought back a backup, so that the server does not
  have the text any more that the client has seen. Whatever the client has said about the file was meant for that text, and counts for
  nothing until the client opens the file again. -/
  | differs (doc : DocId)
deriving Repr, BEq, DecidableEq, Inhabited

/-- What whoever may not comment hears of something: nothing that people suggest. -/
def ServerMessage.withoutSuggestions : ServerMessage → ServerMessage
  | .snapshot doc revision text _ => .snapshot doc revision text []
  | .remote doc revision op { author, time, .. } => .remote doc revision op { author, time }
  | message => message

end Collab
