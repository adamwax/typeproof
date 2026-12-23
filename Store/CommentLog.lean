import Collab.Codec
import Collab.Discussion
import Store.Journal

/-!
What people say about the text of a project, on the disk.

`comments.log` has everything that anyone has done with a comment. Where the comments are by now follows from that and from the
edits of the files. `marks` keeps it, so that nobody has to read all edits again.
-/

namespace Collab.Codec

instance : Codec Excerpt where
  bytes excerpt := bytes (excerpt.before, excerpt.words, excerpt.after, excerpt.rival)
  read input position :=
    (read input position).map fun ((before, words, after, rival), position) => ({ before, words, after, rival }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

instance : Codec DeedEntry where
  bytes entry := bytes (entry.id, entry.comment, entry.user, entry.time, entry.deed, entry.about)
  read input position :=
    (read input position).map fun ((id, comment, user, time, deed, about), position) =>
      ({ id, comment, user, time, deed, about }, position)
  read_bytes value before after := by simp only [read_bytes, Option.map_some]

end Collab.Codec

namespace Store

open System (FilePath)
open Collab

abbrev CommentLog := Journal Discussions DeedEntry

namespace CommentLog

def openAt (path : FilePath) : IO CommentLog :=
  Journal.openAt path ∅ Discussions.step

/-- Reads where the comments are. If that cannot be read, it follows from the edits. -/
def readMarks (path : FilePath) (discussions : Discussions) : IO Whereabouts := do
  let saved ← if ← path.pathExists then decode <$> IO.FS.readBinFile path else pure none
  return .load discussions (saved.getD [])

def writeMarks (path : FilePath) (places : Whereabouts) : IO Unit :=
  Disk.replace path (encode places.saved)

end CommentLog

end Store
