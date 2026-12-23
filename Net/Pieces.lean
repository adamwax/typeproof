namespace Net

/--
Bytes that arrive a few at a time. Adding to one long `ByteArray` would copy all of it for each piece,
since Lean copies what another thread could reach, and between two pieces a connection may change threads.
-/
structure Pieces where
  /-- The latest is first. The others have at least `Pieces.enough` bytes, so there are never many. -/
  private latest : List ByteArray := []
  size : Nat := 0

namespace Pieces

private def enough : Nat := 65536

def push (pieces : Pieces) (piece : ByteArray) : Pieces where
  latest := match pieces.latest with
    | last :: before =>
      if last.size < enough then (last ++ piece) :: before else piece :: last :: before
    | [] => [piece]
  size := pieces.size + piece.size

/-- How the bytes begin. That is all of them if they are few. -/
def start (pieces : Pieces) : ByteArray :=
  pieces.latest.getLast?.getD .empty

/-- All of `start`, and then all pieces in the order they came. -/
def after (pieces : Pieces) (start : ByteArray) : ByteArray :=
  pieces.latest.foldr (fun piece all => all ++ piece) start

theorem after_push (pieces : Pieces) (piece start : ByteArray) :
    (pieces.push piece).after start = pieces.after start ++ piece := by
  obtain ⟨latest, size⟩ := pieces
  cases latest with
  | nil => rfl
  | cons last before =>
    simp only [push, after]
    split
    · simp [ByteArray.append_assoc]
    · rfl

end Pieces

end Net
