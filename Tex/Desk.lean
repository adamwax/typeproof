import Std.Sync.Mutex
import Tex.Orders

/-!
# Where orders wait

A process that stays has a thread that only reads its orders. So they arrive while it works, and it can look at any time whether
something else is more urgent.
-/

namespace Tex

/-- An order with the text that came with it. -/
structure Message where
  order : Order
  bytes : ByteArray := .empty

/-- The orders that nobody has carried out yet, the first one in front. -/
structure Desk where
  private waiting : Std.Mutex (List Message)
  private arrived : Std.Condvar

namespace Desk

def new : BaseIO Desk := return { waiting := ← Std.Mutex.new [], arrived := ← Std.Condvar.new }

/-- Reads so many bytes, or less if the stream ends. -/
private partial def readAll (stream : IO.FS.Stream) (size : Nat) (read : ByteArray := .empty) : IO ByteArray := do
  let more ← stream.read (size - read.size).toUSize
  let read := read ++ more
  if more.isEmpty || size ≤ read.size then return read else readAll stream size read

/-- Takes orders from a stream. When that ends, the process does, too. -/
partial def receive (desk : Desk) (stream : IO.FS.Stream) : IO Unit := do
  let line ← stream.getLine
  if line.isEmpty then IO.Process.forceExit 0
  if let some order := Order.ofLine? (line.dropSuffix "\n").copy then
    let bytes ← if let .text _ size := order then readAll stream size else pure .empty
    desk.waiting.atomically <| modify (· ++ [{ order, bytes }])
    desk.arrived.notifyOne
  desk.receive stream

/-- Leaves out every order that a newer one has taken the place of, and returns the numbers of these. -/
private def sift : List Message → List Message × List Nat
  | [] => ([], [])
  | message :: later =>
    let (kept, old) := sift later
    let isOld := match message.order with
      | .page .. => later.any (·.order matches .page ..)
      | .finish .. => later.any (·.order matches .finish ..)
      | _ => false
    match message.order, isOld with
    | .page id _, true | .finish id _, true => (kept, id :: old)
    | _, _ => (message :: kept, old)

/-- The next order. It stays there until `remove`. `drop` hears the numbers of those that a newer one has taken the place of. -/
def next? (desk : Desk) (drop : Nat → BaseIO Unit) : BaseIO (Option Message) := do
  let (kept, old) ← desk.waiting.atomically <| modifyGet fun waiting => let (kept, old) := sift waiting; ((kept, old), kept)
  old.forM drop
  return kept.head?

/-- Takes the first order away. -/
def remove (desk : Desk) : BaseIO Unit := desk.waiting.atomically <| modify List.tail

/-- Waits until there is an order. -/
def wait (desk : Desk) : BaseIO Unit := desk.waiting.atomicallyOnce desk.arrived (return !(← get).isEmpty) (return)

end Desk

end Tex
