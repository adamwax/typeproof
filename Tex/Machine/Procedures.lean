import Tex.Machine.Memory

/-!
# Procedures and loops

A procedure of TeX or Metafont reads and writes the cells of a `Memory`, and has an environment for everything else. Each of
the two programs has its own type of environment, which is called `ε` here.
-/

namespace Tex

/-- The token that orders effects. -/
abbrev World := ST.Internal.Void IO.RealWorld
/-- What an action that returns an `α` returns with it. -/
abbrev Result (α : Type) := ST.Out IO.RealWorld α

/-- How a procedure ends: with a value, or by `jump_out`, which abandons the whole job. -/
inductive Flow (α : Type) where
  | done (value : α)
  | halt

/--
A piece of a program whose files and settings are an `ε`. Everything that is inlined has this type, and so has a procedure
whose value is not a number. The other procedures are a `Proc`.
-/
def MachineM (ε α : Type) := (m : @& Memory) → (e : @& ε) → BaseIO (Flow α)

namespace MachineM

variable {ε α β : Type}

@[always_inline, inline] protected def pure (a : α) : MachineM ε α := fun _ _ => Pure.pure (.done a)

@[always_inline, inline] protected def bind (x : MachineM ε α) (f : α → MachineM ε β) : MachineM ε β := fun m e s =>
  match x m e s with
  | .mk (.done a) s => f a m e s
  | .mk .halt s => .mk .halt s

@[always_inline] instance : Monad (MachineM ε) where
  pure := MachineM.pure
  bind := MachineM.bind

@[always_inline] instance : MonadLift BaseIO (MachineM ε) where
  monadLift x := fun _ _ => return .done (← x)

instance : Nonempty (MachineM ε α) := ⟨fun _ _ => Pure.pure .halt⟩

end MachineM

variable {ε : Type}

/-!
## Procedures

A `MachineM` returns its value in a new object, which the caller frees at once. A `Proc` returns a number, a truth value or
nothing in 32 bits, and the caller looks at a cell to see whether the job has been abandoned.
-/

/-- A type whose values fit into 32 bits. -/
class CellValue (ρ : Type) where
  /-- The bits of a value. The compiler also generates code for types other than `ρ`, but never runs it. -/
  encode {α : Type} (same : α = ρ) (a : α) : UInt32
  decode : UInt32 → ρ

@[extern "lean_unbox"] private opaque unboxSmall {α : Type} (a : @& α) : USize
@[extern "lean_unbox_uint32"] private opaque unboxWord {α : Type} (a : @& α) : UInt32

@[always_inline, inline] private def boolBits {α : Type} (_ : α = Bool) (a : α) : UInt32 := (unboxSmall a).toUInt32
@[always_inline, inline] private def intBits {α : Type} (_ : α = Int32) (a : α) : UInt32 := unboxWord a

@[always_inline] instance : CellValue Unit := ⟨fun _ _ => 0, fun _ => ()⟩
@[always_inline] instance : CellValue Int32 := ⟨intBits, (⟨·⟩)⟩
@[always_inline] instance : CellValue Bool := ⟨boolBits, (· != 0)⟩

/-- What a procedure returned, which means nothing if the job has been abandoned. -/
structure Returned (ρ α : Type) where
  bits : UInt32
  same : α = ρ

/-- A procedure that returns a `ρ`, seen as an action that returns an `α`. -/
def Call (ε ρ α : Type) := (m : @& Memory) → (e : @& ε) → BaseIO (Returned ρ α)

/-- A procedure whose value, if it has one, fits into 32 bits. -/
abbrev Proc (ε α : Type) := Call ε α α

/-- What comes after a piece of a procedure that returns a `ρ`: the end of the procedure, or more code. -/
inductive Next (ρ α : Type) where
  | stop (same : α = ρ)
  | code (rest : α → World → Result (Returned ρ ρ))

/--
A piece of the body of a procedure. It is told what comes after it, so that every way through the body ends by returning
a value or by calling another procedure.
-/
def Body (ε ρ α : Type) := (m : @& Memory) → (e : @& ε) → Next ρ α → World → Result (Returned ρ ρ)

section

variable {ρ σ α β : Type} [CellValue ρ] [CellValue σ]

@[always_inline, inline] private def Returned.value (r : Returned σ α) : α := cast r.same.symm (CellValue.decode r.bits)

@[always_inline, inline] private def Next.run (next : Next ρ α) (a : α) (s : World) : Result (Returned ρ ρ) :=
  match next with
  | .stop same => .mk ⟨CellValue.encode same a, rfl⟩ s
  | .code rest => rest a s

@[always_inline] instance : Monad (Body ε ρ) where
  pure a := fun _ _ next s => next.run a s
  bind x f := fun m e next s => x m e (.code fun a s => f a m e next s) s

@[always_inline] instance : MonadLift (MachineM ε) (Body ε ρ) where
  monadLift x := fun m e next s =>
    match x m e s with
    | .mk (.done a) s => next.run a s
    | .mk .halt s => .mk ⟨0, rfl⟩ s

@[always_inline] instance : MonadLiftT (Call ε σ) (MachineM ε) where
  monadLift f := fun m e s =>
    match f m e s with
    | .mk r s =>
      match m.isHalted s with
      | .mk halted s => .mk (if halted then .halt else .done r.value) s

@[always_inline] instance (priority := high) : MonadLiftT (Call ε σ) (Body ε ρ) where
  monadLift f := fun m e next s =>
    match next with
    | .stop _ => match f m e s with | .mk r s => .mk ⟨r.bits, rfl⟩ s
    | .code rest =>
      match f m e s with
      | .mk r s =>
        match m.isHalted s with
        | .mk halted s => if halted then .mk ⟨0, rfl⟩ s else rest r.value s

@[always_inline, inline] def proc (x : Body ε ρ ρ) : Proc ε ρ := fun m e s => x m e (.stop rfl) s

instance : Nonempty (Proc ε α) := ⟨fun _ _ => return ⟨0, rfl⟩⟩

end

namespace MachineM

/-- `jump_out`: abandons the job; the driver then closes the files. -/
@[always_inline, inline] def jumpOut {α : Type} : MachineM ε α := fun m _ => do
  m.setHalted 1
  return .halt

/-! ## Reading and writing cells -/

@[always_inline, inline] def readGlobal (i : Fin globalCells) : MachineM ε Int32 := fun m _ =>
  return .done (← m.readGlobal i.val.toUInt32)

@[always_inline, inline] def writeGlobal (i : Fin globalCells) (v : Int32) : MachineM ε Unit := fun m _ =>
  return .done (← m.writeGlobal i.val.toUInt32 v)

@[always_inline, inline] def readCell (i : UInt32) : MachineM ε Int32 := fun m _ =>
  return .done (← m.read i)

@[always_inline, inline] def writeCell (i : UInt32) (v : Int32) : MachineM ε Unit := fun m _ =>
  return .done (← m.write i v)

end MachineM

/-! ## Loops -/

/-- The integers from `first` to `last`, for `for k := first to last do`. -/
structure UpTo where
  first : Int32
  last : Int32

/-- The integers from `first` down to `last`, for `for k := first downto last do`. -/
structure DownTo where
  first : Int32
  last : Int32

@[specialize] private def stepLoop {m : Type → Type} [Monad m] {β : Type} (step : Int32)
    (f : Int32 → β → m (ForInStep β)) : Nat → Int32 → β → m β
  | 0, _, b => pure b
  | n + 1, k, b => do
    match ← f k b with
    | .done b => pure b
    | .yield b => stepLoop step f n (k + step) b

@[always_inline] instance (priority := low) {m : Type → Type} [Monad m] : ForIn m UpTo Int32 where
  forIn r b f := if r.last < r.first then pure b else stepLoop 1 f (r.last - r.first + 1).toUInt32.toNat r.first b

@[always_inline] instance (priority := low) {m : Type → Type} [Monad m] : ForIn m DownTo Int32 where
  forIn r b f := if r.first < r.last then pure b else stepLoop (-1) f (r.first - r.last + 1).toUInt32.toNat r.first b

@[always_inline, inline] def upTo (first last : Int32) : UpTo := ⟨first, last⟩
@[always_inline, inline] def downTo (first last : Int32) : DownTo := ⟨first, last⟩

section

variable {ρ α β : Type} [CellValue ρ]

/-- Does `f` with `item i`, `item (i + 1)` and so on, as often as the first number says, and then `rest`. -/
@[specialize] private def loop (item : Nat → α) (f : α → β → Body ε ρ (ForInStep β)) (m : Memory) (e : ε)
    (rest : β → World → Result (Returned ρ ρ)) : Nat → Nat → β → World → Result (Returned ρ ρ)
  | 0, _, b, s => rest b s
  | n + 1, i, b, s => f (item i) b m e (.code fun step s =>
      match step with
      | .done b => rest b s
      | .yield b => loop item f m e rest n (i + 1) b s) s

@[specialize] private def loopList (f : α → β → Body ε ρ (ForInStep β)) (m : Memory) (e : ε)
    (rest : β → World → Result (Returned ρ ρ)) : List α → β → World → Result (Returned ρ ρ)
  | [], b, s => rest b s
  | a :: list, b, s => f a b m e (.code fun step s =>
      match step with
      | .done b => rest b s
      | .yield b => loopList f m e rest list b s) s

private instance [Inhabited World] : Nonempty (Result (Returned ρ ρ)) := ⟨.mk ⟨0, rfl⟩ default⟩

/-- Does `f` with `k`, `k + step` and so on up to `last`, and then `rest`. -/
@[specialize] private partial def count (step last : Int32) (f : Int32 → β → Body ε ρ (ForInStep β)) (m : Memory) (e : ε)
    (rest : β → World → Result (Returned ρ ρ)) (k : Int32) (b : β) : World → Result (Returned ρ ρ) := fun s =>
  f k b m e (.code fun result s =>
    match result with
    | .done b => rest b s
    | .yield b => if k == last then rest b s else count step last f m e rest (k + step) b s) s

@[always_inline] instance : ForIn (Body ε ρ) UpTo Int32 where
  forIn r b f := fun m e next s => if r.last < r.first then next.run b s else count 1 r.last f m e next.run r.first b s

@[always_inline] instance : ForIn (Body ε ρ) DownTo Int32 where
  forIn r b f := fun m e next s => if r.first < r.last then next.run b s else count (-1) r.last f m e next.run r.first b s

@[always_inline] instance : ForIn (Body ε ρ) Std.Legacy.Range Nat where
  forIn r b f := fun m e next s => loop (fun i => r.start + i * r.step) f m e next.run r.size 0 b s

@[always_inline] instance : ForIn (Body ε ρ) ByteArray UInt8 where
  forIn bytes b f := fun m e next s => loop bytes.get! f m e next.run bytes.size 0 b s

@[always_inline] instance : ForIn (Body ε ρ) (List α) α where
  forIn list b f := fun m e next s => loopList f m e next.run list b s

@[always_inline] instance : ForIn (Body ε ρ) (Array α) α where
  forIn array b f := fun m e next s => loopList f m e next.run array.toList b s

end

end Tex
