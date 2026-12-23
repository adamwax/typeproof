import Collab.Codec

/-!
Deltas: how Git writes an object that is much like another. One starts with the size of the other object and of its own,
in groups of seven bits, and goes on with instructions. An instruction copies a part of the other object, or adds up to
127 bytes that come behind it.
-/

namespace Git.Delta

/-- Appends some bytes of `data`. -/
@[inline] private def copy (out data : ByteArray) (start count : Nat) : ByteArray :=
  data.copySlice start out out.size count false

/-! ## Following one -/

/-- The bytes of an offset or a size that are not zero. `flags` says which those are, the lowest first. -/
private def readParts (delta : ByteArray) (flags : UInt8) : (count position : Nat) → Nat × Nat
  | 0, position => (0, position)
  | count + 1, position =>
    let (byte, position) :=
      if flags &&& 1 == 1 then ((delta[position]?.getD 0).toNat, position + 1) else (0, position)
    let (rest, position) := readParts delta (flags >>> 1) count position
    (byte + 256 * rest, position)

private theorem readParts_le (delta : ByteArray) (flags : UInt8) (count position : Nat) :
    position ≤ (readParts delta flags count position).2 := by
  induction count generalizing flags position with
  | zero => exact Nat.le_refl _
  | succ count ih =>
    simp only [readParts]
    split
    · exact Nat.le_trans (Nat.le_succ _) (ih ..)
    · exact ih ..

private def damaged : String := "a delta that does not fit"

/-- Follows the instructions from `position` on. -/
private def follow (base delta : ByteArray) (size position : Nat) (out : ByteArray) : Except String ByteArray :=
  if h : position < delta.size then
    let code := delta[position]
    let position := position + 1
    if code == 0 then throw damaged
    else if code < 128 then
      let count := code.toNat
      if delta.size < position + count || size < out.size + count then throw damaged
      else follow base delta size (position + count) (copy out delta position count)
    else
      let offset := readParts delta code 4 position
      let count := readParts delta (code >>> 4 &&& 7) 3 offset.2
      let size' := if count.1 = 0 then 0x10000 else count.1
      if delta.size < count.2 || base.size < offset.1 + size' || size < out.size + size' then throw damaged
      else
        have := readParts_le delta code 4 position
        have := readParts_le delta (code >>> 4 &&& 7) 3 offset.2
        follow base delta size count.2 (copy out base offset.1 size')
  else if out.size = size then return out
  else throw damaged
termination_by delta.size - position
decreasing_by all_goals (simp +zetaDelta only at *; omega)

/-- The sizes of the other object and of its own that a delta starts with, and where its instructions begin. -/
private def readSizes (delta : ByteArray) : Except String (Nat × Nat × Nat) := do
  let some (baseSize, position) := Collab.Codec.readNat delta 0 | throw damaged
  let some (size, position) := Collab.Codec.readNat delta position | throw damaged
  return (baseSize, size, position)

/-- The size of what a delta makes. -/
def sizeOf (delta : ByteArray) : Except String Nat :=
  return (← readSizes delta).2.1

/-- The object that a delta makes from `base`, if it has at most `most` bytes. -/
def apply (base delta : ByteArray) (most : Nat) : Except String ByteArray := do
  let (baseSize, size, position) ← readSizes delta
  unless baseSize = base.size do throw damaged
  if most < size then throw s!"an object of more than {most} bytes"
  follow base delta size position (.emptyWithCapacity size)

/-! ## Making one -/

/-- How many bytes two objects have in common from two places on, at most `limit`. -/
private def common (base target : ByteArray) (i j limit : USize) (count : USize := 0) : (fuel : Nat) → USize
  | 0 => count
  | fuel + 1 =>
    if h : count < limit ∧ (i + count).toNat < base.size ∧ (j + count).toNat < target.size then
      if base[i + count]'h.2.1 == target[j + count]'h.2.2 then common base target i j limit (count + 1) fuel else count
    else count

/-- The same backwards, from just before two places on. -/
private def commonBefore (base target : ByteArray) (i j limit : USize) (count : USize := 0) : (fuel : Nat) → USize
  | 0 => count
  | fuel + 1 =>
    if h : count < limit ∧ (i - 1 - count).toNat < base.size ∧ (j - 1 - count).toNat < target.size then
      if base[i - 1 - count]'h.2.1 == target[j - 1 - count]'h.2.2 then
        commonBefore base target i j limit (count + 1) fuel
      else count
    else count

/-- Adds the bytes of `target` from `start` to `stop`. -/
private def putNew (out target : ByteArray) (start stop : Nat) : ByteArray :=
  if start < stop then
    let count := min 127 (stop - start)
    putNew (copy (out.push count.toUInt8) target start count) target (start + count) stop
  else out
termination_by stop - start

/-- The bytes of a number that are not zero, and which those are. -/
private def parts (value : Nat) (count : Nat) : UInt8 × List UInt8 :=
  (List.range count).foldr (init := ((0, []) : UInt8 × List UInt8)) fun i (flags, bytes) =>
    let byte := (value >>> (8 * i)).toUInt8
    if byte == 0 then (flags, bytes) else (flags ||| (1 : UInt8) <<< i.toUInt8, byte :: bytes)

/-- The most that one instruction can copy. It is written as zero. -/
private def longestCopy : Nat := 0x10000

/-- Copies the bytes of the other object from `start` to `stop`. -/
private def putCopy (out : ByteArray) (start stop : Nat) : ByteArray :=
  if start < stop then
    let count := min longestCopy (stop - start)
    let (offsets, offset) := parts start 4
    let (sizes, size) := parts (count % longestCopy) 2
    let out := (offset ++ size).foldl .push (out.push ((128 : UInt8) ||| offsets ||| sizes <<< 4))
    putCopy out (start + count) stop
  else out
termination_by stop - start
decreasing_by simp only [longestCopy]; omega

/-- Where in the other object each group of eight bytes begins that stands at a multiple of eight, by a hash of it. -/
private structure Places where
  /-- One more than the place, or zero if there is none. -/
  table : Vector Nat (2 ^ 14)

/--
The number stands on the left because Lean multiplies by counting down what is on the right, and it does so when it
compares terms.
-/
@[inline] private def Places.slot (word : UInt64) : Fin (2 ^ 14) :=
  ⟨((0x9e3779b97f4a7c15 * word) >>> 50).toNat, by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (UInt64.toNat_lt _)⟩

@[inline] private def wordAt (data : ByteArray) (start : Nat) : UInt64 :=
  let byte (i : Nat) : UInt64 := (data.get! (start + i)).toUInt64
  byte 0 ||| byte 1 <<< 8 ||| byte 2 <<< 16 ||| byte 3 <<< 24 ||| byte 4 <<< 32 ||| byte 5 <<< 40 |||
    byte 6 <<< 48 ||| byte 7 <<< 56

private def Places.of (base : ByteArray) (start stop : Nat) : Places := Id.run do
  let mut table := Vector.replicate (2 ^ 14) 0
  -- The first of several equal ones stays, so that what repeats itself leads to one long copy.
  for i in [0:(stop - start) / 8] do
    let place := stop - (i + 1) * 8
    table := table.set (slot (wordAt base place)) (place + 1)
  return { table }

private theorem shorter {stop position count : Nat} (left : position + 8 ≤ stop) (enough : 0 < count) :
    stop - (position + count) < stop - position := by omega

/--
Writes instructions for `target` from `position` to `stop`. What stands from `fresh` on is not written yet. `from'` and
`to` are the part of the other object to look in.
-/
private def putRest (base target : ByteArray) (places : Places) (from' to stop fresh position : Nat) (out : ByteArray) :
    ByteArray :=
  if left : position + 8 ≤ stop then
    let place := places.table[Places.slot (wordAt target position)]
    let found := place - 1
    let count := if place = 0 then 0 else
      (common base target found.toUSize position.toUSize (min (to - found) (stop - position)).toUSize 0 (stop - position)).toNat
    if enough : 8 ≤ count then
      have := shorter left (Nat.lt_of_lt_of_le (by decide) enough)
      let before := (commonBefore base target found.toUSize position.toUSize
        (min (found - from') (position - fresh)).toUSize 0 (position - fresh)).toNat
      let out := putNew out target fresh (position - before)
      let out := putCopy out (found - before) (found + count)
      putRest base target places from' to stop (position + count) (position + count) out
    else
      have := shorter left Nat.one_pos
      putRest base target places from' to stop fresh (position + 1) out
  else putNew out target fresh stop
termination_by stop - position
decreasing_by all_goals assumption

/-- Instructions that make `target` from `base`. -/
private def between (base target : ByteArray) : ByteArray :=
  let least := min base.size target.size
  let first := (common base target 0 0 least.toUSize 0 least).toNat
  let last := (commonBefore base target base.usize target.usize (least - first).toUSize 0 (least - first)).toNat
  let baseStop := base.size - last
  let stop := target.size - last
  let out := Collab.Codec.natBytes target.size (Collab.Codec.natBytes base.size)
  let out := putCopy out 0 first
  let out :=
    if stop - first < 32 || baseStop - first < 32 then putNew out target first stop
    else putRest base target (.of base first baseStop) first baseStop stop first first out
  putCopy out baseStop base.size

/-- A delta that makes `target` from `base`, if it is worth having one. It has been tried, so it does. -/
def make? (base target : ByteArray) : Option ByteArray :=
  let delta := between base target
  if delta.size < target.size / 2 then
    match apply base delta target.size with
    | .ok made => if made = target then some delta else none
    | .error _ => none
  else none

/-- A higher limit does not change what a delta makes. -/
theorem apply_of_le {base delta target : ByteArray} {most more : Nat} (enough : most ≤ more) (made : apply base delta most = .ok target) :
    apply base delta more = .ok target := by
  unfold apply at *
  cases sizes : readSizes delta with
  | error message =>
    rw [sizes] at made
    cases made
  | ok sizes' =>
    obtain ⟨baseSize, size, position⟩ := sizes'
    rw [sizes] at made
    dsimp only [bind, Except.bind] at made ⊢
    split
    · next same =>
      rw [ite_eq_left same] at made
      split at made
      · contradiction
      · rwa [ite_eq_right (by omega)]
    · next differs =>
      rw [ite_eq_right differs] at made
      cases made

theorem apply_of_make? {base target delta : ByteArray} (made : make? base target = some delta) :
    apply base delta target.size = .ok target := by
  unfold make? at made
  dsimp only at made
  split at made
  · split at made
    · next applied =>
      split at made
      · next same => cases made; rw [applied, same]
      · contradiction
    · contradiction
  · contradiction

end Git.Delta
