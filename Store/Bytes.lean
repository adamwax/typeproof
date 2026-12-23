theorem ByteArray.getElem!_append_left {left right : ByteArray} {i : Nat} (h : i < left.size) :
    (left ++ right)[i]! = left[i]! := by
  have h' : i < (left ++ right).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos left i h, getElem!_pos (left ++ right) i h', ByteArray.getElem_append_left h]

theorem ByteArray.append_push {left right : ByteArray} {byte : UInt8} :
    left ++ right.push byte = (left ++ right).push byte := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
    ByteArray.append_assoc]

theorem ByteArray.extract_middle (left middle right : ByteArray) :
    (left ++ middle ++ right).extract left.size (left.size + middle.size) = middle := by
  rw [ByteArray.extract_append, ByteArray.extract_append_eq_right rfl rfl,
    ByteArray.size_append]
  simp

namespace Store

/-- Appends the low `count` bytes of `n`, most significant first. -/
def pushBigEndian (out : ByteArray) (n : Nat) : (count : Nat) → ByteArray
  | 0 => out
  | count + 1 => pushBigEndian (out.push (n / 256 ^ count).toUInt8) n count

/-- Reads `count` bytes at `start`, most significant first. -/
def readBigEndian (data : ByteArray) (start : Nat) : (count : Nat) → (value : Nat := 0) → Nat
  | 0, value => value
  | count + 1, value => readBigEndian data (start + 1) count (value * 256 + data[start]!.toNat)

@[simp]
theorem size_pushBigEndian (out : ByteArray) (n count : Nat) :
    (pushBigEndian out n count).size = out.size + count := by
  induction count generalizing out with
  | zero => rfl
  | succ count ih => rw [pushBigEndian, ih, ByteArray.size_push]; omega

theorem append_pushBigEndian (before out : ByteArray) (n count : Nat) :
    before ++ pushBigEndian out n count = pushBigEndian (before ++ out) n count := by
  induction count generalizing out with
  | zero => rfl
  | succ count ih => rw [pushBigEndian, ih, ByteArray.append_push, pushBigEndian]

theorem getElem!_pushBigEndian {out : ByteArray} {i : Nat} (h : i < out.size) (n count : Nat) :
    (pushBigEndian out n count)[i]! = out[i]! := by
  induction count generalizing out with
  | zero => rfl
  | succ count ih =>
    rw [pushBigEndian, ih (by rw [ByteArray.size_push]; omega), ByteArray.getElem!_push_lt _ _ _ h]

/-- Reading back what was pushed gives the number, as far as it fits in `count` bytes. -/
theorem readBigEndian_pushBigEndian (out rest : ByteArray) (n count value : Nat) :
    readBigEndian (pushBigEndian out n count ++ rest) out.size count value =
      value * 256 ^ count + n % 256 ^ count := by
  induction count generalizing out value with
  | zero => simp [readBigEndian, Nat.mod_one]
  | succ count ih =>
    have first : (pushBigEndian out n (count + 1) ++ rest)[out.size]! =
        (n / 256 ^ count).toUInt8 := by
      rw [ByteArray.getElem!_append_left (by simp), pushBigEndian,
        getElem!_pushBigEndian (by simp [ByteArray.size_push]), ByteArray.getElem!_push_eq]
    have ih := ih (out.push (n / 256 ^ count).toUInt8) (value * 256 + n / 256 ^ count % 256)
    rw [ByteArray.size_push] at ih
    rw [readBigEndian, first, pushBigEndian]
    have byte : (n / 256 ^ count).toUInt8.toNat = n / 256 ^ count % 256 := by simp
    rw [byte, ih, Nat.pow_succ, Nat.mod_mul, Nat.add_mul, Nat.mul_assoc value, Nat.mul_comm 256]
    rw [Nat.mul_comm (n / 256 ^ count % 256), Nat.add_assoc, Nat.add_comm (n % 256 ^ count)]

end Store
