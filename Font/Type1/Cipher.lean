/-! The cipher that covers the private part of a Type 1 font and, within it, every charstring. -/

namespace Font.Type1.Cipher

/-- The key for everything after `eexec`. -/
def privateKey : UInt16 := 55665

def charstringKey : UInt16 := 4330

@[inline] def nextKey (key : UInt16) (cipher : UInt8) : UInt16 :=
  (cipher.toUInt16 + key) * 52845 + 22719

@[inline] def mask (key : UInt16) (byte : UInt8) : UInt8 :=
  byte ^^^ (key >>> 8).toUInt8

def encrypt (key : UInt16) (plain : ByteArray) : ByteArray :=
  go 0 key (.emptyWithCapacity plain.size)
where
  go (i : Nat) (key : UInt16) (out : ByteArray) : ByteArray :=
    if h : i < plain.size then
      let cipher := mask key plain[i]
      go (i + 1) (nextKey key cipher) (out.push cipher)
    else out
  termination_by plain.size - i

def decrypt (key : UInt16) (cipher : ByteArray) : ByteArray :=
  go 0 key (.emptyWithCapacity cipher.size)
where
  go (i : Nat) (key : UInt16) (out : ByteArray) : ByteArray :=
    if h : i < cipher.size then
      go (i + 1) (nextKey key cipher[i]) (out.push (mask key cipher[i]))
    else out
  termination_by cipher.size - i

/-! ## Decrypting undoes encrypting -/

private def encryptList (key : UInt16) : List UInt8 → List UInt8
  | [] => []
  | byte :: rest => mask key byte :: encryptList (nextKey key (mask key byte)) rest

private def decryptList (key : UInt16) : List UInt8 → List UInt8
  | [] => []
  | byte :: rest => mask key byte :: decryptList (nextKey key byte) rest

private theorem mask_mask (key : UInt16) (byte : UInt8) : mask key (mask key byte) = byte := by
  simp [mask, UInt8.xor_assoc]

private theorem decryptList_encryptList (key : UInt16) (plain : List UInt8) :
    decryptList key (encryptList key plain) = plain := by
  induction plain generalizing key with
  | nil => rfl
  | cons byte rest ih => simp [encryptList, decryptList, mask_mask, ih]

private theorem toList_encrypt_go (plain : ByteArray) (i : Nat) (key : UInt16) (out : ByteArray) :
    (encrypt.go plain i key out).data.toList
      = out.data.toList ++ encryptList key (plain.data.toList.drop i) := by
  fun_induction encrypt.go plain i key out with
  | case1 i key out h cipher ih =>
    have hi : i < plain.data.toList.length := by simpa using h
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [encryptList, cipher, ByteArray.getElem_eq_getElem_data]
  | case2 i key out h =>
    have hi : plain.data.toList.length ≤ i := by simpa using h
    simp [List.drop_eq_nil_of_le hi, encryptList]

private theorem toList_decrypt_go (cipher : ByteArray) (i : Nat) (key : UInt16) (out : ByteArray) :
    (decrypt.go cipher i key out).data.toList
      = out.data.toList ++ decryptList key (cipher.data.toList.drop i) := by
  fun_induction decrypt.go cipher i key out with
  | case1 i key out h ih =>
    have hi : i < cipher.data.toList.length := by simpa using h
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [decryptList, ByteArray.getElem_eq_getElem_data]
  | case2 i key out h =>
    have hi : cipher.data.toList.length ≤ i := by simpa using h
    simp [List.drop_eq_nil_of_le hi, decryptList]

theorem decrypt_encrypt (key : UInt16) (plain : ByteArray) : decrypt key (encrypt key plain) = plain := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [decrypt, toList_decrypt_go, encrypt, toList_encrypt_go]
  exact decryptList_encryptList key plain.data.toList

end Font.Type1.Cipher
