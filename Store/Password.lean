import Store.Hex
import Store.Sha256

namespace Store

open Sha256 (State)

/-- The SHA-256 states after the inner and outer key blocks of HMAC (RFC 2104). -/
structure HmacKey where
  inner : State
  outer : State

def HmacKey.ofBytes (key : ByteArray) : HmacKey := Id.run do
  let mut block := if key.size > 64 then sha256 key else key
  while block.size < 64 do
    block := block.push 0
  let masked (mask : UInt8) : ByteArray := block.foldl (fun out b => out.push (b ^^^ mask)) .empty
  return {
    inner := Sha256.absorb Sha256.initial (masked 0x36)
    outer := Sha256.absorb Sha256.initial (masked 0x5c) }

/--
Hashes a 32-byte digest that follows the 64-byte key block already absorbed into `s`. The rest of
the block is fixed: the padding bit and the length, 96 bytes.
-/
@[inline] private def absorbDigest (s : State) (d : State) : State :=
  Sha256.compressWords s d.a d.b d.c d.d d.e d.f d.g d.h 0x80000000 0 0 0 0 0 0 768

private def HmacKey.sign (key : HmacKey) (message : ByteArray) : State :=
  absorbDigest key.outer (Sha256.finish key.inner 64 message)

/-- HMAC-SHA256 (RFC 2104). -/
def hmacSha256 (key message : ByteArray) : ByteArray :=
  ((HmacKey.ofBytes key).sign message).toBytes

@[inline] private def xorState (x y : State) : State :=
  { a := x.a ^^^ y.a, b := x.b ^^^ y.b, c := x.c ^^^ y.c, d := x.d ^^^ y.d
    e := x.e ^^^ y.e, f := x.f ^^^ y.f, g := x.g ^^^ y.g, h := x.h ^^^ y.h }

private def iterate (key : HmacKey) : Nat → (last sum : State) → State
  | 0, _, sum => sum
  | n + 1, last, sum =>
    let next := absorbDigest key.outer (absorbDigest key.inner last)
    iterate key n next (xorState sum next)

/-- PBKDF2 with HMAC-SHA256 (RFC 8018 §5.2), producing `length` bytes. -/
def pbkdf2 (password salt : ByteArray) (iterations length : Nat) : ByteArray := Id.run do
  let key := HmacKey.ofBytes password
  let mut out := ByteArray.emptyWithCapacity (length + 32)
  for block in [1:length / 32 + 2] do
    let index := block.toUInt32
    let first := key.sign <| salt
      |>.push (index >>> 24).toUInt8 |>.push (index >>> 16).toUInt8
      |>.push (index >>> 8).toUInt8 |>.push index.toUInt8
    out := out ++ (iterate key (iterations - 1) first first).toBytes
  return out.extract 0 length

/-- A password in the form it is kept in. Trying guesses against it is slow. -/
structure PasswordHash where
  /-- Random, so that equal passwords have different hashes. -/
  salt : String
  iterations : Nat
  hash : String
deriving Repr, DecidableEq, Inhabited

namespace PasswordHash

/-- What OWASP recommends for PBKDF2 with HMAC-SHA256. It takes about 0.4 seconds. -/
private def currentIterations : Nat := 600000

private def derive (password salt : String) (iterations : Nat) : String :=
  toHex (pbkdf2 password.toUTF8 salt.toUTF8 iterations 32)

def make (password : String) : IO PasswordHash := do
  let salt ← randomHex 16
  return { salt, iterations := currentIterations, hash := derive password salt currentIterations }

/-- Compares every byte, so the time it takes does not tell how much of a guess is right. -/
private def sameBytes (x y : ByteArray) : Bool :=
  x.size == y.size &&
    (x.size.fold (init := (0 : UInt8)) fun i _ found => found ||| (x[i]! ^^^ y[i]!)) == 0

def accepts (kept : PasswordHash) (password : String) : Bool :=
  sameBytes (derive password kept.salt kept.iterations).toUTF8 kept.hash.toUTF8

/-- Accepts nothing, and takes as long about it as a real one. -/
def decoy : PasswordHash :=
  { salt := "", iterations := currentIterations, hash := "" }

end PasswordHash

/-! ## Passwords for `git` -/

/-- What they all begin with, so that people and programs know one when they see it. -/
private def gitPasswordStart : String := "typeproof_"

/-- Nobody can guess one, so a fast hash is enough for these. -/
def makeGitPassword : IO String :=
  return gitPasswordStart ++ (← randomLetters 26)

/-- Whether something looks like one. If it does, it is no try to guess the password of an account. -/
def isGitPassword (text : String) : Bool :=
  (text.dropPrefix? gitPasswordStart).any fun rest => rest.copy.length == 26 && rest.all isPlainLetter

end Store
