import Store.Sha256

/-!
SHA-1 (RFC 3174). It is here because WebSocket and Git name things with it. Nothing that needs a collision-resistant
hash may use it.
-/

namespace Store.Sha1

/-- The five working words. -/
structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
deriving Inhabited

def initial : State where
  a := 0x67452301
  b := 0xefcdab89
  c := 0x98badcfe
  d := 0x10325476
  e := 0xc3d2e1f0

@[inline] private def rotateLeft (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- The 80 rounds. As in `Sha256.rounds`, the `w` arguments are a sliding window over the message schedule. -/
private def rounds (i : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
    (a b c d e : UInt32) : State :=
  if i < 80 then
    let mixed : UInt32 :=
      if i < 20 then ((b &&& c) ||| (~~~b &&& d)) + 0x5a827999
      else if i < 40 then (b ^^^ c ^^^ d) + 0x6ed9eba1
      else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d)) + 0x8f1bbcdc
      else (b ^^^ c ^^^ d) + 0xca62c1d6
    rounds (i + 1) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (rotateLeft (w13 ^^^ w8 ^^^ w2 ^^^ w0) 1)
      (rotateLeft a 5 + mixed + e + w0) a (rotateLeft b 30) c d
  else { a, b, c, d, e }
termination_by 80 - i

/-- Absorbs the 64 bytes of `data` from `i` on. -/
private def compressAt (s : State) (data : ByteArray) (i : Nat) : State :=
  let word (k : Nat) : UInt32 := Sha256.wordAt data (i + 4 * k)
  let r := rounds 0 (word 0) (word 1) (word 2) (word 3) (word 4) (word 5) (word 6) (word 7)
    (word 8) (word 9) (word 10) (word 11) (word 12) (word 13) (word 14) (word 15) s.a s.b s.c s.d s.e
  { a := s.a + r.a, b := s.b + r.b, c := s.c + r.c, d := s.d + r.d, e := s.e + r.e }

/-- A hash of data that comes in pieces. -/
structure Hasher where
  private state : State := initial
  /-- What has come since the last whole block. -/
  private rest : ByteArray := .empty
  private length : Nat := 0
deriving Inhabited

namespace Hasher

private def absorb (state : State) (data : ByteArray) (start stop : Nat) : State := Id.run do
  let mut state := state
  for i in [start:stop:64] do
    state := compressAt state data i
  return state

def add (hasher : Hasher) (piece : ByteArray) : Hasher :=
  let { state, rest, length } := hasher
  let length := length + piece.size
  if rest.isEmpty then
    let stop := piece.size / 64 * 64
    { state := absorb state piece 0 stop, rest := piece.extract stop piece.size, length }
  else if rest.size + piece.size < 64 then { state, rest := rest ++ piece, length }
  else
    let start := 64 - rest.size
    let state := compressAt state (rest ++ piece.extract 0 start) 0
    let stop := start + (piece.size - start) / 64 * 64
    { state := absorb state piece start stop, rest := piece.extract stop piece.size, length }

def finish (hasher : Hasher) : ByteArray :=
  let last := Sha256.padding hasher.rest hasher.length
  let { a, b, c, d, e } := absorb hasher.state last 0 last.size
  [a, b, c, d, e].foldl Sha256.pushWord (.emptyWithCapacity 20)

@[simp]
theorem size_finish (hasher : Hasher) : hasher.finish.size = 20 := by
  simp only [finish, List.foldl, Sha256.pushWord, ByteArray.size_push]
  rfl

end Hasher

end Sha1

def sha1 (data : ByteArray) : ByteArray :=
  (({} : Sha1.Hasher).add data).finish

@[simp]
theorem size_sha1 (data : ByteArray) : (sha1 data).size = 20 :=
  Sha1.Hasher.size_finish _

end Store
