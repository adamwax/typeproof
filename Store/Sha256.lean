namespace Store.Sha256

/-- The eight working words of SHA-256 (FIPS 180-4 §6.2). -/
structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32
deriving BEq, Inhabited

def initial : State where
  a := 0x6a09e667
  b := 0xbb67ae85
  c := 0x3c6ef372
  d := 0xa54ff53a
  e := 0x510e527f
  f := 0x9b05688c
  g := 0x1f83d9ab
  h := 0x5be0cd19

private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotateRight (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def bigSigma0 (x : UInt32) : UInt32 :=
  rotateRight x 2 ^^^ rotateRight x 13 ^^^ rotateRight x 22

@[inline] private def bigSigma1 (x : UInt32) : UInt32 :=
  rotateRight x 6 ^^^ rotateRight x 11 ^^^ rotateRight x 25

@[inline] private def smallSigma0 (x : UInt32) : UInt32 :=
  rotateRight x 7 ^^^ rotateRight x 18 ^^^ (x >>> 3)

@[inline] private def smallSigma1 (x : UInt32) : UInt32 :=
  rotateRight x 17 ^^^ rotateRight x 19 ^^^ (x >>> 10)

/--
The 64 rounds. The sixteen `w` arguments are a sliding window over the message schedule, so the
whole computation stays in unboxed locals.
-/
private def rounds (i : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
    (a b c d e f g h : UInt32) : State :=
  if _ : i < constants.size then
    let t1 := h + bigSigma1 e + ((e &&& f) ^^^ (~~~e &&& g)) + constants[i] + w0
    let t2 := bigSigma0 a + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    let next := smallSigma1 w14 + w9 + smallSigma0 w1 + w0
    rounds (i + 1) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 next
      (t1 + t2) a b c (d + t1) e f g
  else
    { a, b, c, d, e, f, g, h }
termination_by constants.size - i

/-- Absorbs one 64-byte block, given as sixteen big-endian words. -/
@[inline] def compressWords (s : State)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : State :=
  let r := rounds 0 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    s.a s.b s.c s.d s.e s.f s.g s.h
  { a := s.a + r.a, b := s.b + r.b, c := s.c + r.c, d := s.d + r.d
    e := s.e + r.e, f := s.f + r.f, g := s.g + r.g, h := s.h + r.h }

@[inline] def wordAt (data : ByteArray) (i : Nat) : UInt32 :=
  (data.get! i).toUInt32 <<< 24 ||| (data.get! (i + 1)).toUInt32 <<< 16 |||
    (data.get! (i + 2)).toUInt32 <<< 8 ||| (data.get! (i + 3)).toUInt32

private def compressAt (s : State) (data : ByteArray) (i : Nat) : State :=
  compressWords s
    (wordAt data i) (wordAt data (i + 4)) (wordAt data (i + 8)) (wordAt data (i + 12))
    (wordAt data (i + 16)) (wordAt data (i + 20)) (wordAt data (i + 24)) (wordAt data (i + 28))
    (wordAt data (i + 32)) (wordAt data (i + 36)) (wordAt data (i + 40)) (wordAt data (i + 44))
    (wordAt data (i + 48)) (wordAt data (i + 52)) (wordAt data (i + 56)) (wordAt data (i + 60))

def pushWord (out : ByteArray) (w : UInt32) : ByteArray :=
  out |>.push (w >>> 24).toUInt8 |>.push (w >>> 16).toUInt8 |>.push (w >>> 8).toUInt8 |>.push w.toUInt8

/--
The end of a message that is `length` bytes long in total and whose bytes from the last block
boundary on are `rest`: a one bit, zeros up to 8 bytes short of a block, and the length in bits.
-/
def padding (rest : ByteArray) (length : Nat) : ByteArray := Id.run do
  let mut out := rest.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0
  let bits := (length * 8).toUInt64
  pushWord (pushWord out (bits >>> 32).toUInt32) bits.toUInt32

/--
Hashes `data` starting from `s`, the state after `absorbed` bytes, which must be a multiple of 64.
-/
def finish (s : State) (absorbed : Nat) (data : ByteArray) : State := Id.run do
  let mut s := s
  let blocks := data.size / 64
  for i in [0:blocks] do
    s := compressAt s data (i * 64)
  let last := padding (data.extract (blocks * 64) data.size) (absorbed + data.size)
  for i in [0:last.size / 64] do
    s := compressAt s last (i * 64)
  return s

/-- Absorbs a 64-byte block. -/
def absorb (s : State) (block : ByteArray) : State :=
  compressAt s block 0

def State.toBytes (s : State) : ByteArray :=
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].foldl pushWord (ByteArray.emptyWithCapacity 32)

@[simp]
theorem size_toBytes (s : State) : s.toBytes.size = 32 := by
  simp only [State.toBytes, List.foldl, pushWord, ByteArray.size_push]
  rfl

end Sha256

/-- SHA-256 (FIPS 180-4). -/
def sha256 (data : ByteArray) : ByteArray :=
  (Sha256.finish Sha256.initial 0 data).toBytes

@[simp]
theorem size_sha256 (data : ByteArray) : (sha256 data).size = 32 :=
  Sha256.size_toBytes _

end Store
