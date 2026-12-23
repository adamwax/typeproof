namespace Pdf

/-- The checksum at the end of a zlib stream, after data whose checksum is `before`. -/
def adler32 (data : ByteArray) (before : UInt32 := 1) : UInt32 :=
  go 0 (before &&& 0xffff).toUInt64 (before >>> 16).toUInt64
where
  go (start : Nat) (a b : UInt64) : UInt32 :=
    if start < data.size then
      let stop := min (start + 0x10000) data.size
      let (a, b) := add start stop (Nat.min_le_right ..) a b
      go stop (a % 65521) (b % 65521)
    else
      (b <<< 16 ||| a).toUInt32
  termination_by data.size - start
  /-- A loop of its own, because a fold would make a pair for every byte. -/
  add (index stop : Nat) (inside : stop ≤ data.size) (a b : UInt64) : UInt64 × UInt64 :=
    if h : index < stop then
      let a := a + data[index].toUInt64
      add (index + 1) stop inside a (b + a)
    else (a, b)
  termination_by stop - index

/-- What the eight steps of the division in CRC-32 leave of each byte. -/
private def crcSteps : Array UInt32 :=
  .ofFn (n := 256) fun byte => (List.range 8).foldl (init := byte.val.toUInt32) fun rest _ =>
    if rest &&& 1 == 1 then rest >>> 1 ^^^ 0xedb88320 else rest >>> 1

/-- The checksum of the files in a zip. -/
def crc32 (data : ByteArray) : UInt32 :=
  let rest := data.foldl (init := 0xffffffff) fun (rest : UInt32) byte =>
    rest >>> 8 ^^^ crcSteps[((rest ^^^ byte.toUInt32) &&& 255).toNat]!
  rest ^^^ 0xffffffff

end Pdf
