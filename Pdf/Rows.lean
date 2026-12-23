import Pdf.Filter

/-! The bytes of a picture, unpacked a few rows at a time. All of a large one would take hundreds of megabytes at once. -/

namespace Pdf

/-- Bytes that are unpacked as they are taken. -/
structure Unzip where
  /-- What has been unpacked by now. The next block may copy from the end of it. -/
  window : ByteArray
  /-- How much of that has been taken. -/
  taken : Nat := 0
  /-- A zlib stream that goes on after that, and the bit where its next block starts. -/
  stream : ByteArray := .empty
  position : Nat := 0
deriving Inhabited

namespace Unzip

def ofZlib (stream : ByteArray) : Unzip :=
  { window := .empty, stream, position := 8 * Filter.flateStart stream }

/-- Unpacks blocks until there are `count` bytes more to take, or no others come. -/
partial def fill (source : Unzip) (count : Nat) : Unzip :=
  let { window, taken, stream, position } := source
  let limit := 8 * stream.size
  if window.size - taken ≥ count || position ≥ limit then { window, taken, stream, position }
  else
    -- Moving the rest to the front only pays if that is small.
    let used := min taken (window.size - Flate.windowSize)
    let used := if 2 * used < window.size then 0 else used
    let window := if used == 0 then window else window.extract used window.size
    let isLast := Flate.isLastBlock stream position
    let { out, result } := Flate.block stream limit Flate.mostOutput position window
    fill { window := out, taken := taken - used, stream, position := if isLast then limit else result.toOption.getD limit } count

/-- Takes the next `count` bytes, or as many as there are. -/
def take (source : Unzip) (count : Nat) : ByteArray × Unzip :=
  let source := source.fill count
  let stop := min (source.taken + count) source.window.size
  (source.window.extract source.taken stop, { source with taken := stop })

end Unzip

/-- The rows of a picture from the top, with the same number of bytes each. -/
structure Rows where
  source : Unzip
  size : Nat
  /-- What was done to the rows before they were packed. -/
  parameters : Filter.Parameters := {}
  /-- The last row that has been taken, which the next one may go by. -/
  above : ByteArray := .empty
  /-- How many bytes of rows have been there so far. -/
  found : Nat := 0
deriving Inhabited

/-- Takes the next `count` rows. Where the data ends early, they are zeros. -/
def Rows.take (rows : Rows) (count : Nat) : ByteArray × Rows :=
  let { source, size, parameters, above, found } := rows
  let (data, source, above) :=
    if parameters.predictor ≤ 2 then
      let (data, source) := source.take (count * size)
      (parameters.undo data, source, above)
    else
      let (data, source) := source.take (count * (size + 1))
      let all := unfilter data size parameters.step above
      (all.extract above.size all.size, source, all.extract (all.size - size) all.size)
  let found := found + data.size
  let missing := count * size - data.size
  (if missing == 0 then data else data ++ zeros missing, { source, size, parameters, above, found })

end Pdf
