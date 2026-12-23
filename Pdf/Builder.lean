import Pdf.Deflate
import Pdf.Serialize

/-! Putting a PDF file together from its objects. -/

namespace Pdf

inductive Builder.Body where
  | plain (content : ByteArray)
  /-- A stream, with the entries of its dictionary other than its length. -/
  | stream (entries data : ByteArray)
deriving Inhabited

/-- The objects of a file. Object number n is at place n - 1, empty until its body is known. -/
structure Builder where
  bodies : Array (Option Builder.Body) := #[]
  /-- What the file lacks. -/
  complaints : Array String := #[]
deriving Inhabited

namespace Builder

/-- Takes a number for an object to be written later. -/
def reserve (builder : Builder) : Nat × Builder :=
  (builder.bodies.size + 1, { builder with bodies := builder.bodies.push none })

def put (number : Nat) (body : Body) (builder : Builder) : Builder :=
  { builder with bodies := builder.bodies.set! (number - 1) (some body) }

def add (body : Body) (builder : Builder) : Nat × Builder :=
  let (number, builder) := builder.reserve
  (number, builder.put number body)

/-- A stream whose data is a zlib stream. -/
def zipped (entries compressed : ByteArray) : Body :=
  .stream (Serialize.text " /Filter /FlateDecode" entries) compressed

/-- The data of a stream, compressed if that makes it smaller. -/
structure Packed where
  data : ByteArray
  isZipped : Bool
deriving Inhabited

def Packed.ofData (data : ByteArray) : Packed :=
  let compressed := compress data
  if compressed.size < data.size then { data := compressed, isZipped := true } else { data, isZipped := false }

/-- The stream that has this data. -/
def Packed.body (packed : Packed) (entries : ByteArray) : Body :=
  if packed.isZipped then zipped entries packed.data else .stream entries packed.data

/-- A stream compressed if that makes it smaller. -/
def deflated (entries data : ByteArray) : Body := (Packed.ofData data).body entries

def objectsPerStream : Nat := 100

/-- Where a reader finds an object: at a byte of the file, or as an item of an object stream. -/
inductive Location where
  | missing
  | byte (position : Nat)
  | item (stream index : Nat)
deriving Inhabited

def putStream (entries data : ByteArray) (out : ByteArray) : ByteArray :=
  let out := Serialize.text s!" /Length {data.size} >>\nstream\n" (Serialize.text "<<" out ++ entries) ++ data
  Serialize.text "\nendstream" out

/-- Moves the plain objects into object streams, and returns the location of each. -/
def pack (builder : Builder) : Builder × Array Location := Id.run do
  let plain := (Array.range builder.bodies.size).filterMap fun index =>
    match builder.bodies[index]! with
    | some (.plain content) => some (index + 1, content)
    | _ => none
  let mut builder := builder
  let mut locations := Array.replicate builder.bodies.size Location.missing
  for group in [0:(plain.size + objectsPerStream - 1) / objectsPerStream] do
    let items := plain.extract (group * objectsPerStream) ((group + 1) * objectsPerStream)
    let mut index := ByteArray.empty
    let mut contents := ByteArray.empty
    let mut place := 0
    let stream := builder.bodies.size + 1
    for (number, content) in items do
      index := (Serialize.natural contents.size ((Serialize.natural number index).push 32)).push 32
      contents := (contents ++ content).push 10
      locations := locations.set! (number - 1) (.item stream place)
      place := place + 1
    let entries := Serialize.text s!"/Type /ObjStm /N {items.size} /First {index.size}" .empty
    builder := (builder.add (deflated entries (index ++ contents))).2
  return (builder, locations)

/-- The number of bytes it takes to write any number up to a limit. -/
def bytesFor (limit : Nat) : Nat := limit.log2 / 8 + 1

def bigEndian (value : Nat) (size : Nat) (out : ByteArray) : ByteArray :=
  size.fold (init := out) fun index _ out => out.push (value >>> (8 * (size - 1 - index))).toUInt8

/-- A classic table of where objects are, for versions of PDF that have no object streams. -/
def finishPlainly (builder : Builder) (header : ByteArray) (trailer : ByteArray) : ByteArray := Id.run do
  let mut out := header
  let mut rows := Serialize.text "0000000000 65535 f \n" .empty
  for number in [1:builder.bodies.size + 1] do
    let position := toString out.size
    let padding := "".pushn '0' (10 - position.length)
    match builder.bodies[number - 1]! with
    | none => rows := Serialize.text "0000000000 00000 f \n" rows
    | some body =>
      rows := Serialize.text s!"{padding}{position} 00000 n \n" rows
      out := Serialize.text s!"{number} 0 obj\n" out
      out := match body with
        | .plain content => out ++ content
        | .stream entries data => putStream entries data out
      out := Serialize.text "\nendobj\n" out
  let start := out.size
  out := Serialize.text s!"xref\n0 {builder.bodies.size + 1}\n" out ++ rows
  out := Serialize.text s!"trailer\n<< /Size {builder.bodies.size + 1} " out ++ trailer
  return Serialize.text s!" >>\nstartxref\n{start}\n%%EOF\n" out

/-- The whole file. `trailer` holds the entries that name the catalog and the document's
details, and `packs` says whether to put plain objects into compressed streams. -/
def finish (builder : Builder) (majorVersion minorVersion : Nat) (packs : Bool) (trailer : ByteArray) : ByteArray := Id.run do
  let header := Serialize.text s!"%PDF-{majorVersion}.{minorVersion}\n%" .empty ++ ⟨#[0xCE, 0xBB, 0xCF, 0x80, 10]⟩
  if !packs || majorVersion == 1 && minorVersion < 5 then return builder.finishPlainly header trailer
  let (builder, packed) := builder.pack
  let mut locations := packed
  let mut out := header
  for number in [1:builder.bodies.size + 1] do
    if let some (.stream entries data) := builder.bodies[number - 1]! then
      let location := Location.byte out.size
      locations := if number ≤ locations.size then locations.set! (number - 1) location else locations.push location
      out := Serialize.text "\nendobj\n" (putStream entries data (Serialize.text s!"{number} 0 obj\n" out))
  let start := out.size
  let count := locations.size + 2
  let widths := (bytesFor (max start count), bytesFor objectsPerStream)
  let row (kind : UInt8) (second third : Nat) (rows : ByteArray) :=
    bigEndian third widths.2 (bigEndian second widths.1 (rows.push kind))
  let mut rows := row 0 0 0 .empty
  for location in locations.push (.byte start) do
    rows := match location with
      | .missing => row 0 0 0 rows
      | .byte position => row 1 position 0 rows
      | .item stream index => row 2 stream index rows
  let entries := Serialize.text s!"/Type /XRef /Size {count} /W [1 {widths.1} {widths.2}] " .empty ++ trailer
  if let .stream entries data := deflated entries rows then
    out := putStream entries data (Serialize.text s!"{count - 1} 0 obj\n" out)
    out := Serialize.text s!"\nendobj\nstartxref\n{start}\n%%EOF\n" out
  return out

end Builder

namespace Write

/-- Puts a file together object by object. -/
abbrev BuildM := StateM Builder

def reserve : BuildM Nat := modifyGet Builder.reserve
def put (number : Nat) (body : Builder.Body) : BuildM Unit := modify (·.put number body)
def add (body : Builder.Body) : BuildM Nat := modifyGet (·.add body)
def complain (complaint : String) : BuildM Unit := modify fun builder => { builder with complaints := builder.complaints.push complaint }

def putObject (number : Nat) (object : Object) : BuildM Unit := put number (.plain (Serialize.object object .empty))
def addObject (object : Object) : BuildM Nat := add (.plain (Serialize.object object .empty))

end Write

end Pdf
