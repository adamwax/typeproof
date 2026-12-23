import Std.Data.HashMap
import Pdf.Filter
import Pdf.Security

/-! The structure of a PDF file: where its objects are, and how to fetch them. -/

namespace Pdf

open Syntax

/-- The first position from `position` on where `word` stands. -/
def find? (data : ByteArray) (word : String) (position : Nat) : Option Nat :=
  let first := byteAt word.toUTF8 0
  go first position
where
  go (first : UInt8) (position : Nat) : Option Nat :=
    if h : position < data.size then
      if data[position] == first && startsWith data position word then some position
      else go first (position + 1)
    else none
  termination_by data.size - position

/-- The last position before `position` where `word` stands. -/
def findLast? (data : ByteArray) (word : String) : Nat → Option Nat
  | 0 => none
  | position + 1 => if startsWith data position word then some position else findLast? data word position

inductive Location where
  /-- The byte at which `n g obj` starts. -/
  | plain (position : Nat)
  /-- The `index`th object of the object stream numbered `container`. -/
  | packed (container index : Nat)
deriving Repr, BEq, Inhabited

abbrev Locations := Std.HashMap Nat Location

/-- Reads `n g obj`, returning both numbers and the position after it. -/
def objectHeader? (data : ByteArray) (position : Nat) : Option (Nat × Nat × Nat) := do
  let (number, next) ← natural? data (skipSpace data position)
  let (generation, next) ← natural? data (skipSpace data next)
  let next := skipSpace data next
  if startsWith data next "obj" then some (number, generation, next + 3) else none

/-- Where the data of a stream starts, given the position after its dictionary. -/
def streamStart? (data : ByteArray) (position : Nat) : Option Nat :=
  let position := skipSpace data position
  if startsWith data position "stream" then
    let start := position + 6
    if byteAt data start == 13 then some (if byteAt data (start + 1) == 10 then start + 2 else start + 1)
    else if byteAt data start == 10 then some (start + 1)
    else some start
  else none

/-- Where the data of a stream ends. A declared length that does not lead to `endstream` is ignored. -/
def streamEnd (data : ByteArray) (start : Nat) (length : Option Nat) : Nat :=
  let declared := length.filter fun length =>
    start + length ≤ data.size && startsWith data (skipSpace data (start + length)) "endstream"
  match declared with
  | some length => start + length
  | none =>
    match find? data "endstream" start with
    | none => data.size
    | some stop =>
      if start < stop && byteAt data (stop - 1) == 10 then
        if start + 1 < stop && byteAt data (stop - 2) == 13 then stop - 2 else stop - 1
      else if start < stop && byteAt data (stop - 1) == 13 then stop - 1
      else stop

/-- The number that an object holds, unless it is in an object stream. -/
def plainNumber? (data : ByteArray) (locations : Locations) (number : Nat) : Option Nat := do
  let .plain position ← locations[number]? | none
  let (_, _, next) ← objectHeader? data position
  (← (object data next).toOption).1.toNat?

/-- Reads the object that `n g obj` introduces at `position`, with its data if it is a stream. `number?` gives the number that another
object holds, since the length of a stream can be one of those. -/
def readPlain (data : ByteArray) (number? : Nat → Option Nat) (position : Nat) (security : Option Security := none) :
    Except String (Nat × Object) := do
  let some (number, generation, next) := objectHeader? data position
    | throw s!"no object at byte {position}"
  let unlocked (object : Object) : Object := security.elim object (·.unlock number generation object)
  let (value, next) ← object data next
  if let .dict dict := value then
    if let some start := streamStart? data next then
      let length :=
        match dict.get "Length" with
        | .ref number _ => number? number
        | length => length.toNat?
      return (number, unlocked (.stream dict (data.extract start (streamEnd data start length))))
  return (number, unlocked value)

/-- What a file's cross-references say. -/
structure Trailer where
  locations : Locations := {}
  dict : Dict := {}

namespace Trailer

/-- Keeps what is already there: newer sections are read first. -/
def add (trailer : Trailer) (number : Nat) (location : Location) : Trailer :=
  { trailer with locations := trailer.locations.insertIfNew number location }

def addDict (trailer : Trailer) (dict : Dict) : Trailer :=
  { trailer with dict := trailer.dict.merge dict }

def unreadable : String := "a cross-reference table that cannot be read"

/-- Reads `count` entries of a cross-reference table, the first for object `number`. -/
def readRows (data : ByteArray) (number position : Nat) (trailer : Trailer) :
    (count : Nat) → Except String (Trailer × Nat)
  | 0 => .ok (trailer, position)
  | count + 1 => do
    let some (offset, next) := natural? data (skipSpace data position) | throw unreadable
    let some (_, next) := natural? data (skipSpace data next) | throw unreadable
    let next := skipSpace data next
    let trailer := if byteAt data next == 'n'.toUInt8 then trailer.add number (.plain offset) else trailer
    readRows data (number + 1) (next + 1) trailer count

/-- Reads subsections until the word `trailer`, and the dictionary after it. -/
def readTable (data : ByteArray) (position : Nat) (trailer : Trailer) :
    (budget : Nat) → Except String (Trailer × Dict)
  | 0 => .error "a cross-reference table that never ends"
  | budget + 1 => do
    let position := skipSpace data position
    if startsWith data position "trailer" then
      let (value, _) ← object data (position + 7)
      return (trailer, value.toDict)
    let some (first, next) := natural? data position | throw unreadable
    let some (count, next) := natural? data (skipSpace data next) | throw unreadable
    if count > data.size then throw unreadable
    let (trailer, next) ← readRows data first next trailer count
    readTable data next trailer budget

/-- Reads the rows of a cross-reference stream, whose dictionary says how wide their fields are. -/
def readStream (dict : Dict) (rows : ByteArray) (trailer : Trailer) : Trailer := Id.run do
  let #[first, second, third] := (dict.get "W").toItems.map (·.toNat?.getD 0) | return trailer
  let rowSize := first + second + third
  if rowSize == 0 then return trailer
  let index := match dict.get "Index" with
    | .array items => items.map fun item : Object => item.toNat?.getD 0
    | _ => #[0, (dict.get "Size").toNat?.getD 0]
  let field (start width : Nat) : Nat :=
    width.fold (init := 0) fun i _ value => value * 256 + (byteAt rows (start + i)).toNat
  let mut trailer := trailer
  let mut row := 0
  for subsection in [0:index.size / 2] do
    for offset in [0:index[2 * subsection + 1]!] do
      let start := row * rowSize
      if start + rowSize > rows.size then return trailer
      let number := index[2 * subsection]! + offset
      let kind := if first == 0 then 1 else field start first
      if kind == 1 then trailer := trailer.add number (.plain (field (start + first) second))
      else if kind == 2 then
        trailer := trailer.add number
          (.packed (field (start + first) second) (field (start + first + second) third))
      row := row + 1
  return trailer

def parameters (dict : Dict) : Filter.Parameters :=
  let number (key : String) (default : Nat) := (dict.get key).toNat?.getD default
  let isTrue (key : String) (default : Bool) := match dict.get key with
    | .bool value => value
    | _ => default
  { predictor := number "Predictor" 1, colors := number "Colors" 1, bits := number "BitsPerComponent" 8
    columns := number "Columns" 1, early := number "EarlyChange" 1
    fax := {
      mixture := (dict.get "K").toInt?.getD 0, columns := number "Columns" 1728, rows := number "Rows" 0
      isAligned := isTrue "EncodedByteAlign" false, hasEnd := isTrue "EndOfBlock" true, isBlackOne := isTrue "BlackIs1" false } }

/-- Undoes the filters of a stream whose dictionary refers to no other object. -/
def plainData? (dict : Dict) (data : ByteArray) : Option ByteArray :=
  let filters := match dict.get "Filter" with
    | .name name => #[name]
    | value => value.toItems.filterMap Object.toName?
  let settings := match dict.get "DecodeParms" with
    | .array items => items.map Object.toDict
    | value => #[value.toDict]
  filters.size.foldM (init := data) fun index _ data =>
    Filter.undo? filters[index] (parameters (settings.getD index {})) data

/-- Reads the section at the first of `pending` and every older one it leads to. -/
def readSections (data : ByteArray) (trailer : Trailer) (pending seen : List Nat) :
    (budget : Nat) → Except String Trailer
  | 0 => .error "too many cross-reference sections"
  | budget + 1 =>
    match pending with
    | [] => .ok trailer
    | position :: pending =>
      if seen.contains position then readSections data trailer pending seen budget
      else do
        let start := skipSpace data position
        let (trailer, dict) ←
          if startsWith data start "xref" then readTable data (start + 4) trailer data.size
          else
            let (_, .stream dict raw) ← readPlain data (fun _ => none) start
              | throw s!"no cross-reference section at byte {position}"
            let some rows := plainData? dict raw
              | throw "a cross-reference stream with an unknown filter"
            pure (readStream dict rows trailer, dict)
        let older := ["XRefStm", "Prev"].filterMap fun key => (dict.get key).toNat?
        readSections data (trailer.addDict dict) (older ++ pending) (position :: seen) budget

def ofFile (data : ByteArray) : Except String Trailer := do
  let some mark := findLast? data "startxref" data.size | throw "no startxref"
  let some (position, _) := natural? data (skipSpace data (mark + 9)) | throw "no position after startxref"
  readSections data {} [position] [] 10000

/-- Finds every `n g obj` by looking through the whole file, for files whose cross-references are
damaged. A later object replaces an earlier one of the same number. -/
def scan (data : ByteArray) : Trailer := Id.run do
  let mut trailer : Trailer := {}
  let mut position := 0
  while position < data.size do
    let byte := byteAt data position
    let startsToken := position == 0 || !isRegular (byteAt data (position - 1))
    if startsToken && isDigit byte then
      match objectHeader? data position with
      | some (number, _, next) =>
        trailer := { trailer with locations := trailer.locations.insert number (.plain position) }
        position := next
      | none => position := skipWhile isRegular data position
    else
      if startsToken && startsWith data position "trailer" then
        if let .ok (value, _) := object data (position + 7) then
          trailer := { trailer with dict := value.toDict.merge trailer.dict }
      position := position + 1
  return trailer

end Trailer

/-- An object stream, unpacked: the number of each object in it and where its text starts. -/
structure Container where
  data : ByteArray := .empty
  objects : Array (Nat × Nat) := #[]
deriving Inhabited

namespace Container

def ofStream (dict : Dict) (raw : ByteArray) : Container := Id.run do
  let some data := Trailer.plainData? dict raw | return {}
  let first := (dict.get "First").toNat?.getD 0
  let count := (dict.get "N").toNat?.getD 0
  let mut objects := #[]
  let mut position := 0
  for _ in [0:min count data.size] do
    let some (number, next) := natural? data (skipSpace data position) | break
    let some (offset, next) := natural? data (skipSpace data next) | break
    objects := objects.push (number, first + offset)
    position := next
  return { data, objects }

def object (container : Container) (number index : Nat) : Object :=
  let expected := container.objects[index]?.filter (·.1 == number)
  match expected.or (container.objects.find? (·.1 == number)) with
  | some (_, position) => ((Syntax.object container.data position).toOption.map (·.1)).getD .null
  | none => .null

end Container

/-- An open PDF. Each object is read the first time it is wanted. -/
structure File where
  /-- The objects as they stand in the file. -/
  objects : Std.HashMap Nat (Thunk Object)
  trailer : Dict
  /-- The numbers of its streams by the `hash` of their data. -/
  streams : Thunk (Std.HashMap UInt64 Nat) := .pure {}
  /-- Finds data that the file leaves out, by its `hash`. -/
  elsewhere? : UInt64 → Option ByteArray := fun _ => none

/-- A stream's data with its filters undone, up to the first that only an image decoder knows. -/
structure Decoded where
  data : ByteArray
  codec : Option (String × Dict) := none

namespace File

def container (data : ByteArray) (locations : Locations) (security : Option Security) (number : Nat) : Container :=
  match locations[number]? with
  | some (.plain position) =>
    match readPlain data (plainNumber? data locations) position security with
    | .ok (_, .stream dict raw) => .ofStream dict raw
    | _ => {}
  | _ => {}

def ofTrailer (data : ByteArray) (trailer : Trailer) (security : Option Security := none) : File :=
  let { locations, dict } := trailer
  let containers : Std.HashMap Nat (Thunk Container) :=
    locations.fold (init := {}) fun containers _ location =>
      match location with
      | .packed number _ =>
        if containers.contains number then containers
        else containers.insert number (.mk fun _ => container data locations security number)
      | .plain _ => containers
  let packed (number holder index : Nat) : Object := (containers.getD holder (.pure {})).get.object number index
  let number? (number : Nat) : Option Nat := match locations[number]? with
    | some (.packed holder index) => (packed number holder index).toNat?
    | _ => plainNumber? data locations number
  let objects := locations.map fun number location => .mk fun _ =>
    match location with
    | .plain position => ((readPlain data number? position security).toOption.map (·.2)).getD .null
    | .packed holder index => packed number holder index
  -- This leaves `objects` alone, which would keep a copy of all data otherwise.
  let streams := .mk fun _ => locations.fold (init := {}) fun streams number location =>
    match location with
    | .plain position => match readPlain data number? position security with
      | .ok (_, .stream _ raw) => streams.insert (hash raw) number
      | _ => streams
    | .packed .. => streams
  { objects, trailer := dict, streams }

/-- An object. If it is a stream, it has its data, wherever that is. -/
def object (file : File) (number : Nat) : Object :=
  match file.objects[number]?.map Thunk.get with
  | some (.stream dict data) => .stream dict ((dict.same?.bind file.elsewhere?).getD data)
  | some object => object
  | none => .null

/-- The data of the stream with this `hash`. -/
def stream? (file : File) (hash : UInt64) : Option ByteArray := do
  let .stream _ data := file.object (← file.streams.get[hash]?) | none
  return data

/-- Whether data that the file leaves out is nowhere to be found. -/
def lacksData (file : File) : Bool :=
  file.objects.any fun _ object => match object.get with
    | .stream dict _ => dict.same?.any fun hash => (file.elsewhere? hash).isNone
    | _ => false

/-- Follows references until something that is not one. -/
def resolve (file : File) (object : Object) : Object :=
  go 32 object
where
  go : Nat → Object → Object
    | 0, _ => .null
    | budget + 1, .ref number _ => go budget (file.object number)
    | _, object => object

/-- The value of `key` with references followed. -/
def get (file : File) (dict : Dict) (key : String) : Object :=
  file.resolve (dict.get key)

def isTrue (file : File) (dict : Dict) (key : String) : Bool :=
  (file.get dict key).isTrue

def getDict (file : File) (dict : Dict) (key : String) : Dict :=
  (file.get dict key).toDict

def getItems (file : File) (dict : Dict) (key : String) : Array Object :=
  (file.get dict key).toItems.map file.resolve

def getFloats (file : File) (dict : Dict) (key : String) : Array Float :=
  (file.getItems dict key).map (·.toFloat?.getD 0)

def catalog (file : File) : Dict :=
  file.getDict file.trailer "Root"

def hasPages (file : File) : Bool :=
  !(file.getDict file.catalog "Pages").isEmpty

/-- Whether every object the cross-references place in the file is really there. -/
def isSound (data : ByteArray) (locations : Locations) : Bool :=
  locations.fold (init := true) fun isSound number location =>
    isSound && match location with
      | .plain position => position == 0 || (objectHeader? data position).any (·.1 == number)
      | .packed .. => true

/-- Adds the objects inside object streams, which a scan does not see, and what stands in for a missing
trailer. -/
def unpack (data : ByteArray) (trailer : Trailer) (security : Option Security := none) : Trailer :=
  trailer.locations.fold (init := trailer) fun found number location =>
    match location with
    | .packed .. => found
    | .plain position =>
      match readPlain data (plainNumber? data trailer.locations) position security with
      | .ok (_, object) =>
        match (object.toDict.get "Type").toName?, object with
        | some "ObjStm", .stream dict raw =>
          let container := Container.ofStream dict raw
          container.objects.size.fold (init := found) fun index _ found =>
            found.add container.objects[index].1 (.packed number index)
        | some "XRef", .stream dict _ => found.addDict dict
        | some "Catalog", _ => found.addDict ⟨#[("Root", .ref number 0)]⟩
        | _, _ => found
      | .error _ => found

/-- An object with the references in it followed, through so many dictionaries and arrays within others. Streams leave out their data,
whether or not they do so in the file. -/
def follow (file : File) : (depth : Nat) → Object → Object
  | 0, object => object
  | depth + 1, object => match file.resolve object with
    | .dict dict => .dict (dict.map (file.follow depth))
    | .stream dict data =>
      let name := dict.same?.getD (hash data)
      .stream (((dict.without ["Length", "Same"]).map (file.follow depth)).insert "Same" name.toNat) .empty
    | .array items => .array (items.map (file.follow depth))
    | object => object

/-- What it takes to read the objects of a file, if it is encrypted. -/
def securityOf (data : ByteArray) (trailer : Trailer) : Except String (Option Security) := do
  if !trailer.dict.contains "Encrypt" then return none
  let file := ofTrailer data trailer
  let id := ((file.getItems file.trailer "ID").getD 0 .null).toBytes?.getD .empty
  return some (← Security.ofDict (file.follow 4 (file.trailer.get "Encrypt")).toDict id)

def repair (data : ByteArray) : Except String File := do
  let scanned := Trailer.scan data
  let found := unpack data scanned
  match ← securityOf data found with
  | none => return ofTrailer data found
  | security => return ofTrailer data (unpack data scanned security) security

/-- Opens a PDF. A file whose cross-references are damaged is searched for its objects instead. One that is encrypted has to
open without a password. `elsewhere?` finds data that it leaves out. -/
def ofBytes (data : ByteArray) (elsewhere? : UInt64 → Option ByteArray := fun _ => none) : Except String File := do
  let file ← match Trailer.ofFile data with
    | .ok trailer =>
      if isSound data trailer.locations then
        let file := ofTrailer data trailer (← securityOf data trailer)
        if file.hasPages then pure file else repair data
      else repair data
    | .error _ => repair data
  if !file.hasPages then throw "the file has no pages"
  return { file with elsewhere? }

/-- The filters of a stream with their settings, in the spelling of streams or of inline images. -/
def filters (file : File) (dict : Dict) : Array (String × Dict) :=
  let either (long short : String) := match file.get dict long with
    | .null => file.get dict short
    | value => value
  let filters := match either "Filter" "F" with
    | .array items => items.map file.resolve
    | .null => #[]
    | value => #[value]
  let settings := match either "DecodeParms" "DP" with
    | .array items => items.map fun item => (file.resolve item).toDict
    | value => #[value.toDict]
  filters.mapIdx fun index filter => (filter.toName?.getD "", (settings.getD index {}).map file.resolve)

/-- Undoes filters, up to the first that only an image decoder knows. -/
def undo (filters : Array (String × Dict)) (raw : ByteArray) : Decoded := Id.run do
  let mut data := raw
  for (name, settings) in filters do
    match Filter.undo? name (Trailer.parameters settings) data with
    | some out => data := out
    | none => return { data, codec := some (name, settings) }
  return { data }

/-- Undoes the filters of a stream, as far as that gives plain bytes. -/
def decode (file : File) (dict : Dict) (raw : ByteArray) : Decoded := undo (file.filters dict) raw

/-- The data of a stream object, or nothing if it is not one that gives plain bytes. -/
def streamData (file : File) (object : Object) : ByteArray :=
  match file.resolve object with
  | .stream dict raw => (file.decode dict raw).data
  | _ => .empty

end File

end Pdf
