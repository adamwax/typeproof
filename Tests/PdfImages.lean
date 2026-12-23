import Pdf.Measure
import Pdf.Reader
import Pdf.Write
import Tests.PdfDrawing
import Tests.PdfPages

/-! Images on their way into a PDF and out of it again. The PNG files are made here, and the JPEG files are `cjpeg`'s,
each beside a PNG file of what `djpeg` makes of it. -/

open Pdf Tests

/-- What a PNG file says, with every sample as a number of its own. -/
structure Raster where
  width : Nat
  height : Nat
  /-- PNG's number for how the samples of a pixel make a colour. -/
  kind : Nat
  depth : Nat
  values : Array Nat

namespace Raster

def channels (raster : Raster) : Nat := #[1, 0, 3, 1, 2, 0, 4][raster.kind]!

def value (raster : Raster) (x y channel : Nat) : Nat :=
  raster.values[(y * raster.width + x) * raster.channels + channel]!

/-- A picture of noise, except that some neighbouring pixels are the same. -/
def ofNoise (seed width height kind depth : Nat) : Raster :=
  let empty : Raster := { width, height, kind, depth, values := #[] }
  let count := width * height * empty.channels
  let bytes := noise seed (2 * count)
  let value (index : Nat) : Nat :=
    let pixel := index / empty.channels
    let pixel := if pixel % 5 == 3 then pixel - 1 else pixel
    word16 bytes (2 * (pixel * empty.channels + index % empty.channels)) % 2 ^ depth
  { empty with values := (Array.range count).map value }

/-- A picture of wide stripes, which gets very small. -/
def ofStripes (width height kind depth : Nat) : Raster :=
  let empty : Raster := { width, height, kind, depth, values := #[] }
  let perRow := width * empty.channels
  { empty with values := (Array.range (perRow * height)).map fun index => (index / perRow / 40 * 77 + index % empty.channels * 5) % 2 ^ depth }

/-- A row of samples packed into bytes. -/
def packRow (depth : Nat) (samples : Array Nat) : ByteArray :=
  if depth == 16 then samples.foldl (init := .empty) fun out sample => (out.push (sample / 256).toUInt8).push sample.toUInt8
  else
    let perByte := 8 / depth
    ⟨(Array.range ((samples.size + perByte - 1) / perByte)).map fun byte =>
      (perByte.fold (init := 0) fun place _ sum => sum * 2 ^ depth + samples.getD (byte * perByte + place) 0).toUInt8⟩

/-- Applies one of PNG's filters to a row. -/
def filterRow (kind step : Nat) (row above : ByteArray) : ByteArray :=
  let at_ (bytes : ByteArray) (index : Int) : UInt8 := if index < 0 then 0 else Syntax.byteAt bytes index.toNat
  row.size.fold (init := ByteArray.empty.push kind.toUInt8) fun index _ out =>
    let left := at_ row (index - step)
    let up := at_ above index
    let guess := match kind with
      | 0 => 0
      | 1 => left
      | 2 => up
      | 3 => ((left.toNat + up.toNat) / 2).toUInt8
      | _ => paeth left up (at_ above (index - step))
    out.push (row.get! index - guess)

/-- The rows of a pass over the image, whose pixels are `across` and `down` apart. -/
def pass (raster : Raster) (left top across down : Nat) : ByteArray := Id.run do
  let columns := (raster.width - left + across - 1) / across
  let rows := (raster.height - top + down - 1) / down
  if columns == 0 then return .empty
  let mut out := ByteArray.empty
  let mut above := ByteArray.empty
  for row in [0:rows] do
    let packed := packRow raster.depth <| (Array.range columns).flatMap fun column =>
      (Array.range raster.channels).map (raster.value (left + column * across) (top + row * down))
    out := out ++ filterRow (row % 5) (max 1 (raster.depth * raster.channels / 8)) packed above
    above := packed
  return out

def chunk (type : String) (content : ByteArray) : ByteArray :=
  Builder.bigEndian content.size 4 .empty ++ type.toUTF8 ++ content ++ Builder.bigEndian 0 4 .empty

/-- The PNG file, with chunks of its own before the pixels. The pixels come in two chunks, of whose stream the last `cut` bytes
are missing. -/
def toPng (raster : Raster) (isInterlaced : Bool) (extras : ByteArray) (cut : Nat := 0) : ByteArray :=
  let header := (Builder.bigEndian raster.height 4 (Builder.bigEndian raster.width 4 .empty))
    ++ ⟨#[raster.depth.toUInt8, raster.kind.toUInt8, 0, 0, if isInterlaced then 1 else 0]⟩
  let passes := if isInterlaced then
      [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
    else [(0, 0, 1, 1)]
  let rows := passes.foldl (init := ByteArray.empty) fun out (left, top, across, down) =>
    out ++ raster.pass left top across down
  let stream := compress rows
  let stream := stream.extract 0 (stream.size - cut)
  Png.signature ++ chunk "IHDR" header ++ extras ++ chunk "IDAT" (stream.extract 0 11)
    ++ chunk "IDAT" (stream.extract 11 stream.size) ++ chunk "IEND" .empty

/-- The pixels as red, green, blue, and alpha. `palette` has three bytes for each colour, and `clear` is what the
file says about transparency. -/
def toRgba (raster : Raster) (palette : ByteArray) (clear : Option ByteArray) : ByteArray := Id.run do
  let largest := 2 ^ raster.depth - 1
  let level (sample : Nat) : UInt8 := ((sample * 255 * 2 + largest) / (2 * largest)).toUInt8
  let mut out := ByteArray.empty
  for y in [0:raster.height] do
    for x in [0:raster.width] do
      let sample := raster.value x y
      let isClear := clear.any fun clear =>
        (List.range (if raster.kind == 2 then 3 else 1)).all fun channel => word16 clear (2 * channel) == sample channel
      let opacity : UInt8 := match raster.kind with
        | 4 => level (sample 1)
        | 6 => level (sample 3)
        | 3 => clear.elim 255 fun clear => if sample 0 < clear.size then Syntax.byteAt clear (sample 0) else 255
        | _ => if isClear then 0 else 255
      let colors : ByteArray := match raster.kind with
        | 2 | 6 => ⟨#[level (sample 0), level (sample 1), level (sample 2)]⟩
        | 3 => palette.extract (3 * sample 0) (3 * sample 0 + 3)
        | _ => ⟨#[level (sample 0), level (sample 0), level (sample 0)]⟩
      out := (out ++ colors).push opacity
  return out

end Raster

/-- A PDF of one page that shows each image once, a pixel being a point. -/
def pdfOf (images : Array (Nat × Nat × ByteArray)) : ByteArray :=
  let points (count : Nat) : Tex.Scaled := Measure.ofPixels count 72
  let marks : Array Tex.Mark := images.mapIdx fun index (width, height, _) =>
    .image (index + 1) 0 (points height) (points width) (points height)
  let images : Array Tex.PdfTex.Image := images.mapIdx fun index (_, _, data) =>
    { object := index + 1, file := s!"image {index}", data }
  (write { fonts := #[], pages := #[{ width := points 100, height := points 100, marks }],
           extras := { images, objectCount := images.size } }).pdf

def readBack (images : Array (Nat × Nat × ByteArray)) (mostUnpacked? : Option Nat := none) : Except String (Array Pdf.Image) := do
  let drawing := (← Reader.ofBytes (pdfOf images) (mostUnpacked? := mostUnpacked?)).draw 0
  if drawing.images.size != images.size then throw s!"{drawing.images.size} images instead of {images.size}"
  return drawing.images

/-- The biggest difference between bytes, and the sum of all differences. -/
def distance (first second : ByteArray) : Nat × Nat :=
  first.size.fold (init := (0, 0)) fun index _ (biggest, sum) =>
    let a := (first.get! index).toNat
    let b := (Syntax.byteAt second index).toNat
    let difference := (a - b) + (b - a)
    (max biggest difference, sum + difference)

/-- Pictures of more than one part, whose rows do not end where a part or a block does. -/
def testLargePng : TestM Unit := do
  let palette := noise 77 48
  let clear := noise 5 15
  let colors := Raster.chunk "PLTE" palette ++ Raster.chunk "tRNS" clear
  for (name, raster, extras) in [("noise", Raster.ofNoise 3 521 530 6 8, .empty), ("stripes", Raster.ofStripes 521 530 6 8, .empty),
      ("few colours", Raster.ofNoise 3 1501 1450 3 4, colors)] do
    match readBack #[(raster.width, raster.height, raster.toPng false extras)] with
    | .ok #[{ data := .rgba pixels, .. }] => check s!"a large PNG of {name}" (pixels == raster.toRgba palette clear)
    | _ => check s!"a large PNG of {name} comes back" false

/-- What an upload that broke off has of a picture is still there. -/
def testCutPng : TestM Unit := do
  for (width, height) in [(30, 40), (521, 530)] do
    let raster := Raster.ofNoise 4 width height 6 8
    let expected := raster.toRgba .empty none
    match readBack #[(width, height, raster.toPng false .empty (width * height))] with
    | .ok #[{ data := .rgba pixels, .. }] =>
      let half := expected.size / 2
      check s!"half of a PNG of {width}x{height} is shown" (pixels.size == expected.size && pixels.extract 0 half == expected.extract 0 half)
    | _ => check s!"a PNG of {width}x{height} that is cut comes back" false

/-- PNG files of every type with their size, and the pixels in them. -/
def pngCases : Array (String × Nat × Nat × ByteArray × ByteArray) := Id.run do
  let palette := noise 77 (3 * 256)
  let mut cases : Array (String × Nat × Nat × ByteArray × ByteArray) := #[]
  for (kind, depths) in [(0, [1, 2, 4, 8, 16]), (2, [8, 16]), (3, [1, 2, 4, 8]), (4, [8, 16]), (6, [8, 16])] do
    for depth in depths do
      for isInterlaced in [false, true] do
        for hasClear in (if kind < 4 then [false, true] else [false]) do
          for (width, height) in [(13, 11), (1, 1), (3, 9), (32, 5)] do
            let raster := Raster.ofNoise (cases.size + 1) width height kind depth
            let palette := palette.extract 0 (3 * 2 ^ depth)
            let clear := if !hasClear then none
              else if kind == 3 then some (noise 5 (2 ^ depth - 1))
              else some <| (Array.range raster.channels).foldl (init := .empty) fun out channel =>
                Builder.bigEndian (raster.value (width / 2) (height / 2) channel) 2 out
            let extras := (if kind == 3 then Raster.chunk "PLTE" palette else .empty)
              ++ clear.elim .empty (Raster.chunk "tRNS" ·)
            let name := s!"PNG of type {kind}, {depth} bits, {width}x{height}{if isInterlaced then ", interlaced" else ""}{if hasClear then ", with a clear colour" else ""}"
            cases := cases.push (name, width, height, raster.toPng isInterlaced extras, raster.toRgba palette clear)
  return cases

def testPng : TestM Unit := do
  match readBack (pngCases.map fun (_, width, height, png, _) => (width, height, png)) with
  | .error message => check "PNG images come back" false message
  | .ok images =>
    for (name, width, height, _, expected) in pngCases, image in images do
      match image.data with
      | .rgba pixels =>
        check name (image.width == width && image.height == height && pixels == expected)
          s!"{image.width}x{image.height}, off by {distance expected pixels}"
      | .jpeg _ | .packed _ => check name false "no pixels"

/-- The pixels of a picture once so many of them have become one. A colour counts as much as one can see of it. -/
def shrunk (width height : Nat) (pixels : ByteArray) (grain : Grain) : ByteArray := Id.run do
  let share (sum total : Nat) : UInt8 := if total == 0 then 0 else ((2 * sum + total) / (2 * total)).toUInt8
  let mut out := ByteArray.empty
  for row in [0:Picture.steps height grain.down] do
    for column in [0:Picture.steps width grain.across] do
      let mut (sums, opacity, count) := (#[0, 0, 0], 0, 0)
      for y in [row * grain.down:min height ((row + 1) * grain.down)] do
        for x in [column * grain.across:min width ((column + 1) * grain.across)] do
          let value (channel : Nat) : Nat := (pixels.get! (4 * (y * width + x) + channel)).toNat
          sums := sums.mapIdx fun channel sum => sum + value channel * value 3
          opacity := opacity + value 3
          count := count + 1
      out := (sums.foldl (init := out) fun out sum => out.push (share sum opacity)).push (share opacity count)
  return out

/-- The same pixels, except that clear ones have no colour. -/
def visible (pixels : ByteArray) : ByteArray :=
  (pixels.size / 4).fold (init := .empty) fun pixel _ out =>
    out ++ if pixels.get! (4 * pixel + 3) == 0 then .mk #[0, 0, 0, 0] else pixels.extract (4 * pixel) (4 * pixel + 4)

/-- Whether an image that was left packed has these pixels, or as many less of them as one asks for. -/
def isPacked (image : Pdf.Image) (width height : Nat) (pixels : ByteArray) (grain : Grain) : Bool :=
  let grain := min grain { across := width, down := height }
  let unpacked? := match image.data with
    | .packed packed => packed.unpack? grain
    | _ => none
  match unpacked? with
  | some (.pixels raster) =>
    raster.width == Picture.steps width grain.across && raster.height == Picture.steps height grain.down
      && raster.extent == (width.toFloat / grain.across.toFloat, height.toFloat / grain.down.toFloat)
      && visible raster.data == visible (if grain == ({} : Grain) then pixels else shrunk width height pixels grain)
  | _ => false

/-- A picture that is only unpacked when someone wants to see it looks the same then. -/
def testPacked : TestM Unit := do
  let grains : Array Grain := #[{}, { across := 3, down := 2 }, { across := 7, down := 64 }]
  let large := [Raster.ofNoise 3 521 530 6 8, Raster.ofNoise 3 1501 700 2 8, Raster.ofStripes 521 530 6 8].toArray.map fun raster =>
    (s!"large PNG of type {raster.kind}", raster.width, raster.height, raster.toPng false .empty, raster.toRgba .empty none)
  let cases := pngCases ++ large
  match readBack (cases.map fun (_, width, height, png, _) => (width, height, png)) (some 0) with
  | .error message => check "PNG images stay packed" false message
  | .ok images =>
    for (name, width, height, _, expected) in cases, image in images do
      for grain in grains do
        check s!"{name}, unpacked later, {grain.across} by {grain.down} pixels in one" (isPacked image width height expected grain)

/-- The same for a page with every kind of image that a PDF can have. -/
def testPackedPage : TestM Unit := do
  let (file, sheets) ← featureBook
  let some page := sheets.findIdx? (·.name == "images") | check "there is a page of images" false
  let read (mostUnpacked? : Option Nat) : IO (Array Pdf.Image) :=
    return ((← IO.ofExcept (Reader.ofBytes file (mostUnpacked? := mostUnpacked?))).draw page).images
  for image in ← read none, packed in ← read (some 0), index in [0:100] do
    match image.data with
    | .rgba pixels => for grain in [{}, { across := 2, down := 2 }] do
      check s!"image {index} of the page of images, unpacked later, {grain.across} by {grain.down} pixels in one"
        (isPacked packed image.width image.height pixels grain)
    | _ => check s!"image {index} of the page of images has pixels" false
  check "a small one is unpacked at once" ((← read (some 64)).all fun image => !image.data matches .packed _)

def testJpeg : TestM Unit := do
  for entry in ← System.FilePath.readDir "Tests/data/jpeg" do
    if entry.path.extension != some "jpg" then continue
    let data ← IO.FS.readBinFile entry.path
    let expected ← match Png.ofBytes (← IO.FS.readBinFile (entry.path.withExtension "png")) with
      | .ok png => pure png
      | .error message => throw (.userError message)
    match Jpeg.decode data, readBack #[(expected.width, expected.height, data)] with
    | .ok samples, .ok #[image] =>
      let (biggest, sum) := distance expected.samples samples.data
      check s!"{entry.fileName} decodes as djpeg would"
        (samples.data.size == expected.samples.size && biggest ≤ 3 && sum * 20 ≤ samples.data.size) s!"{biggest}, {sum}"
      let isKept := match image.data with | .jpeg file => file == data | .rgba _ | .packed _ => false
      check s!"{entry.fileName} reaches the viewer as it is, unless it has four inks" (isKept == (samples.components != 4))
      let later? := (readBack #[(expected.width, expected.height, data)] (some 0)).toOption.bind (·[0]?)
      let isSame := match later?, image.data with
        | some later, .rgba pixels => isPacked later expected.width expected.height pixels { across := 2, down := 3 }
        | some { data := .packed packed, .. }, .jpeg file => match packed.unpack? {} with
          | some (.jpeg same width height) => same == file && width == expected.width && height == expected.height
          | _ => false
        | _, _ => false
      check s!"{entry.fileName} looks the same if it is unpacked later" isSame
    | .error message, _ => check s!"{entry.fileName} decodes" false message
    | _, .error message => check s!"{entry.fileName} survives the PDF" false message
    | _, _ => check s!"{entry.fileName} is shown once" false

/-- Browsers heed what a camera notes in a JPEG file, and the profile inside, so what reaches them has only the profile that
the PDF gives. -/
def testNotes : TestM Unit := do
  let data ← IO.FS.readBinFile "Tests/data/jpeg/color420.jpg"
  let segment (marker : UInt8) (content : String) : ByteArray :=
    ⟨#[0xff, marker, 0, (content.utf8ByteSize + 2).toUInt8]⟩ ++ content.toUTF8
  let first := 4 + word16 data 4
  let noted := data.extract 0 first ++ segment 0xe1 "Exif\x00\x00a camera's notes" ++ segment 0xe2 "ICC_PROFILE\x00\x01\x01another profile"
    ++ data.extract first data.size
  let { width, height, .. } ← match Jpeg.readHeader data with
    | .ok header => pure header
    | .error message => throw (.userError message)
  let viewed (space : String) : Option ByteArray := do
    let resources := "/Resources << /XObject << /Photo 20 0 R >> >>"
    let photo := stream 20 s!"/Type /XObject /Subtype /Image /Width {width} /Height {height} /BitsPerComponent 8 /Filter /DCTDecode
      /ColorSpace {space}" noted
    let reader ← (Reader.ofBytes (fileOf ((book #[("200 0 0 200 50 50 cm /Photo Do", resources)]).push photo ++ profiles))).toOption
    match (reader.draw 0).images with
    | #[{ data := .jpeg file, .. }] => some file
    | _ => none
  check "a photo reaches the viewer without its camera's notes and profile" (viewed "/DeviceRGB" == some data)
  let profile := (viewed "114 0 R").bind Sketch.profileOf?
  check "a photo reaches the viewer with the profile that the PDF gives" (profile.isSome && profile == (do
    let (_, body) ← profiles.find? (·.1 == 112)
    let start ← find? body "stream\n" 0
    return body.extract (start + 7) (body.size - 10)))

def main : IO UInt32 := runTests do
  testPng
  testPacked
  ifInstalled ["lmroman10-regular.otf"] "images on a page that are unpacked later" testPackedPage
  testLargePng
  testCutPng
  testJpeg
  testNotes
