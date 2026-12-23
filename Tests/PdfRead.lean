import Pdf.Deflate
import Pdf.Measure
import Pdf.Reader
import Tests.PdfDrawing
import Tests.PdfFile
import Tests.PdfPages
import Tests.PdfSupport

/-! Files made by hand that use what a PDF may contain, and damaged ones. -/

open Pdf Tests

/-! ## Finding a page and its content -/

/-- Draws a red box, 30 points wide and 40 high, whose bottom left corner is at (10, 20). -/
def boxContent : String := "1 0 0 rg 10 20 30 40 re f"

def redBoxes (drawing : Drawing) : Array Rectangle := drawing.commands.filterMap fun command =>
  match command with
  | .fill path _ (.solid color) => if color == { red := 1 } then some path.bounds else none
  | _ => none

def isNear (a b : Rectangle) : Bool :=
  let close (a b : Float) : Bool := (a - b).abs < 1e-6
  close a.left b.left && close a.low b.low && close a.right b.right && close a.high b.high

/-- What is wrong with a file that should have one page of 300 points each way showing the red box and nothing else. -/
def faultOf (file : ByteArray) : Option String :=
  match Reader.ofBytes file with
  | .error message => some message
  | .ok reader =>
    let drawing := reader.draw 0
    let expected : Rectangle := { left := 10, low := 240, right := 40, high := 280 }
    if reader.pages.size != 1 then some s!"{reader.pages.size} pages"
    else match redBoxes drawing with
      | #[box] =>
        if !isNear box expected then some s!"{repr box}"
        else if drawing.commands.size != 1 then some s!"{drawing.commands.size} commands" else none
      | boxes => some s!"{boxes.size} boxes"

def checkBox (name : String) (file : ByteArray) : TestM Unit := do
  let fault := faultOf file
  check name fault.isNone (fault.getD "")

/-- The red box, then a comment long enough to fill the tables of LZW and Flate several times. -/
def longContent : ByteArray :=
  let letters := (noise 7 12000).data.map fun byte => 65 + byte % 26
  let content := boxContent.toUTF8 ++ "\n%aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".toUTF8 ++ ⟨letters⟩
  content ++ ⟨.replicate (40 - content.size % 40) 32⟩

/-- The red box, then a comment that is a disc with a hole, as a picture of 72 by 17 dots in each kind of fax code. The data
come from libtiff. -/
def faxes : List (String × String × ByteArray) :=
  [("fax codes in two dimensions", -1,
    "2f9845d1fcf23f9e47a2e8be5e2ebf7565d7bdb63f0821f5d22e8102d24832872a2082511111111111111116418654d41ad2402b4103a21941ba0837
    fbd58612831053506b4830ca8c004004"),
  ("fax codes in one dimension", 0,
    "0017e13aff97fcba74fbceb0005f84ff2fdd47cbf7dfe58002f8eafe5d3a7dd0e9d76fe21d42743a001dcc004186528001a83593800900ada000d009
    1000330ca0c307001f031583d0007c0c560f40019817ac10e0034030183a00048056d0006a0d64e0020c3294000ee6"),
  ("fax codes in both", 4,
    "001bf09d7fcbfe5d3a7de758002fbab2ebdedb1e0037c757f2e9d3ee874ebb7f10ea13a1d00084444444444444445800c1865280011a835a00320
    15b40010207001cc32830c1c004820dc007e062b07a0009ea003a0180c1d00020620a003a835938008830ca800f73")].map fun (name, mixture, digits) =>
    (name, s!"/Filter /CCITTFaxDecode /DecodeParms << /K {(mixture : Int)} /Columns 72 /BlackIs1 true >>", Filter.asciiHex digits.toUTF8)

def testFilters : TestM Unit := do
  let long := longContent
  let samples := long.data.map (·.toNat)
  let nibbles := long.data.flatMap fun byte => #[byte.toNat / 16, byte.toNat % 16]
  let words := (Array.range (long.size / 2)).map fun index => 256 * samples[2 * index]! + samples[2 * index + 1]!
  let parameters (predictor columns colors bits : Nat) : String :=
    s!"/DecodeParms << /Predictor {predictor} /Columns {columns} /Colors {colors} /BitsPerComponent {bits} >>"
  let cases : List (String × String × ByteArray) := [
    ("no filter", "", long),
    ("ASCIIHex", "/Filter /ASCIIHexDecode", hex long),
    ("ASCII85", "/Filter /ASCII85Decode", ascii85 (long ++ "   ".toUTF8)),
    ("run lengths", "/Filter /RunLengthDecode", runLength long),
    ("LZW", "/Filter /LZWDecode", lzw long 1),
    ("LZW whose codes grow late", "/Filter /LZWDecode /DecodeParms << /EarlyChange 0 >>", lzw long 0),
    ("Flate", "/Filter /FlateDecode", compress long),
    ("two filters", "/Filter [/ASCII85Decode /FlateDecode]", ascii85 (compress long)),
    ("a predictor of one filter among two", s!"/Filter [/ASCIIHexDecode /LZWDecode] /DecodeParms [null << /Predictor 12 /Columns 40 >>]",
      hex (lzw (pngFilters long 40 1) 1)),
    ("PNG's predictors", s!"/Filter /FlateDecode {parameters 15 40 1 8}", compress (pngFilters long 40 1)),
    ("PNG's predictors on pixels", s!"/Filter /FlateDecode {parameters 10 5 4 16}", compress (pngFilters long 40 8)),
    ("TIFF's predictor", s!"/Filter /LZWDecode {parameters 2 40 1 8}", lzw (tiffDifferences samples 40 1 8) 1),
    ("TIFF's predictor on pixels", s!"/Filter /FlateDecode {parameters 2 10 4 8}", compress (tiffDifferences samples 10 4 8)),
    ("TIFF's predictor on half bytes", s!"/Filter /FlateDecode {parameters 2 20 4 4}", compress (tiffDifferences nibbles 20 4 4)),
    ("TIFF's predictor on pairs of bytes", s!"/Filter /FlateDecode {parameters 2 5 4 16}", compress (tiffDifferences words 5 4 16))]
  for (name, entries, data) in cases ++ faxes do
    let parts := (book #[("", "")]).pop.push (stream 11 entries data)
    checkBox s!"a content stream with {name} can be read" (fileOf parts)

/-- A cross-reference stream whose rows give the kind of each object in one byte, then two numbers in two each. -/
def crossReferences (number : Nat) (rows : Array (Nat × Nat × Nat × Nat)) (entries : String) : Part :=
  let index := rows.foldl (init := "") fun index (number, _) => s!"{index} {number} 1"
  let data := packBits (rows.flatMap fun (_, kind, second, third) => #[(kind, 8), (second, 16), (third, 16)])
  stream number s!"/Type /XRef /Size 1000 /W [1 2 2] /Index [{index}] {entries}" data

/-- An object stream. -/
def container (number : Nat) (parts : Array Part) : Part :=
  let (index, contents) := parts.foldl (init := ("", ByteArray.empty)) fun (index, contents) (number, body) =>
    (s!"{index}{number} {contents.size} ", contents ++ body.push 10)
  stream number s!"/Type /ObjStm /N {parts.size} /First {index.utf8ByteSize}" (index.toUTF8 ++ contents)

/-- A file whose dictionaries are all in an object stream, with `more` there. `isHybrid` adds a table that knows nothing of them. -/
def packedFile (isHybrid : Bool) (content : Part := stream 11 "" boxContent.toUTF8) (more : Array Part := #[]) : ByteArray :=
  let plain := (book #[("", "")]).pop ++ more
  let (out, places) := append #[content, container 20 plain]
  let rows := places.map fun (number, offset) => (number, 1, offset, 0)
  let packed := plain.mapIdx fun index (number, _) => (number, 2, 20, index)
  if isHybrid then
    let (last, _) := append #[crossReferences 21 packed ""] out
    close last places s!"/XRefStm {out.size}"
  else
    let (last, _) := append #[crossReferences 21 (rows ++ packed) "/Root 1 0 R"] out
    last ++ s!"startxref\n{out.size}\n%%EOF\n".toUTF8

/-- Replaces the first place where some bytes stand. -/
def replaceFirst (file : ByteArray) (old new : String) : ByteArray :=
  match find? file old 0 with
  | some position => file.extract 0 position ++ new.toUTF8 ++ file.extract (position + old.utf8ByteSize) file.size
  | none => file

def refuses (file : ByteArray) (message : String) : Bool :=
  match Reader.ofBytes file with
  | .error found => found == message
  | .ok _ => false

def testStructure : TestM Unit := do
  let parts := book #[(boxContent, "")]
  let plain := fileOf parts
  let before (word : String) : ByteArray := plain.extract 0 ((find? plain word 0).getD 0)
  let withPart (number : Nat) (body : String) : ByteArray :=
    fileOf (parts.map fun (other, content) => if other == number then part number body else (other, content))
  let updated : ByteArray :=
    let old := fileOf ((book #[("0 0 1 rg 0 0 300 300 re f", "")]))
    let start := ((findLast? old "xref\n0 1" old.size).getD 0)
    let (out, places) := append #[stream 11 "" boxContent.toUTF8] old
    close out places s!"/Prev {start}"
  let cases : List (String × ByteArray) := [
    ("a table", plain),
    ("its objects in another order", fileOf parts.reverse),
    ("an object that was replaced later", updated),
    ("object streams", packedFile false),
    ("object streams for readers that know them, and a table for others", packedFile true),
    ("a length that another object holds",
      fileOf (parts.pop.push (11, s!"<< /Length 12 0 R >>\nstream\n{boxContent}\nendstream".toUTF8) |>.push (part 12 s!"{boxContent.length}"))),
    ("a length that is too short", withPart 11 s!"<< /Length 3 >>\nstream\n{boxContent}\nendstream"),
    ("a length that is too long", withPart 11 s!"<< /Length 3000 >>\nstream\n{boxContent}\nendstream"),
    ("no length", withPart 11 s!"<< >>\nstream\r\n{boxContent}\r\nendstream"),
    ("something before its header", "HTTP/1.1 200 OK\r\n\r\n".toUTF8 ++ plain),
    ("a table that is a few bytes off", replaceFirst plain "%PDF-1.7\n" "%PDF-1.7\n%more\n"),
    ("no table", before "xref"),
    ("no trailer", before "trailer"),
    ("no word for where its table is", before "startxref"),
    ("object streams but a wrong start", replaceFirst (packedFile false) "startxref\n" "startxref\n9"),
    ("half an object at its end", before "xref" ++ "99 0 obj\n<< /Kids [".toUTF8),
    ("content in pieces", fileOf ((parts.map fun (number, body) =>
      if number == 10 then part 10 "<< /Type /Page /Parent 2 0 R /Contents [12 0 R 13 0 R 14 0 R] >>" else (number, body))
      ++ #[stream 12 "" "1 0 0 rg 10".toUTF8, stream 13 "" "20 30".toUTF8, stream 14 "" "40 re f".toUTF8])),
    ("a page tree that leads back to itself",
      withPart 2 "<< /Type /Pages /Kids [2 0 R 10 0 R 2 0 R 10 0 R] /Count 4 /MediaBox [0 0 300 300] >>"),
    ("stray brackets", withPart 10 "<< ] /Type /Page ) /Parent 2 0 R } /Contents [11 0 R ) ] >>"),
    ("a dictionary that is never closed", withPart 10 "<< /Type /Page /Parent 2 0 R /Contents 11 0 R"),
    ("powers of ten", fileOf (parts.pop.push (stream 11 "" "1 0 0 rg 1e1 .2E+2 300e-1 40 re f".toUTF8))),
    ("content that ends early", fileOf (parts.pop.push (stream 11 "" (boxContent ++ " q 5 5 m (never closed").toUTF8))),
    ("operators nobody knows", fileOf (parts.pop.push (stream 11 "" ("BX 3 (x) nonsense EX /Tag BMC " ++ boxContent ++ " EMC").toUTF8))),
    ("escapes in names", fileOf ((book #[("/Fo#72m Do", "/Resources << /XObject << /F#6Frm 20 0 R >> >>")]).push
      (stream 20 "/Type /XObject /Subtype /Form" boxContent.toUTF8)))]
  for (name, file) in cases do
    checkBox s!"a file with {name} can be read" file
  let data := s!"{boxContent}\r".toUTF8
  let packed := packedFile false (11, "<< /Length 12 0 R >>\nstream\n".toUTF8 ++ data ++ "endstream".toUTF8) #[part 12 s!"{data.size}"]
  let found := (File.ofBytes packed).toOption.map (·.streamData (.ref 11 0))
  check "a line end is part of a stream if the length in an object stream says so" (found.any (·.toList == data.toList))
  check "what is not a PDF is refused" (refuses "<!DOCTYPE html><html></html>".toUTF8 "the file has no pages")
  check "nothing is refused" (refuses .empty "the file has no pages")

/-- The ways to encrypt a file that opens without a password. Each has entries for the `Encrypt` dictionary, and what qpdf makes of
a color and of the content that fills the box with it. -/
def ciphers : List (String × String × String × String) :=
  let named (method : String) : String := s!"/CF << /StdCF << /CFM /{method} >> >> /StmF /StdCF /StrF /StdCF"
  [("RC4 and a key of 40 bits",
    "/V 1 /R 2 /O <c92422687facee686e373f10b5c7d04738053152f7e2ee30e11c69ec442576ab> \
      /U <adb43c8d5c0a904ecd6878928abf0a1ef65fa75e1632b2134005fa3b1d844c68>",
    "4971f9", "0c3cb6acf78584cf0030fc217ec9d5c04f8b8968759fc5e9299f65"),
  ("RC4 and a key of 128 bits",
    "/V 2 /R 3 /Length 128 /O <566fa873ee33c797cd3b904fdadf814afa34df9a38f6ed41b984e2c6da2aa6f5> \
      /U <60cb14e897d58381f951427876a780410122456a91bae5134273a6db134c87c4>",
    "f18365", "23a4d11620eb1054b6c0433cdfbc80130d32e25e83371fdfc2bcb0"),
  ("RC4 in a named filter, but plain metadata",
    s!"/V 4 /R 4 {named "V2"} /EncryptMetadata false /O <566fa873ee33c797cd3b904fdadf814afa34df9a38f6ed41b984e2c6da2aa6f5> \
      /U <f0f7c87fb23817126b08c0e97fa3e2df0122456a91bae5134273a6db134c87c4>",
    "f613c1", "dc233e98ae88ece7b4bc12c0de7952773d02d672253c5086115767"),
  ("AES and a key of 128 bits",
    s!"/V 4 /R 4 {named "AESV2"} /O <566fa873ee33c797cd3b904fdadf814afa34df9a38f6ed41b984e2c6da2aa6f5> \
      /U <60cb14e897d58381f951427876a780410122456a91bae5134273a6db134c87c4>",
    "0e1c2a38465462707e8c9aa8b6c4d2e0b8098f6997598ceee633bbb445383aff",
    "0e1c2a38465462707e8c9aa8b6c4d2e09093c67bfb838f8166d38bc9168a0d6cea39d5b72287171d4b297ff4dff9a9ae"),
  ("AES and a key of 256 bits",
    s!"/V 5 /R 5 {named "AESV3"} /UE <3820d63dc3d7cf59dc0bdb8608c15898125dc1eb6e9da09bfd21065875f9aa04> \
      /U <588caf0dad08359e6f4a5cb49a8a31eaa4d747eb1b99df3352bef2fb2c60b9fb0580a39fa8ea58e860abd0a1e5bc643a>",
    "0e1c2a38465462707e8c9aa8b6c4d2e0ea0f1d87873d8b07d14a2b58a6788e56",
    "0e1c2a38465462707e8c9aa8b6c4d2e006d519895cae093369a4cd49303d7dc6cb419b0b7b4f214fd9a0dab979f34780"),
  ("the encryption of PDF 2.0",
    s!"/V 5 /R 6 {named "AESV3"} /UE <6b7cbb8ec4508554cf18ae9bd622f4575461bcc03205aeadc196397f04262123> \
      /U <26385a9ba4c3efea8fa6206548687da9aacf42ed2c9a7407b1f1af263b6eb652c5eea9efcda6df7cac58c07b6abb5173>",
    "0e1c2a38465462707e8c9aa8b6c4d2e07742b5f054bcf1c69addf451c979b110",
    "0e1c2a38465462707e8c9aa8b6c4d2e0c339b998338d982f7748ec479cdb81d9dc4f6cde8239f290d1e27696835a912a"),
  ("the encryption of PDF 2.0 and no password for its owner alone",
    s!"/V 5 /R 6 {named "AESV3"} /OE <fbe62fc2d79106a4d82f692286a3b2528cb499987d17895c048627243ffee328> \
      /O <f9da35b946d159eb1838a3d3bd7f5110d78112f289a6de9e6b0e8ce330423783ca4ab19deb3e5d6b4b628e8a81d06284> \
      /U <e8c50400a6c2732717ff68042c739878a8d04d6c4b9abf2beb769cdaa92d6e153395648b20c6713b030c0f994ea64de6>",
    "0e1c2a38465462707e8c9aa8b6c4d2e0c32d4144a784cc7d2753a714b9bc887f",
    "0e1c2a38465462707e8c9aa8b6c4d2e032358302863ba7b997b14e455a51df6ec03528f25e4a30250fc7248720c92172"),
  ("a key that is too short for its version",
    s!"/V 4 /R 4 /Length 40 {named "V2"} /O <000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f> \
      /U <d7c08acabf6264bdc08e4dc944d42f6f00000000000000000000000000000000>",
    "4b5f3d", "3599deff7b8af26fbe2461c591f1957cd30c2b334c1cc5a3bdfcdd")]

/-- The red box in an encrypted file, given the entries of its `Encrypt` dictionary, its color and its content. -/
def encrypted (entries color : String) (content : Part) : ByteArray :=
  fileOf #[part 1 "<< /Type /Catalog /Pages 2 0 R >>", part 2 "<< /Type /Pages /Kids [3 0 R] /Count 1 /MediaBox [0 0 300 300] >>",
    part 3 s!"<< /Type /Page /Parent 2 0 R /Contents 4 0 R /Resources << /ColorSpace << /I [/Indexed /DeviceRGB 0 <{color}>] >> >> >>",
    content] s!"/ID [<00112233445566778899aabbccddeeff>] /Encrypt << /Filter /Standard /P -4 {entries} >>"

def testEncryption : TestM Unit := do
  for (name, entries, color, content) in ciphers do
    let content := stream 4 "" (Filter.asciiHex content.toUTF8)
    checkBox s!"a file with {name} can be read" (encrypted entries color content)
    check s!"a file with {name} and a password is refused"
      (refuses (encrypted (entries.replace "/U <" "/U <00") color content) "the file opens only with a password")
    if entries.contains "/CF" then
      checkBox s!"a stream in a file with {name} can go without"
        (encrypted entries color (stream 4 "/Filter /Crypt" "/I cs 0 sc 10 20 30 40 re f".toUTF8))
  check "a file that is encrypted in an unknown way is refused"
    (refuses (fileOf (book #[(boxContent, "")]) "/Encrypt << /Filter /Standard >>") "the file is encrypted in an unknown way")

/-- Boxes of a page, and where the red box lands on it. -/
def testBoxes : TestM Unit := do
  let cases : List (String × Float × Float × Rectangle) := [
    ("/MediaBox [0 0 200 100]", 200, 100, { left := 10, low := 40, right := 40, high := 80 }),
    ("/MediaBox [200 100 0 0]", 200, 100, { left := 10, low := 40, right := 40, high := 80 }),
    ("/MediaBox [-10 -10 190 90]", 200, 100, { left := 20, low := 30, right := 50, high := 70 }),
    ("/MediaBox [0 0 200 100] /CropBox [5 10 105 95]", 100, 85, { left := 5, low := 35, right := 35, high := 75 }),
    ("/MediaBox [0 0 200 100] /CropBox [5 10 500 500]", 195, 90, { left := 5, low := 40, right := 35, high := 80 }),
    ("/MediaBox [0 0 200 100] /Rotate 90", 100, 200, { left := 20, low := 10, right := 60, high := 40 }),
    ("/MediaBox [0 0 200 100] /Rotate 180", 200, 100, { left := 160, low := 20, right := 190, high := 60 }),
    ("/MediaBox [0 0 200 100] /Rotate 270", 100, 200, { left := 40, low := 160, right := 80, high := 190 }),
    ("/MediaBox [0 0 200 100] /Rotate -90", 100, 200, { left := 40, low := 160, right := 80, high := 190 }),
    ("/MediaBox [0 0 200 100] /UserUnit 2", 400, 200, { left := 20, low := 80, right := 80, high := 160 }),
    ("/Parent 2 0 R", 300, 300, { left := 10, low := 240, right := 40, high := 280 }),
    ("", 612, 792, { left := 10, low := 732, right := 40, high := 772 })]
  for (entries, width, height, expected) in cases do
    let parts := (book #[(boxContent, "")]).map fun (number, body) =>
      if number == 10 then part 10 s!"<< /Type /Page /Contents 11 0 R {entries} >>" else (number, body)
    match Reader.ofBytes (fileOf (if entries.isEmpty then parts.map fun (number, body) =>
      if number == 2 then part 2 "<< /Type /Pages /Kids [10 0 R] /Count 1 >>" else (number, body) else parts)) with
    | .error message => check s!"a page with {entries} can be read" false message
    | .ok reader =>
      let drawing := reader.draw 0
      let boxes := redBoxes drawing
      check s!"a page with {entries} has its size" (drawing.width == width && drawing.height == height)
        s!"{drawing.width} x {drawing.height}"
      check s!"a page with {entries} has its content in place" (boxes.size == 1 && isNear (boxes.getD 0 default) expected) s!"{repr boxes}"

/-- How large a page is for TeX that a document includes, and the corners of its box, or why it cannot be included. pdfTeX says
the same. -/
def testIncludedBoxes : TestM Unit := do
  let cases : List (String × Tex.PdfTex.PageBox × Except String (List Float)) := [
    ("", .crop, .ok [300, 200, 0, 0, 300, 200]),
    ("/CropBox [10 20 110 80]", .media, .ok [300, 200, 0, 0, 300, 200]),
    ("/CropBox [10 20 110 80]", .trim, .ok [100, 60, 10, 20, 110, 80]),
    ("/CropBox [10 20 110 80] /Rotate 90", .crop, .ok [60, 100, 10, 20, 110, 80]),
    ("/CropBox [100 100 400 500]", .crop, .ok [200, 100, 100, 100, 300, 200]),
    ("/CropBox [10 20 110]", .crop, .ok [300, 200, 0, 0, 300, 200]),
    ("/CropBox [400 400 500 500]", .crop, .error "invalid image dimensions"),
    ("/CropBox [10 20 110 80] /ArtBox [10 20 10 80]", .art, .error "invalid image dimensions")]
  for (entries, box, expected) in cases do
    let found := (measure (fileOf (book #[(boxContent, s!"/MediaBox [0 0 300 200] {entries}")])) (.number 1) box).map
      fun { width, height, corners, .. } => #[width, height] ++ corners
    let isRight := match found, expected with
      | .ok found, .ok expected => found.toList == expected.map Measure.ofPoints
      | .error found, .error expected => found == expected
      | _, _ => false
    check s!"a page with {entries} is included as large as it is" isRight s!"{repr found}"

/-- Lengths in PDF points that are half-way between two of TeX's, and what pdfTeX makes of them. -/
def testHalfway : TestM Unit := do
  for (width, height, expected) in [("1776.3", "1675.47", #[116848143, 110215363]), ("1876.3", "1196.991", #[123426319, 78740173]),
      ("2389.972", "2701.3", #[157216560, 177696272])] do
    let found := (measure (fileOf (book #[(boxContent, s!"/MediaBox [0 0 {width} {height}]")])) (.number 1) .media).map
      fun { width, height, .. } => #[width, height]
    check s!"a page of {width} by {height} is as large as in pdfTeX" (found.toOption == some expected) s!"{repr found}"

/-- The names that ZapfDingbats has for its signs say nothing in other fonts. In TeX's fonts made of pixels they are those of codes. -/
def testSigns : TestM Unit := do
  for (font, glyph, expected) in [("Type1 /BaseFont /ZapfDingbats", "a11", "\u261b"), ("Type1 /BaseFont /LCIRCLE10", "a11", ""),
      ("Type3", "a65", "A"), ("Type3", "a11", "")] do
    let resources := s!"/Resources << /Font << /F << /Type /Font /Subtype /{font} /Encoding << /Differences [65 /{glyph}] >> >> >> >>"
    let reader ← IO.ofExcept (Reader.ofBytes (fileOf (book #[("BT /F 10 Tf (A) Tj ET", resources)])))
    let text := String.join ((reader.draw 0).text.map (·.text)).toList
    check s!"{glyph} of {font} has the right text" (text == expected) text
  let names := [("memfinal", "ם"), ("kaffinalqamats", "ָך"), ("shinshindotdagesh", "ּׁש"), ("qibuts2", "ֻ"), ("alefwithhamzaaboveisolated", "أ"), ("lamwithaleffinal", "ال"),
    ("arabickaffinal", "ك"), ("fathah", "َ"), ("arabicindicdigitone", "١"), ("arabicquestionmark", "؟"), ("lameda", ""), ("a1", "")]
  for (name, expected) in names do
    let found := (Spelling.named? name).elim "" Spelling.ofGlyph
    check s!"{name} stands for the right letters" (found == expected) s!"{found.toList.map (·.toNat)}"

/-- The next version of a file takes a font over if nothing has changed in it, also not in what it refers to. -/
def testKnownFonts : TestM Unit := do
  let reader (width widths : Nat) (fonts : Std.HashMap UInt64 Face := {}) : IO Reader :=
    let font := s!"<< /Type /Font /Subtype /Type1 /BaseFont /Own /FirstChar 65 /LastChar 65 /Widths {widths} 0 R >>"
    let parts := (book #[("BT /F 10 Tf (A) Tj ET", s!"/Resources << /Font << /F {widths + 1} 0 R >> >>")]) ++
      #[part widths s!"[{width}]", part (widths + 1) font]
    IO.ofExcept (Reader.ofBytes (fileOf parts) { fonts })
  let widthsIn (reader : Reader) : List Float := ((reader.draw 0).text.map (·.width)).toList
  let known := (← reader 500 20).fontsOf [0]
  let wide := (← reader 900 20).face (.ref 21 0)
  -- With another face in its place, one can tell whether it was taken.
  let known := known.map fun _ _ => wide
  for (name, width, widths, expected) in [("the next version takes over a font", 500, 20, 0.9),
      ("also if its objects have other numbers", 500, 30, 0.9), ("but not if it has other widths", 700, 20, 0.7)] do
    let found := widthsIn (← reader width widths known)
    check name (found == [expected]) s!"{found}"

/-- A page can come in a file of its own. Its links lead where they do in the whole document. -/
def testLonePage : TestM Unit := do
  let link (destination : String) : String := s!"<< /Type /Annot /Subtype /Link /Rect [10 10 20 20] /Dest {destination} >>"
  let elsewhere? (name : String) : Option LinkTarget := if name == "far" then some (.page 7 (some 30)) else none
  let links : List (String × String × Option LinkTarget) := [
    ("a name on another page", "(far)", some (.page 7 (some 30))), ("a name on this one", "/here", some (.page 5 (some 50))),
    ("another page by its number", "[4 /XYZ 0 100 null]", some (.page 4 (some 200))), ("this page", "[10 0 R /Fit]", some (.page 5 none)),
    ("a name that is nowhere", "(gone)", none)]
  for (name, destination, expected) in links do
    let parts := (book #[("", s!"/Annots [{link destination}]")]).set! 0
      (part 1 "<< /Type /Catalog /Pages 2 0 R /Dests << /here [10 0 R /XYZ 0 250 null] >> >>")
    let reader ← IO.ofExcept (Reader.ofBytes (fileOf parts) {} { index := 5, named? := elsewhere? })
    let found := ((reader.draw 0).links[0]?).map (·.target)
    check s!"a link leads to {name}" (found == expected) (reprStr found)

/-- A page can leave out data that another file has. It is read as if it had that. -/
def testSharedData : TestM Unit := do
  let file (first : Nat) (put : Nat → String → ByteArray → Part) : ByteArray :=
    let resources := s!"/Resources << /Font << /F {first} 0 R >> /XObject << /Figure {first + 2} 0 R /Photo {first + 3} 0 R >> >>"
    fileOf <| book #[("BT /F 10 Tf (A) Tj ET /Figure Do /Photo Do", resources)] ++ #[
      part first s!"<< /Type /Font /Subtype /Type1 /BaseFont /Own /FirstChar 65 /LastChar 65 /Widths [500] /ToUnicode {first + 1} 0 R >>",
      put (first + 1) "" "1 beginbfchar <41> <0416> endbfchar".toUTF8,
      put (first + 2) s!"/Subtype /Form /BBox [0 0 90 90] /Resources << /Font << /F {first} 0 R >> >>" "BT /F 9 Tf (AA) Tj ET".toUTF8,
      put (first + 3) "/Subtype /Image /Width 2 /Height 1 /BitsPerComponent 8 /ColorSpace /DeviceRGB" (.mk #[255, 0, 0, 0, 0, 255])]
  let whole ← IO.ofExcept (Reader.ofBytes (file 20 stream))
  let without (number : Nat) (entries : String) (data : ByteArray) : Part := stream number s!"{entries} /Same {hash data}" .empty
  let page ← IO.ofExcept (Reader.ofBytes (file 40 without) {} { stream? := whole.file.stream? })
  let look (reader : Reader) : Array Command × Array TextSpan × Array UInt64 :=
    let { commands, text, images, .. } := reader.draw 0
    (commands, text, images.map (·.name))
  check "a page that leaves out data looks the same" (look page == look whole) (reprStr (look page))
  check "its fonts are known by the same names" ((page.fontsOf [0]).keys == (whole.fontsOf [0]).keys)
  let bare ← IO.ofExcept (Reader.ofBytes (file 40 without))
  check "it says whether data is nowhere to be found" (bare.file.lacksData && !page.file.lacksData && !whole.file.lacksData)
  let largest : UInt64 := 0xffffffffffffffff
  let last := file 40 fun number entries _ => stream number s!"{entries} /Same {largest}" .empty
  let reader ← IO.ofExcept (Reader.ofBytes last {} { stream? := fun hash => if hash == largest then some .empty else none })
  check "a hash can be as large as numbers get" (!reader.file.lacksData)

/-- A picture that another page has had already looks the same without being read again, wherever it is and whatever comes before it. -/
def testKnownFigures : TestM Unit := do
  let font := "/Font << /F << /Type /Font /Subtype /Type1 /BaseFont /Courier >> >>"
  let states := "/ExtGState << /Faded << /ca 0.5 >> /Dark << /BM /Multiply >> >>"
  let figure := stream 20 s!"/Subtype /Form /BBox [0 0 90 90] /Resources << {font} {states} /XObject << /Photo 21 0 R >> >>"
    "BT /F 9 Tf 45 5 Td (in it) Tj ET 0 0 9 9 re B /Dark gs /Photo Do".toUTF8
  let photo := stream 21 "/Subtype /Image /Width 2 /Height 1 /BitsPerComponent 8 /ColorSpace /DeviceRGB" (.mk #[255, 0, 0, 0, 0, 255])
  let read (content : String) (figures : Std.HashMap UInt64 Figure) : IO Drawing := do
    let page := book #[(content, s!"/Resources << {font} {states} /XObject << /Figure 20 0 R >> >>")]
    return (← IO.ofExcept (Reader.ofBytes (fileOf (page ++ #[figure, photo])) { figures })).draw 0
  let look (drawing : Drawing) : Array Command × Array UInt64 × Array TextSpan × Array Inset :=
    (drawing.commands, drawing.images.map (·.name), drawing.text, drawing.pictures)
  let pages := #[("by itself", "/Figure Do"), ("twice", "/Figure Do /Figure Do"), ("in another colour", "1 0 0 rg /Figure Do"),
    ("with a thick line around it", "3 w /Figure Do"), ("somewhere else", "1 0 0 1 20 20 cm /Figure Do"), ("faded", "/Faded gs /Figure Do"),
    ("between words", "BT /F 10 Tf 2 5 Td (before) Tj ET /Figure Do BT /F 10 Tf 75 5 Td (after) Tj ET")]
  let mut known : Std.HashMap UInt64 Figure := {}
  for (_, content) in pages do
    known := known.insertMany ((← read content {}).figures.map fun figure => (figure.name, figure))
  check "a picture has another name where it looks different" (known.size == 5) s!"{known.size}"
  for (name, content) in pages do
    let (fresh, again) := (look (← read content {}), look (← read content known))
    check s!"a picture that is known looks the same {name}" (again == fresh) s!"\n{reprStr again}\nand not\n{reprStr fresh}"
  let glyph : Glyph := { outline := Path.circle 0 0 1 }
  let other := known.map fun _ figure => { figure with commands := #[.glyph 0 {} (.solid {})], glyphs := #[glyph], images := #[], text := #[] }
  let { commands, glyphs, .. } ← read "/Figure Do /Figure Do" other
  check "nobody reads it again" (commands == #[.glyph 0 {} (.solid {}), .glyph 1 {} (.solid {})] && glyphs == #[glyph, glyph]) (reprStr commands)

/-- The shapes on a page, one after the other, with what they are filled or stroked with. -/
def shapesOn (drawing : Drawing) : Array (Path × Option (FillRule × Color) × Option (Pen × Color)) :=
  drawing.commands.flatMap fun
    | .fill path rule (.solid color) => #[(path, some (rule, color), none)]
    | .stroke path pen (.solid color) => #[(path, none, some (pen, color))]
    | .stamp glyph place fill? stroke? =>
      let path := drawing.glyphs[glyph]!.outline.transform place
      fill?.toArray.map (path, some ·, none) ++
        stroke?.toArray.map fun (pen, color) => (path, none, some ({ pen with nib := { place with e := 0, f := 0 } }, color))
    | _ => #[]

/-- A plot draws the same form for each of its marks. That looks as if what is in the form had been written out each time. -/
def testMarks : TestM Unit := do
  let states := "/ExtGState << /Faded << /ca 0.5 /CA 0.25 >> >>"
  let tiles := "/Pattern << /Tiles 23 0 R >>"
  let both := "0 0 m 4 0 l 4 4 l h B"
  let row := "/Mark Do 1 0 0 1 16 0 cm /Mark Do 1 0 0 1 16 0 cm /Mark Do 1 0 0 1 0 16 cm /Mark Do"
  let draw (mark matrix box content : String) (isInFigure : Bool) : IO Drawing := do
    let form (number : Nat) : Part := stream number s!"/Subtype /Form /BBox [{box}] /Matrix [{matrix}]" mark.toUTF8
    let resources := s!"/Resources << {states} {tiles} /XObject << /Mark 20 0 R /Same 21 0 R /Figure 22 0 R >> >>"
    let page := if isInFigure then "/Figure Do" else content
    let parts := book #[(page, resources)] ++ #[form 20, form 21,
      stream 22 s!"/Subtype /Form /BBox [0 0 300 300] {resources}" content.toUTF8,
      stream 23 "/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 2 2] /XStep 2 /YStep 2 /Resources << >>" "0 0 1 rg 0 0 1 1 re f".toUTF8]
    return (← IO.ofExcept (Reader.ofBytes (fileOf parts))).draw 0
  let cases : List (String × String × String × String × Nat) := [
    ("filled and stroked", both, "1 0 0 1 0 0", row, 3),
    ("only filled", "0 0 m 4 0 l 4 4 l f", "1 0 0 1 0 0", row, 3),
    ("only stroked, with dashes", "2 J [2 1] 1 d 0 0 m 4 0 l S", "1 0 0 1 0 0", row, 3),
    ("filled where an odd number of its lines go around", "0 0 8 8 re 2 2 4 4 re B*", "1 0 0 1 0 0", row, 3),
    ("made of two shapes", "0 0 4 4 re f 1 j 2 w 2 2 4 4 re S", "1 0 0 1 0 0", row, 6),
    ("placed by a matrix", both, "2 0 0 -2 1 3", row, 3),
    ("in several colours", both, "1 0 0 1 0 0", "1 0 0 rg /Mark Do 0 1 0 rg /Mark Do 0 0 1 RG /Mark Do /Faded gs /Mark Do", 3),
    ("in several sizes", both, "1 0 0 1 0 0", "/Mark Do 2 0 0 2 16 0 cm /Mark Do 0 1 -1 0 16 8 cm /Mark Do", 2),
    ("with several pens", both, "1 0 0 1 0 0", "/Mark Do /Mark Do 3 w /Mark Do /Mark Do 1 w /Mark Do 1 0 0 1 16 0 cm /Mark Do", 5),
    ("under several names", both, "1 0 0 1 0 0", "/Mark Do 1 0 0 1 16 0 cm /Same Do 1 0 0 1 16 0 cm /Same Do 1 0 0 1 16 0 cm /Mark Do", 3),
    ("filled with tiles", both, "1 0 0 1 0 0", "/Mark Do /Mark Do /Pattern cs /Tiles scn /Mark Do 0 g /Mark Do", 2),
    ("in its own colour", "1 0 0 rg 0 0 4 4 re f", "1 0 0 1 0 0", "/Mark Do 0 1 0 rg /Mark Do /Mark Do", 0),
    ("with a faded shape", "/Faded gs 0 0 4 4 re f", "1 0 0 1 0 0", row, 0)]
  for (name, mark, matrix, content, stamps) in cases do
    for (isInFigure, place) in [(false, "on a page"), (true, "in a figure")] do
      let found ← draw mark matrix "-60 -60 60 60" content isInFigure
      let written := ["/Mark Do", "/Same Do"].foldl (fun text use => text.replace use s!"q {matrix} cm {mark} Q") content
      let expected ← draw mark matrix "-60 -60 60 60" written isInFigure
      check s!"a mark {place} looks the same each time, {name}" (shapesOn found == shapesOn expected)
        s!"\n{reprStr (shapesOn found)}\nand not\n{reprStr (shapesOn expected)}"
      let count := found.commands.countP (· matches .stamp ..)
      check s!"it is only read twice {place}, {name}" (count == stamps) s!"{count} stamps, not {stamps}"
  let cut ← draw both "1 0 0 1 0 0" "0 0 2 2" row false
  check "a mark that its box cuts off is cut off each time" (cut.commands.countP (· matches .clip ..) == 4) (reprStr cut.commands)

/-- A name can stand for another mark in a form with resources of its own. -/
def testMarkNames : TestM Unit := do
  let resources (mark : Nat) : String := s!"/Resources << /XObject << /Mark {mark} 0 R /Inner 22 0 R >> >>"
  let mark (number size : Nat) : Part := stream number "/Subtype /Form /BBox [0 0 9 9]" s!"0 0 {size} {size} re f".toUTF8
  let parts := book #[("/Mark Do /Mark Do /Inner Do /Mark Do", resources 20)] ++ #[mark 20 2, mark 21 4,
    stream 22 s!"/Subtype /Form /BBox [0 0 90 90] {resources 21}" "/Mark Do /Mark Do /Mark Do".toUTF8]
  let drawing := (← IO.ofExcept (Reader.ofBytes (fileOf parts))).draw 0
  let sizes := (shapesOn drawing).map fun (path, _) => path.bounds.width
  check "a name stands for what the resources of its stream say" (sizes == #[2, 2, 4, 4, 4, 2]) s!"{sizes}"

/-- What is in a transparency group is faded and blended as a whole. If that is only one shape, it needs no group for that. -/
def testGroups : TestM Unit := do
  let states := "/ExtGState << /Faded << /ca 0.5 /CA 0.25 >> /Darker << /BM /Multiply >> /Half << /ca 0.5 >> >>"
  let draw (group : String) : IO (Array Command) := do
    let resources := s!"/Resources << {states} /XObject << /Group 20 0 R >> >>"
    let parts := book #[("/Faded gs /Darker gs /Group Do", resources)] ++ #[
      stream 20 s!"/Subtype /Form /BBox [0 0 9 9] /Group << /S /Transparency >> {resources}" group.toUTF8]
    return (← IO.ofExcept (Reader.ofBytes (fileOf parts))).draw 0 |>.commands
  let isGroup (command : Command) : Bool := command matches .beginGroup .. | .endGroup
  let one ← draw "1 0 0 RG 0 0 m 4 4 l S"
  check "a line by itself needs no group" (one.any (· matches .stroke _ _ (.solid { red := 1, alpha := 0.5, .. })) &&
    one.contains (.blend .multiply) && !one.any isGroup) (reprStr one)
  let half ← draw "/Half gs 1 0 0 rg 0 0 4 4 re f"
  check "nor does a shape that is faded itself" (half.any (· matches .fill _ _ (.solid { red := 1, alpha := 0.25, .. })) &&
    !half.any isGroup) (reprStr half)
  let two ← draw "1 0 0 rg 0 0 4 4 re f 2 2 4 4 re f"
  check "two shapes do not show through each other" (two.contains (.beginGroup 0.5 .multiply) && two.countP isGroup == 2 &&
    two.countP (· matches .fill _ _ (.solid { red := 1, alpha := 1, .. })) == 2) (reprStr two)
  let blended ← draw "/Darker gs 1 0 0 rg 0 0 4 4 re f"
  check "a shape that blends does so in its group" (blended.countP isGroup == 2) (reprStr blended)

/-- A file can say what its text really is. The letters then share the place of what is shown. -/
def testActualText : TestM Unit := do
  let content := "BT /F 10 Tf 20 20 Td (ab) Tj /Span << /ActualText (xy) >> BDC [(c) -1000 (d)] TJ EMC (e) Tj "
    ++ "/Span << /ActualText <FEFF00AD> >> BDC (-) Tj EMC /Span << /ActualText () >> BDC (f) Tj EMC /P << /MCID 1 >> BDC (g) Tj EMC ET"
  let resources := "/Resources << /Font << /F << /Type /Font /Subtype /Type1 /BaseFont /Courier >> >> >>"
  let reader ← IO.ofExcept (Reader.ofBytes (fileOf (book #[(content, resources)])))
  let found := (reader.draw 0).text.map fun { text, ends, numbers, .. } => (text, ends.map (fun stop => (stop * 10).round), numbers)
  let expected := #[("ab", #[6, 12], #[0, 1]), ("xy", #[11, 22], #[2, 3]), ("e", #[6], #[4]), ("\u00ad", #[6], #[5]), ("", #[], #[]), ("g", #[6], #[7])]
  check "text is what the file says that it is" (found == expected) s!"{found}"

/-- Letters are in the order in which they stand on a line, whether a glyph has several of them or the file says what text really is. -/
def testTextFromRight : TestM Unit := do
  let content := "BT /F 10 Tf 20 20 Td <00020001> Tj 30 0 Td <0003> Tj 30 0 Td /Span << /ActualText <FEFF05D005D1> >> BDC <00040005> Tj EMC ET"
  let resources := "/Resources << /Font << /F << /Type /Font /Subtype /Type0 /BaseFont /Test /Encoding /Identity-H /ToUnicode 9 0 R
    /DescendantFonts [<< /Type /Font /Subtype /CIDFontType2 /BaseFont /Test >>] >> >> >>"
  let map := stream 9 "" "3 beginbfchar <0001> <0644> <0002> <06440627> <0003> <06F106F2> endbfchar".toUTF8
  let reader ← IO.ofExcept (Reader.ofBytes (fileOf ((book #[(content, resources)]).push map)))
  let found := (reader.draw 0).text.map (·.text.toList.map (·.toNat))
  check "letters are in the order in which they stand" (found == #[[0x627, 0x644, 0x644, 0x20], [0x6f1, 0x6f2, 0x20], [0x5d1, 0x5d0]]) s!"{found}"

/-- Points go to the letters that they are over, in whatever order the file has them. A space that takes no room only keeps two letters
from joining. -/
def testPoints : TestM Unit := do
  let resources := "/Resources << /Font << /F << /Type /Font /Subtype /Type0 /BaseFont /Test /Encoding /Identity-H /ToUnicode 9 0 R
    /DescendantFonts [<< /Type /Font /Subtype /CIDFontType2 /BaseFont /Test /W [3 [0]] >>] >> >> >>"
  let map := stream 9 "" "5 beginbfchar <0001> <05E8> <0002> <05D1> <0003> <05B0> <0004> <FB2A> <0005> <0020> endbfchar".toUTF8
  let cases : List (String × String × List String) := [
    ("before its letter", "<0001> Tj 15 0 Td <0003> Tj -5 0 Td <0002> Tj", ["ר", "ְב"]),
    ("after its letter", "<0002> Tj 5 0 Td <0003> Tj -15 0 Td <0001> Tj", ["ְב", "ר"]),
    ("between two others", "[<0001> -500 <0003> 500 <0002>] TJ", ["ר", "ְב"]),
    ("in one with its letter", "<00040001> Tj", ["ׁשר"]),
    ("without a letter", "<0003> Tj", ["ְ"]),
    ("a space without room", "[<00020005> 1000 <0001>] TJ", ["ב\u200cר"]),
    ("a space with room", "[<00020005> 100 <0001>] TJ", ["ב ר"])]
  for (name, content, expected) in cases do
    let reader ← IO.ofExcept (Reader.ofBytes (fileOf ((book #[(s!"BT /F 10 Tf 20 20 Td {content} ET", resources)]).push map)))
    let found := (reader.draw 0).text.toList.map (·.text)
    check s!"a point {name} has its place" (found == expected) s!"{found.map (·.toList.map (·.toNat))}"

/-- Text that runs down is a line that is turned to the right. Its letters stand around the pen. -/
def testTextDown : TestM Unit := do
  let content := "BT /F 10 Tf 20 90 Td [<00410042> 500] TJ 2 Tc <00430044> Tj -15 0 Td <0041> Tj ET"
  let resources := "/Resources << /Font << /F << /Type /Font /Subtype /Type0 /BaseFont /Test /Encoding /Identity-V /ToUnicode 9 0 R
    /DescendantFonts [<< /Type /Font /Subtype /CIDFontType2 /BaseFont /Test /W2 [65 [-600 300 700] 67 68 -900 500 880] >>] >> >> >>"
  let map := stream 9 "" "1 beginbfrange <0041> <005A> <0041> endbfrange".toUTF8
  let reader ← IO.ofExcept (Reader.ofBytes (fileOf ((book #[(content, resources)]).push map)))
  let tenths (value : Float) : Float := (value * 10).round
  let found := (reader.draw 0).text.map fun { text, ends, place, .. } =>
    (text, ends.map tenths, [place.a, place.b, place.c, place.d, place.e, place.f].map tenths)
  let expected := #[("AB ", #[6, 16, 21], [0, 100, 100, 0, 162, 2100]), ("CD", #[9, 16], [0, 100, 100, 0, 162, 2310]),
    ("A", #[6], [0, 100, 100, 0, 12, 2100])]
  check "text that runs down is a line that is turned" (found == expected) s!"{found}"

/-- Colours that have a known place in sRGB. The Lab coordinates of its red and its middle grey, and the light that they
stand for, are from the standard. -/
def testCalibratedColors : TestM Unit := do
  let daylight := "/WhitePoint [0.9505 1 1.089]"
  let primaries := "/Matrix [0.4124 0.2126 0.0193 0.3576 0.7152 0.1192 0.1805 0.0722 0.9505]"
  let gray : Color := { red := 0.5, green := 0.5, blue := 0.5 }
  let cases : List (String × String × Color) := [
    (s!"[/CalGray << {daylight} >>]", "0.2140", gray), (s!"[/CalGray << {daylight} /Gamma 2.2 >>]", "0.5", gray),
    ("[/CalGray << /WhitePoint [0.9642 1 0.8249] /Gamma 2 >>]", "0.4626", gray),
    (s!"[/CalRGB << {daylight} {primaries} >>]", "0.2140 0.2140 0.2140", gray),
    (s!"[/CalRGB << {daylight} {primaries} >>]", "1 0 0", { red := 1 }),
    (s!"[/CalRGB << {daylight} {primaries} /Gamma [2.2 2.2 2.2] >>]", "0.2 0.5 0.7", { red := 0.2, green := 0.5, blue := 0.7 }),
    (s!"[/Lab << {daylight} >>]", "53.24 80.09 67.20", { red := 1 }), (s!"[/Lab << {daylight} >>]", "53.39 0 0", gray),
    ("[/Lab << /WhitePoint [0.9642 1 0.8249] >>]", "53.39 0 0", gray)]
  for (space, components, expected) in cases do
    let file := fileOf (book #[(s!"/Space cs {components} sc 0 0 300 300 re f", s!"/Resources << /ColorSpace << /Space {space} >> >>")])
    let found := (Reader.ofBytes file).toOption.bind fun reader => (reader.draw 0).commands.findSome? fun command =>
      match command with
      | .fill _ _ (.solid color) => some color
      | _ => none
    let isClose (part : Color → Float) : Bool := found.any fun color => (part color - part expected).abs < 0.005
    check s!"{components} in {space} is the colour it should be" (isClose (·.red) && isClose (·.green) && isClose (·.blue)) s!"{repr found}"

/-- Frames of a link from (10, 20) to (110, 60): where the middle of the line runs, and its width and dashes. -/
def testBorders : TestM Unit := do
  let frame (inset : Float) : Rectangle := { left := 10 + inset, low := 240 + inset, right := 110 - inset, high := 280 - inset }
  let cases : List (String × Option (Rectangle × Float × Array Float)) := [
    ("", none), ("/Border [0 0 0]", none), ("/Border [0 0 0.5]", some (frame 0.25, 0.5, #[])),
    ("/Border [0 0 4 [6 2]]", some (frame 2, 4, #[6, 2])), ("/BS << /W 2 >>", some (frame 1, 2, #[])),
    ("/BS << >> /Border [0 0 1]", some (frame 0.5, 1, #[])), ("/BS << /W 0 >> /Border [0 0 1]", none),
    ("/BS << /S /D >>", some (frame 0.5, 1, #[3])), ("/BS << /S /D /D [4 1] /W 2 >>", some (frame 1, 2, #[4, 1])),
    ("/Border [0 0 0] /BS << /S /U /W 1 >>", some ({ left := 10, low := 279.5, right := 110, high := 279.5 }, 1, #[]))]
  for (entries, expected) in cases do
    let file := fileOf (book #[("", s!"/Annots [<< /Type /Annot /Subtype /Link /Rect [10 20 110 60] /C [0 0 1] {entries} >>]")])
    let found := (Reader.ofBytes file).toOption.map fun reader => (reader.draw 0).commands.filterMap fun command =>
      match command with
      | .stroke path pen (.solid color) => if color == { blue := 1 } then some (path.bounds, pen.width, pen.dash) else none
      | _ => none
    check s!"a link with {entries} has its frame" (found == some expected.toArray) s!"{repr found}"

/-! ## Files that ask for too much -/

/-- A TrueType font with one glyph, which stands for every code. -/
def trueType (glyph : ByteArray) : ByteArray :=
  let number (value size : Nat) : ByteArray := Builder.bigEndian value size .empty
  let zeros (count : Nat) : ByteArray := ⟨.replicate count 0⟩
  let tables := #[("head", zeros 18 ++ number 1000 2 ++ zeros 30 ++ number 1 2 ++ zeros 2),
    ("loca", number 0 4 ++ number glyph.size 4), ("glyf", glyph)]
  let start := 12 + 16 * tables.size
  let (directory, contents) := tables.foldl (init := (number 0x10000 4 ++ number tables.size 2 ++ zeros 6, ByteArray.empty))
    fun (directory, contents) (tag, table) =>
      (directory ++ tag.toUTF8 ++ zeros 4 ++ number (start + contents.size) 4 ++ number table.size 4, contents ++ table)
  directory ++ contents

/-- Each of these would run out of memory or time if the reader did all that it is told to. The red box comes after. -/
def testLimits : TestM Unit := do
  let words (values : List Nat) : ByteArray := values.foldl (init := .empty) fun out value => Builder.bigEndian value 2 out
  let image (entries : String) : String × Part :=
    ("q 200 0 0 200 50 50 cm /X Do Q", stream 20 s!"/Type /XObject /Subtype /Image {entries}" "some data".toUTF8)
  let form (body : String) : String × Part :=
    ("/X Do", stream 20 "/Type /XObject /Subtype /Form /Resources << /XObject << /X 20 0 R >> /Pattern << /P 24 0 R >> >>" body.toUTF8)
  let font (glyph : ByteArray) : String × Part := ("BT /F 10 Tf 5 5 Td (AAAA) Tj ET", stream 21 "" (trueType glyph))
  let cases : List (String × String × Part) := [
    ("an image of too many pixels", image "/Width 1000000000 /Height 1000000000 /ColorSpace /DeviceGray /BitsPerComponent 8"),
    ("an image of no width", image "/Width 0 /Height 99999999999999999999999 /ColorSpace /DeviceGray /BitsPerComponent 8"),
    ("an image of too many bits", image "/Width 3 /Height 3 /ColorSpace /DeviceGray /BitsPerComponent 99999999999999999999999"),
    ("a predictor of too many columns", image "/Width 3 /Height 3 /ColorSpace /DeviceGray /BitsPerComponent 8 /Filter /LZWDecode /DecodeParms << /Predictor 12 /Columns 99999999999999999999999 >>"),
    ("a fax of too many columns", image "/Width 3 /Height 3 /ImageMask true /Filter /CCITTFaxDecode /DecodeParms << /K -1 /Columns 99999999999999999999999 >>"),
    ("a function of too many samples", ("/S cs 0.5 scn 5 5 2 2 re f",
      stream 22 "/FunctionType 0 /Domain [0 1] /Range [0 1 0 1 0 1] /Size [0] /BitsPerSample 99999999999999999999999" "abc".toUTF8)),
    ("a form that draws itself", form (String.join (.replicate 20 "/X Do "))),
    ("a form that paints itself in tiles", form "/Pattern cs /P scn 0 0 300 300 re f 0 0 300 300 re f 0 0 300 300 re f"),
    ("a glyph whose contours overlap", font (words ([20000, 0, 0, 0, 0] ++ (List.replicate 10000 [65000, 1]).flatten ++ [0]))),
    ("a glyph that is part of itself", font (words ([65535, 0, 0, 0, 0] ++ (List.replicate 50 [0x22, 0, 0]).flatten ++ [2, 0, 0]))),
    ("a number of too many digits", ("".pushn '7' 1000000 ++ " 0.".pushn '3' 1000000 ++ " m n", part 23 "null"))]
  for (name, content, own) in cases do
    let resources := "/Resources << /XObject << /X 20 0 R >> /ColorSpace << /S [/Separation /Ink /DeviceRGB 22 0 R] >> /Pattern << /P 24 0 R >> /Font << /F << /Type /Font /Subtype /TrueType /BaseFont /Own /FirstChar 65 /Widths [500] /FontDescriptor << /Flags 4 /FontFile2 21 0 R >> >> >> >>"
    let tile := stream 24 "/PatternType 1 /PaintType 1 /TilingType 1 /BBox [0 0 3 3] /XStep 3 /YStep 3 /Resources << /XObject << /X 20 0 R >> >>" "/X Do 0 0 1 1 re f".toUTF8
    match Reader.ofBytes (fileOf ((book #[(s!"{content} {boxContent}", resources)]).push own |>.push tile)) with
    | .error message => check s!"a file with {name} can be read" false message
    | .ok reader =>
      let drawing := reader.draw 0
      let size := drawing.commands.size + drawing.glyphs.foldl (· + ·.outline.size) 0
        + drawing.images.foldl (fun sum image => sum + image.width * image.height) 0
      let boxes := redBoxes drawing
      check s!"a file with {name} can be drawn" (size < 20000000 && boxes.size == 1) s!"{size} pieces, {boxes.size} boxes"
      if name.startsWith "a form" then
        let known := drawing.figures.foldl (init := {}) fun figures figure => figures.insert figure.name figure
        let again := ({ reader with figures := known } : Reader).draw 0
        check s!"the page with {name} is not whole, also once that is known" (known.size == 1 && !drawing.isWhole && !again.isWhole)

/-- The points of a plot are often forms, and there can be a hundred thousand of them. If each of them copied what is there already,
this would take minutes. -/
def testManyForms : TestM Unit := do
  let count := 100000
  let content := String.join (.replicate count "/X Do ")
  let marker := stream 20 "/Type /XObject /Subtype /Form /BBox [0 0 2 2] /Group << /S /Transparency /I true >>" "0 0 1 1 re f".toUTF8
  match Reader.ofBytes (fileOf ((book #[(content, "/Resources << /XObject << /X 20 0 R >> >>")]).push marker)) with
  | .error message => check "a page of many forms can be read" false message
  | .ok reader =>
    let began ← IO.monoMsNow
    let drawing := reader.draw 0
    let fills := drawing.commands.countP (· matches .fill ..)
    let took := (← IO.monoMsNow) - began
    check "a page of many forms is drawn in the time that it takes to draw each of them" (fills == count && took < 20000) s!"{fills} forms in {took} ms"
    check "and is whole" drawing.isWhole

def testFeatures : TestM Unit := do
  let (file, sheets) ← featureBook
  match Reader.ofBytes file with
  | .error message => check "the pages that use everything can be read" false message
  | .ok reader =>
    checkAgainstPoppler file (reader.pages.mapIdx fun index _ => reader.draw index) (sheets.map fun sheet => (sheet.name, sheet.allowance))

def main : IO UInt32 := runTests do
  testFilters
  testStructure
  testEncryption
  testBoxes
  testIncludedBoxes
  testHalfway
  testSigns
  testKnownFonts
  testKnownFigures
  testMarks
  testMarkNames
  testGroups
  testLonePage
  testSharedData
  testActualText
  testTextFromRight
  testPoints
  testTextDown
  testCalibratedColors
  testBorders
  testLimits
  testManyForms
  testFeatures
