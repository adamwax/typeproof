import Font.Load
import Font.Tfm.Metrics
import Font.Type1.Viewer
import Pdf.TrueTypeNames
import Pdf.WriteTrueType
import Tests.TexLive

/-! Type 1 fonts, encodings, and the font map against what else TeX Live says about its fonts. -/

open Font Tests

/-- The files of one kind, such as `afm`, in packages where all that is said of a font agrees. Elsewhere in
TeX Live, metrics may be those of another version of the outlines. -/
def consistentFiles (kind extension : String) : IO (Array System.FilePath) := do
  let fonts := (← texLive) / "fonts" / kind / "public"
  return (← filesWith (fonts / "amsfonts") [extension]) ++ (← filesWith (fonts / "lm") [extension])

/-! ## Outlines -/

/-- Where a cubic with these control points turns back, strictly between its ends. -/
def turns (p₀ p₁ p₂ p₃ : Float) : List Float :=
  let a := p₃ - 3 * p₂ + 3 * p₁ - p₀
  let b := 2 * (p₂ - 2 * p₁ + p₀)
  let c := p₁ - p₀
  let roots :=
    if a.abs < 1e-9 then [-c / b]
    else
      let root := (b * b - 4 * a * c).sqrt
      [(-b + root) / (2 * a), (-b - root) / (2 * a)]
  roots.filter fun t => 0 < t && t < 1

def cubic (p₀ p₁ p₂ p₃ t : Float) : Float :=
  let s := 1 - t
  s * s * s * p₀ + 3 * s * s * t * p₁ + 3 * s * t * t * p₂ + t * t * t * p₃

/-- The left, lower, right, and upper edge of some points. -/
def boxOf (points : Array (Float × Float)) : Array Float :=
  match points[0]? with
  | none => #[0, 0, 0, 0]
  | some (x, y) =>
    points.foldl (init := #[x, y, x, y]) fun box (x, y) =>
      #[min box[0]! x, min box[1]! y, max box[2]! x, max box[3]! y]

/-- What programs take for the bounding box of an outline: that of the outline itself, that of the points
between its segments, or that of all points that define it. -/
def boundingBoxes (path : Pdf.Path) : List (Array Float) := Id.run do
  let mut between := #[]
  let mut control := #[]
  let mut turning := #[]
  for segment in path do
    match segment with
    | .move x y | .line x y => between := between.push (x, y)
    | .curve x₁ y₁ x₂ y₂ x y =>
      let (x₀, y₀) := between.back?.getD (0, 0)
      for t in turns x₀ x₁ x₂ x ++ turns y₀ y₁ y₂ y do
        turning := turning.push (cubic x₀ x₁ x₂ x t, cubic y₀ y₁ y₂ y t)
      control := control ++ #[(x₁, y₁), (x₂, y₂)]
      between := between.push (x, y)
    | .close => pure ()
  return [boxOf (between ++ turning), boxOf between, boxOf (between ++ control)]

/-- What an Adobe font metrics file says about a glyph. -/
structure GlyphMetric where
  name : String
  width : Float
  box : Array Float

/-- Reads lines such as `C 65 ; WX 750 ; N A ; B 32 0 717 716 ;`. -/
def readGlyphMetrics (path : System.FilePath) : IO (Array GlyphMetric) := do
  let number (text : String) : Float := ((PostScript.number? text).map (·.toFloat)).getD 0
  let mut metrics := #[]
  for line in ← IO.FS.lines path do
    if line.startsWith "C " then
      let fields := (line.splitOn ";").map fun field => (Pdf.words field).toList
      let field (key : String) := (fields.findSome? fun
        | first :: rest => if first == key then some rest else none
        | [] => none).getD []
      metrics := metrics.push {
        name := (field "N").headD ""
        width := number ((field "WX").headD "")
        box := (field "B").toArray.map number }
  return metrics

/-- Glyphs that do not fill the box that their font's metrics give them, whoever draws them. -/
def misplaced : List String :=
  ["eurb5 Xi", "eurb7 Xi", "eurb10 Xi", "eurm5 T", "eurm10 T", "eusb7 Y", "eusb10 Y"]

def testOutlines (fonts : Array (String × Type1)) : TestM Unit := do
  let files := Std.HashMap.ofList ((← consistentFiles "afm" "afm").toList.map fun path => (path.fileStem.getD "", path))
  let mut drawn := 0
  let mut compared := 0
  let mut otherBoxes := 0
  for (stem, font) in fonts do
    let mut outlines : Std.HashMap String Type1.Outline := {}
    for (name, _) in font.glyphs do
      match font.outline? name with
      | some (.ok outline) => outlines := outlines.insert name outline
      | some (.error message) => check s!"{stem} draws {name}" false message
      | none => check s!"{stem} has {name}" false
    drawn := drawn + outlines.size
    let some file := files[stem]? | continue
    let scale := font.matrix[0].toFloat * 1000
    let metrics ← readGlyphMetrics file
    for { name, width, box } in metrics do
      let some outline := outlines[name]? | check s!"{stem} has {name}" false
      compared := compared + 1
      check s!"{stem} {name} is as wide as its metrics say" ((scale * outline.width - width).abs ≤ 1)
        s!"{scale * outline.width} should be {width}"
      let fits (ours : Array Float) := (ours.zip box).all fun (our, their) => (our - their).abs ≤ 2
      let boxes := (boundingBoxes outline.path).map (·.map (scale * ·))
      let isPoint := box[0]! == box[2]! && box[1]! == box[3]!
      unless (boxes.head?.all fits) do otherBoxes := otherBoxes + 1
      check s!"{stem} {name} fills its bounding box"
        (boxes.any fits || (outline.path.isEmpty && isPoint) || misplaced.contains s!"{stem} {name}")
        s!"{boxes} should be {box}"
  IO.println <| s!"{drawn} glyphs of {fonts.size} fonts drawn, {compared} compared with their metrics, "
    ++ s!"{otherBoxes} of them not with the box of the outline itself"

/-! ## A font made for the test -/

def encodeNumber (value : Int) : List UInt8 :=
  let split (value first : Nat) : List UInt8 := [(value / 256 + first).toUInt8, (value % 256).toUInt8]
  if value.natAbs ≤ 107 then [(value + 139).toNat.toUInt8]
  else if value.natAbs ≤ 1131 then split (value.natAbs - 108) (if value < 0 then 251 else 247)
  else
    let value := (value % 2 ^ 32).toNat
    255 :: [24, 16, 8, 0].map fun shift => (value >>> shift).toUInt8

def assemble (code : String) : ByteArray :=
  let commands : List (String × List UInt8) := [("rlineto", [5]), ("hlineto", [6]), ("vlineto", [7]),
    ("closepath", [9]), ("callsubr", [10]), ("return", [11]), ("seac", [12, 6]), ("sbw", [12, 7]),
    ("div", [12, 12]), ("hsbw", [13]), ("endchar", [14]), ("rmoveto", [21])]
  let words := (Pdf.words code).toList
  ⟨(words.flatMap fun word => (commands.lookup word).getD (encodeNumber (word.toInt?.getD 0))).toArray⟩

/-- A font with what those in TeX Live lack: other names for its procedures, charstrings with other
padding or none, `sbw`, and numbers of every size. -/
def madeFont (padding : Option Nat) (encoding := "StandardEncoding") : ByteArray :=
  let entry (start code store : String) : ByteArray :=
    let charstring := assemble code
    let data := match padding with
      | none => charstring
      | some padding =>
        Type1.Cipher.encrypt Type1.Cipher.charstringKey (⟨.replicate padding 7⟩ ++ charstring)
    s!"{start} {data.size} -| ".toUTF8 ++ data ++ s!" {store}\n".toUTF8
  let clearText := "%!PS-AdobeFont-1.0: Made\n5 dict begin\n/FontName /Made def\n\
    /FontMatrix [1e-3 0 0 1e-3 0 0] def\n/Encoding " ++ encoding ++ " def\n\
    currentdict end\ncurrentfile eexec\n"
  let start := "dup /Private 5 dict dup begin\n/-| {string currentfile exch readstring pop} def\n\
    /|- {def} def\n/| {put} def\n/lenIV " ++ (padding.elim "-1" toString) ++ " def\n/Subrs 1 array\n"
  let privateText := start.toUTF8
    ++ entry "dup 0" "1132 hlineto -1132 vlineto return" "|"
    ++ "|-\n2 index /CharStrings 5 dict dup begin\n".toUTF8
    ++ entry "/.notdef" "0 250 hsbw endchar" "|-"
    ++ entry "/A" "10 20 500 0 sbw 107 108 rmoveto 1131 -1131 rlineto 0 callsubr closepath endchar" "|-"
    ++ entry "/B" "0 500 hsbw endchar" "|-"
    ++ entry "/acute" "30 333 hsbw 0 0 rmoveto 3 2 div hlineto 50 vlineto closepath endchar" "|-"
    ++ entry "/Aacute" "10 510 hsbw 30 200 300 65 194 seac" "|-"
    ++ "end end\nreadonly put\nput\ndup/FontName get exch definefont pop\nmark currentfile closefile\n".toUTF8
  clearText.toUTF8 ++ Type1.Cipher.encrypt Type1.Cipher.privateKey ("seed".toUTF8 ++ privateText)

def testMadeFont : TestM Unit := do
  let base : Pdf.Path := #[.move 117 128, .line 1248 (-1003), .line 2380 (-1003), .line 2380 (-2135), .close]
  let glyphs : List (String × Float × Pdf.Path) := [
    (".notdef", 250, #[]),
    ("A", 500, base),
    ("acute", 333, #[.move 30 0, .line 31.5 0, .line 31.5 50, .close]),
    ("Aacute", 510, base ++ #[.move 210 300, .line 211.5 300, .line 211.5 350, .close])]
  for padding in [some 4, some 0, none] do
    let label := s!"a font with {padding.elim "no encryption" (s!"{·} bytes of padding")}"
    let checkGlyphs (what : String) (font : Type1) : TestM Unit := do
      for (name, width, path) in glyphs do
        let isRight := match font.outline? name with
          | some (.ok outline) => outline.width == width && outline.path == path
          | _ => false
        check s!"{what} draws {name}" isRight
    match Type1.parse (madeFont padding) with
    | .error message => check s!"{label} can be read" false message
    | .ok font =>
      checkGlyphs label font
      match font.subset #["Aacute"] with
      | .error message => check s!"{label} can be cut down" false message
      | .ok small =>
        check s!"a subset of {label} has the parts of its letters and no more"
          (small.glyphs.map (·.1) == #[".notdef", "A", "acute", "Aacute"])
        match Type1.parse small.write.data with
        | .error message => check s!"a subset of {label} can be read" false message
        | .ok back => checkGlyphs s!"a subset of {label}" back
        let forViewer := Type1.readOutlines small.write.data
        check s!"the viewer can draw a subset of {label}"
          ((forViewer.bind (·.outline "acute")).any (·.size == 4))

/-- The Cyrillic fonts of BaKoMa copy parts of their encoding to other places in it. -/
def testCopiedEncoding : TestM Unit := do
  let encoding := "256 array\n0 1 255 {1 index exch /.notdef put} for\ndup 65 /A put\ndup 67 /B put\n\
    dup dup 65 3 getinterval 1 exch putinterval dup dup 127 exch 67 get put readonly"
  match Type1.parse (madeFont (some 4) encoding) with
  | .error message => check "a font can copy parts of its encoding" false message
  | .ok font =>
    let codes := (Array.range 256).filterMap fun code =>
      if font.encoding[code]!.isEmpty then none else some (code, font.encoding[code]!)
    check "a font can copy parts of its encoding"
      (codes == #[(1, "A"), (3, "B"), (65, "A"), (67, "B"), (127, "B")]) s!"{codes}"

/-! ## Widths in TFM files -/

/-- Widths in a TFM file, in thousandths of the design size. -/
def thousandths (dimension : Int) : Float :=
  Float.ofInt dimension * 1000 / 1048576

/-- Characters with another width in their TFM file than in the outlines, whoever reads the two. -/
def hasTwoWidths (font glyph : String) : Bool :=
  ["cmssdc10 C", "cmtex9 arrowleft", "cmtex9 arrowright"].contains s!"{font} {glyph}"

def testComputerModern (fonts : Array (String × Type1)) : TestM Unit := do
  let mut compared := 0
  let mut files := 0
  let mut down := 0
  let programs := Std.HashMap.ofList fonts.toList
  for path in ← filesWith ((← texLive) / "fonts/tfm/public/cm") ["tfm"] do
    let stem := path.fileStem.getD ""
    let some font := programs[stem]? | continue
    let .ok metrics := Metrics.parse (← IO.FS.readBinFile path) | check s!"{stem}.tfm can be read" false
    files := files + 1
    for code in [0:256] do
      let some character := metrics.characters[code]! | continue
      let name := font.encoding[code]!
      let some (.ok outline) := font.outline? name | check s!"{stem} has a glyph for {code}" false name
      let expected := thousandths character.width
      compared := compared + 1
      /- Widths in TFM files are exact only to about a hundredth of a unit. -/
      let isDown := outline.width == (expected + 0.01).floor
      if isDown then down := down + 1
      check s!"{stem} {name} has the width of its TFM file, rounded"
        (isDown || outline.width == expected.round || hasTwoWidths stem name)
        s!"{outline.width} should be {expected}"
  IO.println <| s!"{compared} characters of {files} cm fonts compared with their TFM files, "
    ++ s!"{down} of them with their width rounded down"

/-! ## Subsets -/

def testSubsets (fonts : Array (String × Type1)) : TestM Unit := do
  let mut kept := 0
  let mut size := 0
  for (stem, font) in fonts do
    let names := font.glyphs.map (·.1)
    let picks := noise stem.hash.toNat names.size
    let wanted := (names.zip picks.data).filterMap fun (name, pick) => if pick < 40 then some name else none
    match font.subset wanted with
    | .error message => check s!"{stem} can be cut down" false message
    | .ok small =>
      let small := { small with name := s!"ABCDEF+{font.name}" }
      let { data, clearLength } := small.write
      size := size + data.size
      let clearText := data.extract 0 clearLength
      check s!"the clear text of {stem} ends with eexec"
        (clearText.extract (clearLength - 6) clearLength == "eexec\n".toUTF8)
      match Type1.parse data with
      | .error message => check s!"a subset of {stem} can be read" false message
      | .ok back =>
        check s!"a subset of {stem} keeps its name" (back.name == small.name)
        check s!"a subset of {stem} keeps its encoding" (back.encoding == small.encoding)
        check s!"a subset of {stem} keeps its matrix"
          (back.matrix.toArray.map (·.toFloat) == font.matrix.toArray.map (·.toFloat))
        check s!"a subset of {stem} keeps its glyphs" (back.glyphs == small.glyphs && back.subrs == small.subrs)
        check s!"a subset of {stem} has every glyph asked for"
          (wanted.all fun name => back.glyphs.any (·.1 == name))
        for (name, _) in back.glyphs do
          kept := kept + 1
          let isSame := match font.outline? name, back.outline? name with
            | some (.ok before), some (.ok after) => before.path == after.path && before.width == after.width
            | _, _ => false
          check s!"{name} is the same in a subset of {stem}" isSame
  IO.println s!"{kept} glyphs unchanged in subsets of {fonts.size} fonts, {size} bytes in all"

/-! ## Encodings and the font map -/

def testEncodings : TestM Unit := do
  let mut count := 0
  for path in ← filesWith ((← texLive) / "fonts/enc") ["enc"] do
    /- This file only lists the others. -/
    if path.fileStem == some "dvips-all" then continue
    count := count + 1
    match parseEncoding (← IO.FS.readBinFile path) with
    | .error message => check s!"{path} can be read" false message
    | .ok encoding => check s!"{path} has glyphs" (encoding.size == 256 && encoding.any (!·.isEmpty))
  IO.println s!"{count} encoding files read"

/-- Whether outlines stand in for those of another size of the same font, as `eufb7` does for `eufb6`. -/
def isStandIn (name stem : String) : Bool :=
  let family (name : String) := (name.dropEndWhile Char.isDigit).toString
  name != stem && family name == family stem

def testFontMap (fonts : Array (String × Type1)) : TestM Unit := do
  let files ← texLiveFiles
  let some lines := (← files.read "pdftex.map").map Pdf.Syntax.latin1 | check "TeX Live has a pdftex.map" false
  let names := (lines.splitOn "\n").toArray.map fun line => (line.splitOn " ").headD ""
  let (map, complaints) ← FontMap.load files #[] names
  check "pdftex.map has no line that cannot be read" complaints.isEmpty s!"{complaints}"
  let stems := Std.HashSet.ofArray (fonts.map (·.1))
  let consistent := Std.HashSet.ofArray ((← consistentFiles "type1" "pfb").map (·.fileStem.getD ""))
  let mut opened := 0
  let mut compared := 0
  let mut standIns := 0
  for (name, entry) in map do
    let some file := entry.fontFile.map System.FilePath.mk | continue
    let stem := file.fileStem.getD ""
    unless stems.contains stem && [some "pfb", some "pfa"].contains file.extension do continue
    /- The map has fonts whose metrics or encodings are in packages that may not be there. -/
    unless (← files.read s!"{name}.tfm").isSome do continue
    if let some encoding := entry.encodingFile then
      unless (← files.read encoding).isSome do continue
    match ← (map.openFont files name).run with
    | .error message => check s!"{name} can be opened" false message
    | .ok font =>
      let .type1 program := font.program | check s!"{name} is a Type 1 font" false
      opened := opened + 1
      unless consistent.contains stem do continue
      for code in [0:256] do
        let some character := font.metrics.characters[code]! | continue
        let glyph := font.encoding[code]!
        match program.outline? glyph with
        | some (.ok outline) =>
          if isStandIn name stem then
            standIns := standIns + 1
            continue
          compared := compared + 1
          let expected := thousandths character.width
          let width := outline.width * program.matrix[0].toFloat * 1000
          check s!"{name} {glyph} has the width of its TFM file"
            ((width - expected).abs < 1.3 || hasTwoWidths name glyph) s!"{width} should be {expected}"
        | _ => check s!"{name} has a glyph for {code}" false glyph
  IO.println <| s!"{map.size} fonts in the map, {opened} opened, {compared} characters compared, "
    ++ s!"{standIns} in the outlines of another size"

/-- Every way to write a map line that pdfTeX's manual describes or TeX Live uses. -/
def testMapLines : TestM Unit := do
  let lines : List (String × MapEntry) := [
    ("cmr10 CMR10 <cmr10.pfb", { name := "cmr10", postScriptName := "CMR10", fontFile := "cmr10.pfb" }),
    ("ptmr8y NimbusRomNo9L-Regu \" TeXnANSIEncoding ReEncodeFont \" <texnansi.enc <utmr8a.pfb", {
      name := "ptmr8y", postScriptName := "NimbusRomNo9L-Regu"
      encodingFile := "texnansi.enc", fontFile := "utmr8a.pfb" }),
    ("pcrr8rn Courier      \".85 ExtendFont\" <8r.enc <pcrr8a.pfb", {
      name := "pcrr8rn", postScriptName := "Courier", extend := 0.85
      encodingFile := "8r.enc", fontFile := "pcrr8a.pfb" }),
    ("x X \" .167 SlantFont 1.2 ExtendFont TeXBase1Encoding ReEncodeFont \" <[8r.enc < x.pfb", {
      name := "x", postScriptName := "X", slant := 0.167, extend := 1.2
      encodingFile := "8r.enc", fontFile := "x.pfb" }),
    ("fmvr8x MarVoSym         <<marvosym.pfb", {
      name := "fmvr8x", postScriptName := "MarVoSym", fontFile := "marvosym.pfb", isComplete := true }),
    ("ptmr8r Times-Roman 2 <8r.enc", {
      name := "ptmr8r", postScriptName := "Times-Roman", flags := some 2, encodingFile := "8r.enc" }),
    ("cmss10 4 \"-.2 SlantFont\" <cmss10.pfb", {
      name := "cmss10", flags := some 4, slant := { mantissa := -2, places := 1 }, fontFile := "cmss10.pfb" }),
    ("psyr Symbol", { name := "psyr", postScriptName := "Symbol" })]
  for (line, expected) in lines do
    match MapEntry.parse line with
    | .ok entry => check line (entry == expected) s!"{repr entry}"
    | .error message => check line false message
  for line in ["<cmr10.pfb", "cmr10 \"SlantFont\" <cmr10.pfb", "cmr10 \"1.5 SlantFont\" <cmr10.pfb"] do
    check s!"{line} makes no sense" !(MapEntry.parse line).isOk

def testMapChanges : TestM Unit := do
  let files : Tex.FileAccess := {
    read := fun name => return match name with
      | "pdftex.map" => some "% usual\ncmr10 CMR10 <cmr10.pfb\n\ncmr9 CMR9 <cmr9.pfb\n".toUTF8
      | "own.map" => some "cmr10 Own <own.pfb\nown Own <own.pfb\n".toUTF8
      | _ => none
    write := fun _ _ => pure () }
  let fonts := #["cmr10", "cmr9", "own", "line"]
  let usual := [("cmr10", "cmr10.pfb"), ("cmr9", "cmr9.pfb")]
  let own := ("own", "own.pfb")
  let line := ("line", "line.pfb")
  let cases : List (Array Tex.PdfTex.FontMapChange × List (String × String)) := [
    (#[], usual),
    (#[.file "+own.map"], usual ++ [own]),
    (#[.file "=own.map"], [("cmr10", "own.pfb"), ("cmr9", "cmr9.pfb"), own]),
    (#[.file "-own.map"], [("cmr9", "cmr9.pfb")]),
    (#[.file "own.map"], [("cmr10", "own.pfb"), own]),
    (#[.line "+ line <line.pfb", .file "own.map"], usual ++ [line, own]),
    (#[.line "", .line "+line <line.pfb"], [line]),
    (#[.file "", .file "=own.map"], [("cmr10", "own.pfb"), own])]
  for (changes, expected) in cases do
    let (map, complaints) ← FontMap.load files changes fonts
    let found := map.toList.map fun (name, entry) => (name, entry.fontFile.getD "")
    check s!"{repr changes} gives the right map"
      (found.length == expected.length && expected.all found.contains && complaints.isEmpty) s!"{found}"
  let (map, _) ← FontMap.load files #[.file "=own.map"] #["cmr10"]
  check "a map has only the fonts of the document" (map.keys == ["cmr10"]) s!"{map.keys}"
  let (_, complaints) ← FontMap.load files #[.file "+lost.map", .line "=<x.pfb"] fonts
  check "a lost map file and a bad line are reported" (complaints.size == 2) s!"{complaints}"
  let maps := #["a A <a.pfb\n", "a A <other.pfb\nb B <b.pfb\n"].map String.toUTF8
  let (map, _) ← FontMap.load { files with readAll := fun _ => return maps } #[] #["a", "b"]
  let found := ["a", "b"].map fun name => map[name]?.bind (·.fontFile)
  check "the maps of all trees count, the first most" (found == [some "a.pfb", some "b.pfb"]) s!"{found}"

/-- Fonts that are parts of larger ones, which a subfont definition file splits. -/
def testParts : TestM Unit := do
  let files : Tex.FileAccess := {
    read := fun name => return match name with
      | "pdftex.map" => some .empty
      | "Own.sfd" => some "# Own\n4e 0x4E00_0x4E02 100 \\\n   0x2F\n\n7 10: 0101_0102 3: 7\n".toUTF8
      | _ => none
    write := fun _ _ => pure () }
  let changes := #["=song@Own@b <song.ttf", "=so@Own@ <so.ttf", "=song@Lost@ <lost.ttf"].map .line
  let (map, complaints) ← FontMap.load files changes #["song4eb", "song7b", "so4e", "song8b", "song4e"]
  let found := map.toArray.map (fun (name, entry) => (name, entry.fontFile.getD "", (entry.characters.getD #[]).zipIdx.filter (·.1 != 0)))
    |>.qsort (·.1 < ·.1)
  let first := #[(0x4e00, 0), (0x4e01, 1), (0x4e02, 2), (100, 3), (0x2f, 4)]
  check "each part of a font has its characters"
    (found == #[("so4e", "so.ttf", first), ("song4eb", "song.ttf", first), ("song7b", "song.ttf", #[(7, 3), (65, 10), (66, 11)])]) s!"{found}"
  check "a lost subfont definition file is reported"
    (complaints == #["there is no file Lost.sfd, which song@Lost@ needs"]) s!"{complaints}"

/-- The same with a font of TeX Live. -/
def testSong : TestM Unit := do
  let files ← texLiveFiles
  let (map, _) ← FontMap.load files #[.line "=unisong@Unicode@ <YinshuiSong-Regular.ttf"] #["unisong4e", "unisongff"]
  for (name, code, glyph) in [("unisong4e", 0x2d, "uni4E2D"), ("unisongff", 0x0c, "uniFF0C")] do
    match ← (map.openFont files name).run with
    | .ok { encoding, program := .trueType font, .. } =>
      check s!"{name} has the glyph for {glyph}" (encoding[code]? == some glyph && font.glyphsNamed #[glyph] != #[0])
    | .ok _ => check s!"{name} is a TrueType font" false
    | .error message => check s!"{name} can be opened" false message

/-- A TeX Live installation, whose trees have lists of their files, and a tree beside it that has none. -/
def testTrees : TestM Unit := IO.FS.withTempDir fun folder => do
  let contents := [
    ("live/texmf-dist/ls-R", "% ls-R\n./:\nfonts\ntex\n\n./doc/a:\na.sty\n\n./fonts/tfm/cm:\ncmr10.tfm\n\n./tex/generic:\na.sty\n\n./tex/latex/a:\na.sty\na.styx\n"),
    ("live/texmf-var/ls-R", "% ls-R\n./fonts/map/updmap:\npdftex.map\n"),
    ("own/fonts/map/pdftex.map", ""),
    ("own/doc/a/a.sty", "")]
  for (path, content) in contents do
    let path := folder / path
    IO.FS.createDirAll (path.parent.getD folder)
    IO.FS.writeFile path content
  let trees ← Tex.Trees.load [toString (folder / "live"), toString (folder / "own")] true
  let cases := [
    ("cmr10.tfm", ["live/texmf-dist/fonts/tfm/cm/cmr10.tfm"]),
    ("a.sty", ["live/texmf-dist/tex/latex/a/a.sty", "live/texmf-dist/tex/generic/a.sty"]),
    ("a/a.sty", ["live/texmf-dist/tex/latex/a/a.sty"]),
    ("a.st", []),
    ("pdftex.map", ["live/texmf-var/fonts/map/updmap/pdftex.map", "own/fonts/map/pdftex.map"])]
  for (name, expected) in cases do
    let found := (trees.find name).toList
    let expected := expected.map fun (path : String) => toString (folder / path)
    check s!"every {name} is found, the best one first" (found == expected) s!"{found}"

/-- The name and the matrix are those that pdfTeX gives the same font. -/
def testShapes (fonts : Array (String × Type1)) : TestM Unit := do
  let some (_, font) := fonts.find? (·.1 == "cmr10") | check "TeX Live has cmr10" false
  let shaped := font.reshape 0.167 1.2
  check "a slanted and stretched font is named as in pdfTeX"
    (shaped.name == "CMR10-Slant_167-Extend_1200") shaped.name
  let matrix := shaped.matrix.toArray.map PostScript.showNumber
  check "a slanted and stretched font has the matrix that pdfTeX gives it"
    (matrix == #["0.0012", "0", "0.0002004", "0.001", "0", "0"]) s!"{matrix}"
  match Type1.parse shaped.write.data with
  | .ok back =>
    check "the shape of a font survives writing"
      (back.name == shaped.name && back.matrix.toArray.map PostScript.showNumber == matrix)
  | .error message => check "a slanted and stretched font can be read" false message

def readFonts : TestM (Array (String × Type1)) := do
  let mut fonts := #[]
  for path in ← filesWith ((← texLive) / "fonts/type1") ["pfb", "pfa"] do
    let stem := path.fileStem.getD ""
    match Type1.parse (← IO.FS.readBinFile path) with
    | .error message => check s!"{stem} can be read" false message
    | .ok font => fonts := fonts.push (stem, font)
  return fonts

def main : IO UInt32 := runTests do
  testMadeFont
  testCopiedEncoding
  let fonts ← readFonts
  testOutlines fonts
  testComputerModern fonts
  testSubsets fonts
  testShapes fonts
  testEncodings
  testMapLines
  testMapChanges
  testParts
  ifInstalled ["Unicode.sfd", "unisong4e.tfm", "YinshuiSong-Regular.ttf"] "the parts of a Chinese font" testSong
  testTrees
  testFontMap fonts
