import Font.OpenType.Math
import Font.OpenType.Open
import Font.OpenType.Shape
import Font.OpenType.Subset
import Tests.TexLive

/-!
Texts in the fonts of TeX Live against what HarfBuzz 12.3.2 makes of them. The glyphs that they need have to look the same in a
smaller font without the others. TeX Live's mappings have to do what TECkit 2.5.12 does with them. Names have to lead to the same
fonts as in XeTeX, and fonts for mathematics have to give the same lengths.

`data/shaping.txt` has random texts of the scripts that a font has. The fields of a line are the font, the number of the
face in its file, the direction, the names that OpenType has for the script and the language, features, the text, the
characters before and after it with the nearest ones first, and the glyphs. A glyph is written as in
`17=2@10,-5+500,0`: its number, the place of its first character in the text, how far from the pen it's drawn, and how
far it moves the pen. If another file of this kind is given as an argument, only its texts are shaped.

`data/apple.txt` has HarfBuzz's own texts for the tables that Apple made, `morx`, `kern` and `trak`. `lake exe fetch-references`
downloads their fonts. Of what no real font has, some comes out differently, and is left out here: machines that go on forever, which
HarfBuzz stops at another step, tables that insert the glyph 0xFFFF, which stands for no glyph at all, and machines that have something
to do as soon as they see such a glyph.
-/

open Font.OpenType Tests

def readChars (text : String) : Array UInt32 :=
  (Pdf.words text).map fun word =>
    word.toUTF8.foldl (init := 0) fun char byte => char * 16 + ((Pdf.Syntax.hexValue? byte).getD 0).toUInt32

/-- Reads a feature such as `liga`, `-liga` or `ss01=2`. -/
def readFeature (text : String) : Tag × UInt32 :=
  match text.splitOn "=" with
  | [name, value] => (tag name, value.toNat!.toUInt32)
  | _ => if text.startsWith "-" then (tag (text.drop 1).toString, 0) else (tag text, 1)

def readDirection : String → Direction
  | "rtl" => .rightToLeft
  | "ttb" => .topToBottom
  | "btt" => .bottomToTop
  | _ => .leftToRight

def showGlyphs (buffer : Buffer) : String :=
  let glyphs := buffer.glyphs.mapIdx fun i (glyph : Glyph) =>
    let { xOffset, yOffset, xAdvance, yAdvance, .. } := buffer.positions[i]!
    s!"{glyph.id}={glyph.cluster}@{xOffset},{yOffset}+{xAdvance},{yAdvance}"
  "|".intercalate glyphs.toList

def testSubset (font : String) (face : Face) (glyphs : Array GlyphId) : TestM Unit := do
  match face.subset glyphs "Part" with
  | .error message => check s!"{font} can be made smaller" false message
  | .ok { data, isCompact, numbers } =>
    let looks : Except String (Nat → Nat → Bool) := do
      if isCompact then
        let some whole := face.compact.get | throw "it had no compact outlines"
        let part ← Pdf.Cff.ofBytes data
        return fun old new => whole.outline old == part.outline new
      let part ← Face.ofBytes data 0
      return fun old new => face.box? old.toUInt32 == part.box? new.toUInt32 && face.advance old.toUInt32 == part.advance new.toUInt32
    match looks with
    | .error message => check s!"the smaller {font} can be read" false message
    | .ok looksTheSame =>
      check s!"the smaller {font} has all glyphs" (glyphs.all fun glyph => numbers.any (·.1 == glyph.toNat))
      for (old, new) in numbers do check s!"glyph {old} of {font} looks the same in the smaller font" (looksTheSame old new)

/-- Texts for the option `mapping`, what TECkit makes of them, and where in the old text each new character comes from. -/
def mapped : List (String × String × String × Array Nat) := [
  ("base/tex-text", "3--5---``so''", "3–5—“so”", #[0, 1, 3, 4, 7, 9, 10, 11]),
  ("base/tex-text", "?`<<a>>, b,,-", "¿«a», b„-", #[0, 2, 4, 5, 7, 8, 9, 10, 12]),
  ("polyglossia/devanagaridigits", "v. 2026", "v. २०२६", #[0, 1, 2, 3, 4, 5, 6]),
  ("arabxetex/arabtex-fullvoc", "al-kitAbu", "اَلْكِتَابُ", #[0, 0, 0, 0, 3, 4, 5, 6, 6, 7, 8]),
  ("arabxetex/arabtex-voc", "_dahaba 'ilY", "ذَهَبَ إِلَى", #[0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11]),
  ("arabxetex/arabtex-trans-loc", "^samsu", "shamsu", #[0, 0, 2, 3, 4, 5]),
  ("xecjk/han-simp", "體⼀𠕇", "体⼀𠕇", #[0, 1, 2])]

def testMappings (folder : System.FilePath) : TestM Unit := do
  for (name, text, result, origins) in mapped do
    match Mapping.ofBytes (← IO.FS.readBinFile (folder / s!"{name}.tec")) with
    | .error message => check s!"{name} can be read" false message
    | .ok mapping =>
      let chars (text : String) : Array UInt32 := (text.toList.map (·.val)).toArray
      let mapped := mapping.apply (chars text)
      check s!"{name} maps {text}" (mapped == { text := chars result, origins }) s!"to {repr mapped}"

/-- A font with another name of the same length. -/
def rename (font : ByteArray) (old new : String) : ByteArray :=
  let bytes (name : String) : ByteArray := ⟨name.toUTF8.data.flatMap (#[0, ·])⟩
  let (old, new) := (bytes old, bytes new)
  (font.size - old.size).fold (init := font) fun i _ font =>
    if font.get! i == 0 && font.extract i (i + old.size) == old then new.copySlice 0 font i new.size else font

/-- `data/fonts.txt` has names and sizes, what `\fontname` shows for them in XeTeX, its first eight `\fontdimen`s, and complaints. -/
def testNames (files : Tex.FileAccess) : TestM Unit := do
  let library ← Library.make files
  for line in ← IO.FS.lines "Tests/data/fonts.txt" do
    let [name, size, shown, lengths, complaints] := line.splitOn "\t" | check "a line has five fields" false line
    let (shown', lengths', complaints') := match ← library.open? name size.toInt! with
      | some { font, complaints, .. } => (font.name, font.parameters.toList.take 8, "\n".intercalate complaints.toList)
      | none => ("nullfont", .replicate 8 0, "")
    let lengths' := " ".intercalate (lengths'.map toString)
    check s!"XeTeX finds {name}" (shown == shown' && lengths == lengths' && complaints == complaints') s!"{shown'} {lengths'} {complaints'}"
  let find (library : Library) (name : String) : TestM (Option (String × Option String)) :=
    return (← library.open? name 655360).map fun { file, substitution?, .. } => (file, substitution?)
  for (name, file, missing, present) in [
      ("Arial/B", "Arimo-Bold.ttf", "Arial", "Arimo"), ("TimesNewRomanPS-BoldItalicMT", "Tinos-BoldItalic.ttf", "Times New Roman", "Tinos"),
      ("SimSun", "YinshuiSong-Regular.ttf", "SimSun", "Yinshui Song"), ("[fonts/simsun.ttc:1]", "YinshuiSong-Regular.ttf", "SimSun", "Yinshui Song"),
      ("Microsoft YaHei Bold", "YinshuiHei-Bold.ttf", "Microsoft YaHei", "Yinshui Hei"), ("標楷體", "YinshuiWenKai-Regular.ttf", "標楷體", "Yinshui WenKai"),
      ("[NotoSerifCJKsc-SemiBold.otf]", "YinshuiSong-Bold.ttf", "Noto Serif CJK SC", "Yinshui Song"),
      ("Menlo", "DejaVuSansMono.ttf", "Menlo", "DejaVu Sans Mono"), ("Verdana/BI", "DejaVuSans-BoldOblique.ttf", "Verdana", "DejaVu Sans"),
      ("Menlo-Italic", "DejaVuSansMono-Oblique.ttf", "Menlo", "DejaVu Sans Mono"),
      ("Hiragino Mincho ProN W6", "HaranoAjiMincho-Bold.otf", "Hiragino Mincho ProN", "Harano Aji Mincho"),
      ("Times New Roman:script=arab", "FreeSerif.otf", "Times New Roman", "FreeSerif"),
      ("Times New Roman/I:script=arab", "Amiri-Italic.ttf", "Times New Roman", "Amiri"),
      ("Times New Roman:script=hebr", "LibertinusSerif-Regular.otf", "Times New Roman", "Libertinus Serif"),
      ("Calibri/B:script=arab", "Vazirmatn-Bold.ttf", "Calibri", "Vazirmatn"), ("XB Zar Oblique", "khatalmaqala-italic.ttf", "XB Zar", "khatalmaqala"),
      ("[BNazaninBold.ttf]", "ParsiMatn-Bold.ttf", "B Nazanin", "Parsi Matn"),
      ("Didot/BI", "GFSDidotBoldItalic.otf", "Didot", "GFS Didot"), ("GillSansMT-Bold", "GilliusADF-Bold.otf", "Gill Sans MT", "Gillius ADF"),
      ("Gill Sans Nova Light/I", "GilliusADF-Italic.otf", "Gill Sans Nova", "Gillius ADF"),
      ("Gill Sans MT Condensed", "GilliusADFCond-Regular.otf", "Gill Sans MT Condensed", "Gillius ADF Cond")] do
    let found? ← find library name
    check s!"a font of TeX Live is used for {name}" (found? == some (file, some s!"{missing} isn't installed, so {present} is used instead")) s!"{found?}"
  for standIn in standIns.get do
    let { missing, script?, .. } := standIn
    let first? := standIns.get.find? fun other => other.missing == missing && other.script? == script?
    if first? == some standIn then
      let name := missing ++ script?.elim "" fun script => s!":script={script.text}"
      check s!"there is a font for {name}" ((← find library name).any (·.2 == some standIn.notice))
  let some times ← library.open? "Times New Roman" 655360 | check "there is a font for Times New Roman" false
  for script in ["arab", "hebr", "latn"].map tag do
    check s!"a document learns that it can use Times New Roman for {script.text}"
      (times.scripts.contains script && (← library.faceFor times script).scripts.contains script)
  let bare ← Library.make { files with read := fun name => if ["Yinshui", "Lato"].any (name.startsWith ·) then return none else files.read name }
  for (name, reason) in [
      ("SimSun", "SimSun isn't installed, and neither is YinshuiSong-Regular.ttf, which could take its place. The package yinshui of TeX Live has it"),
      ("Lato/B", "Lato-Bold.ttf isn't installed. The package lato of TeX Live has it"),
      ("[Lato-Black]", "Lato-Black.ttf isn't installed. The package lato of TeX Live has it")] do
    let said ← try discard (bare.open? name 655360); pure "" catch error => pure (toString error)
    check s!"the author hears why there is no {name}" (said == reason) said
  check "nothing is used for a name that nobody knows" ((← find library "SimSunset").isNone)
  for name in ["SimSun", "[simhei.ttf]"] do
    check s!"{name} is missing if someone asks for no other" (← library.open? name 655360 (isExact := true)).isNone
  let some arimo ← files.read "Arimo-Regular.ttf" | check "TeX Live has Arimo" false
  let project ← Library.make { files with
    read := fun name => if name == "fonts/arial.ttf" then return rename arimo "Arimo" "Arial" else files.read name
    ownFiles := fun _ => return #["fonts/arial.ttf"] }
  check "the project's own Arial comes first" ((← find project "Arial/B") == some ("fonts/arial.ttf", none))

/-- `data/math.txt` has questions about fonts for mathematics. The fields of a line are the font, its size, the question, and what
XeTeX's own functions answer. For a glyph, that's its italic correction, the place for an accent, its larger forms upwards and
sideways, and its pieces upwards and sideways. A piece with a star can be repeated. -/
def testMath (files : Tex.FileAccess) : TestM Unit := do
  let library ← Library.make files
  let opened (file size : String) : IO SizedFont := do
    let some { font, .. } ← library.open? s!"[{file}]" size.toInt! | throw (.userError s!"TeX Live has no {file}")
    return font
  for line in ← IO.FS.lines "Tests/data/math.txt" do
    let [file, size, question, answer] := line.splitOn "\t" | check "a line has four fields" false line
    let font ← opened file size
    let shown (numbers : List Int) : String := " ".intercalate (numbers.map toString)
    let answer' ← match question.splitOn " " with
      | ["constants"] => pure <| " | ".intercalate [shown font.parameters.toList,
          shown ((List.range 23).map font.symbolParameter), shown ((List.range 14).map font.extensionParameter)]
      | ["glyph", glyph] =>
        let glyph := glyph.toNat!.toUInt32
        let larger (isHorizontal : Bool) : String := " ".intercalate <|
          (font.largerGlyphs glyph isHorizontal).toList.map fun { glyph, length } => s!"{glyph}={length}"
        let parts (isHorizontal : Bool) : String := " ".intercalate <|
          (font.parts glyph isHorizontal).toList.map fun { glyph, isExtender, startConnector, endConnector, length } =>
            s!"{glyph}{if isExtender then "*" else ""}:{startConnector},{endConnector},{length}"
        pure <| " | ".intercalate
          [shown [font.mathItalicCorrection glyph, font.accentPosition glyph], larger false, larger true, parts false, parts true]
      | ["kern", glyph, scriptFile, scriptSize, script, place, shift] =>
        let isSuperscript := place == "superscript"
        pure <| toString <|
          font.scriptKern glyph.toNat!.toUInt32 (← opened scriptFile scriptSize) script.toNat!.toUInt32 isSuperscript shift.toInt!
      | _ => pure "nothing"
    check s!"XeTeX answers {file} {size} {question} so" (answer == answer') s!"{answer}\n{answer'}"

/-- Shapes the texts of a file. Their fonts are in `folder`. -/
def testTexts (folder texts : System.FilePath) : TestM Unit := do
  let mut last := ("", "")
  let mut face? : Option Face := none
  let mut used : Array GlyphId := #[]
  let mut count := 0
  for line in ← IO.FS.lines texts do
    let #[font, number, direction, script, language, features, text, before, after, glyphs] := (line.splitOn "\t").toArray
      | check "a line has ten fields" false line
    if last != (font, number) then
      if let some face := face? then testSubset last.1 face used
      last := (font, number)
      used := #[]
      match Face.ofBytes (← IO.FS.readBinFile (folder / font)) number.toNat! with
      | .ok face => face? := some face
      | .error message =>
        face? := none
        check s!"{font} can be read" false message
    if let some face := face? then
      let text := readChars text
      let script := match Script.ofTag (tag script) with
        | 0 => Script.ofText text
        | script => script
      let plan := Plan.make face script (tag language) (readDirection direction)
        ((features.splitOn ",").toArray.filter (!·.isEmpty) |>.map readFeature)
      let shaped := plan.shape text (readChars before) (readChars after)
      used := used ++ (shaped.glyphs.map (·.id)).filter (·.toNat < face.glyphCount)
      let shaped := showGlyphs shaped
      count := count + 1
      check "HarfBuzz shapes it so" (shaped == glyphs) s!"{line}\n{shaped}"
  if let some face := face? then testSubset last.1 face used
  IO.println s!"{count} texts in {texts}"

def main (arguments : List String) : IO UInt32 := runTests do
  unless ← isTexLiveComplete do
    IO.println "The complete TeX Live is not installed, so there are not all fonts to test."
    return
  let fonts := (← texLive) / "fonts"
  if let texts :: _ := arguments then return ← testTexts fonts texts
  testMappings (fonts / "misc" / "xetex" / "fontmapping")
  let files ← texLiveFiles
  testNames files
  testMath files
  testTexts fonts "Tests/data/shaping.txt"
  testTexts ((← referenceFolder []) / "harfbuzz") "Tests/data/apple.txt"
