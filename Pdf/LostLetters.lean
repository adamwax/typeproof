import Font.Load
import Font.OpenType.Open
import Font.Virtual
import Pdf.Sources
import Std.Data.HashSet

/-!
# Letters that are missing in the PDF

If a font does not have a letter, there is a gap or a box in its place. TeX's log says so, but it also has the letters of texts that
macros only measure. So this looks for them on the pages. An OpenType font sets its glyph 0 for each letter that it does not have. A TeX
font sets nothing, so the engine keeps in mind where it has read the letter. It is missing if nothing on the pages comes from there.

`remedies.txt` says what a document can use for such letters. A line has the fonts that it is for, what to tell the author, with a `*` for
the letters, and the letters that it helps with. Among OpenType fonts, `Chinese` stands for all that have Chinese characters and `text` for
the others. TeX fonts are `formula` in formulas. Elsewhere they are `encoded` if the document asks for their encoding, and else `old`.
-/

namespace Pdf.LostLetters

open Font.OpenType (Face NamedFont traits)
open Sources (SourceText)
open Tex (MarkPlace)

/-- A letter that an OpenType font does not have. -/
structure Missing where
  /-- Its font in `Tex.Document.wordFonts`. -/
  font : Nat
  char : UInt32
  place : MarkPlace
deriving Inhabited

/-- What the pages say. -/
structure Findings where
  missing : Array Missing := #[]
  /-- The places of letters that TeX fonts do not have, if something on the pages comes from there all the same. -/
  used : Std.HashSet MarkPlace := {}

/-- Looks at everything on the pages. -/
def search (document : Tex.Document) : Findings := Id.run do
  let { pages, extras, wordFonts, lostLetters, letterPlaces, .. } := document
  let mut found : Findings := {}
  if wordFonts.isEmpty && lostLetters.isEmpty then return found
  let wanted := Std.HashSet.ofArray (lostLetters.map (·.place))
  let faces := wordFonts.map fun { data, number, .. } => Thunk.mk fun _ => (Face.ofBytes data number).toOption
  for page in pages ++ extras.forms.map (·.page) do
    let mut place : MarkPlace := {}
    for mark in page.marks do
      match mark with
      | .source file line column => place := { file, line, column }
      | .word font _ _ { text, glyphs, .. } =>
        if !wanted.isEmpty || glyphs.any (·.id == 0) then
          let mut offset := 0
          for char in text, i in [0:text.size] do
            let start := glyphs.foldl (init := 0) fun start { cluster, .. } => if cluster ≤ i then max start cluster else start
            let here := { place with column := place.column + offset }
            if wanted.contains here then found := { found with used := found.used.insert here }
            if glyphs.any (fun { id, cluster, .. } => id == 0 && cluster == start) && faces[font]!.get.any (!·.has char) then
              found := { found with missing := found.missing.push { font, char, place := letterPlaces.getD (char, here) here } }
            offset := offset + (Char.ofNat char.toNat).utf8Size
        place := { place with column := place.column + mark.sourceSize }
      | _ =>
        let size := mark.sourceSize
        if size > 0 && wanted.contains place then found := { found with used := found.used.insert place }
        place := { place with column := place.column + size }
  return found

/-! ## Names -/

/-- What people call a font. -/
structure FontName where
  family : String
  /-- What makes it another font than the usual one of its family. -/
  style : String := ""
deriving BEq, Hashable, Inhabited

private def FontName.of (font : NamedFont) : FontName where
  family := font.families[0]?.getD font.postScriptName
  style := (if font.isBold then " Bold" else "") ++ if font.isItalic then " Italic" else ""

private def nameOfWordFont (font : Tex.WordFont) : FontName :=
  let named? := (Face.ofBytes font.data font.number).toOption.bind (NamedFont.ofFace? font.file font.number)
  named?.elim { family := (System.FilePath.mk font.file).fileStem.getD font.file } .of

/-- A TeX font goes by the name of its outlines. A virtual font has them from others. If they have no name either, it is that for TeX
without the size at its end. -/
private def nameOfTeXFont (files : Tex.FileAccess) (changes : Array Tex.PdfTex.FontMapChange) (name : String) : IO FontName := do
  let virtual? := (← files.read s!"{name}.vf").bind fun file => (Font.VirtualFont.parse file).toOption
  let name := (virtual?.bind (·.fonts[0]?)).elim name (·.name)
  let entry? := (← Font.FontMap.load files changes #[name]).1[name]?
  if let some font := entry?.bind (·.postScriptName) |>.bind Font.OpenType.ofTeXLive? then return .of font
  let program? ← (entry?.bind (·.fontFile)).bindM files.read
  let family := ((program?.bind (Font.Type1.parse · |>.toOption)).map (·.family)).getD ""
  return { family := if family.isEmpty || family == name then (name.dropEndWhile Char.isDigit).copy else family }

/-! ## The source -/

private def isCommand (text : SourceText) (index : Nat) : Bool := text.byteAt index == 0x5C

/-- What stands at an index in the source: a command, the start or the end of an environment, or else a character. -/
private def writtenAt (text : SourceText) (index : Nat) : String :=
  let size (isPart : Char → Bool) (start : Nat) : Nat :=
    ((List.range' start 60).takeWhile fun index => isPart (Char.ofUInt8 (text.byteAt index))).length
  let taken (size : Nat) : String := (String.fromUTF8? (text.bytes.extract index (index + size))).getD ""
  if isCommand text index then
    let command := taken (max 2 (1 + size Char.isAlpha (index + 1)))
    if command != "\\begin" && command != "\\end" then command
    else taken (command.length + size (· != '}') (index + command.length) + 1)
  else
    let lead := text.byteAt index
    taken (if lead < 0xC0 then 1 else if lead < 0xE0 then 2 else if lead < 0xF0 then 3 else 4)

/-- The index of a letter in the source, or of the command that brings it. The engine gives what comes from `\begin{NAME}` the place of the name. -/
private def startOf (text : SourceText) (index : Nat) : Nat :=
  let before? := ["\\begin{", "\\end{"].find? fun command =>
    command.length ≤ index && String.fromUTF8? (text.bytes.extract (index - command.length) index) == some command
  index - before?.elim 0 (·.length)

private def commandOf (written : String) : Option String := if written.startsWith "\\" then some written else none

/-- Where the author loads the package or class that has brought a letter to a place, directly or through others, and the name of that file. Few
authors know what is in it, even if it is in their project. -/
private def loading? (document : Tex.Document) (texts : Array SourceText) (place : MarkPlace) (char : UInt32) : Option (MarkPlace × String) := do
  let { sources, openers, packagePlaces, .. } := document
  let { file, .. } ← (packagePlaces.getD place #[]).find? fun { file, line, column } =>
    texts[file]?.any fun text => writtenAt text (text.indexOf line column) == (Char.ofNat char.toNat).toString
  let opener := openers.getD file {}
  guard (opener.line > 0)
  return (opener, (System.FilePath.fileName sources[file]!).getD "")

/-- What a line has up to the letter, which the web client looks for in it. If that is long, dots stand for its start. -/
private def excerpt (text : SourceText) (line index : Nat) : String :=
  let before := (String.fromUTF8? (text.bytes.extract (text.indexOf line 0) index)).getD ""
  let shown := before.trimAsciiStart.copy ++ writtenAt text index
  if shown.length ≤ 50 then shown else "..." ++ (shown.drop (shown.length - 47)).copy

/-! ## What to tell the author -/

/-- A letter that is missing in the PDF. -/
structure Loss where
  font : FontName
  /-- How it is written, or its number if nobody can see it. -/
  letter : String
  /-- Its number in Unicode, if that is known. -/
  char? : Option UInt32
  place : MarkPlace
  /-- The command that brings it, or the package or class, unless the author has typed the letter itself. -/
  command? : Option String
  isMath : Bool
  /-- What `remedies.txt` calls its font. -/
  audience : List String
deriving Inhabited

/-- How a character is written in a message. A mark needs something to stand on. If there is nothing to be seen of it even with the right
font, it cannot be missing. -/
def written? (char : UInt32) : Option String :=
  let { category, isIgnorable, .. } := traits char
  let char := Char.ofNat char.toNat
  if isIgnorable || [.cc, .cf, .zs, .zl, .zp].contains category then none
  else if [.cn, .co, .cs].contains category then some s!"U+{(String.ofList (Nat.toDigits 16 char.toNat)).toUpper}"
  else if category.isMark then some s!"◌{char}"
  else some char.toString

/-- The letters that are missing in the PDF. -/
private def lossesOf (files : Tex.FileAccess) (document : Tex.Document) (texts : Array SourceText) (found : Findings) : IO (Array Loss) := do
  let { fonts, wordFonts, lostLetters, extras, .. } := document
  let at? (place : MarkPlace) (char : UInt32) : Option (MarkPlace × String × Option String) := do
    guard (place.line > 0)
    let text ← texts[place.file]?
    if let some (place, name) := loading? document texts place char then return (place, "", some name)
    let index := startOf text (text.indexOf place.line place.column)
    let written := writtenAt text index
    return ({ place with column := index - text.indexOf place.line 0 }, written, commandOf written)
  let mut losses := #[]
  let wordNames := wordFonts.map fun font => Thunk.mk fun _ => nameOfWordFont font
  let isForMath (font : Tex.WordFont) : Bool := font.options.script == Font.OpenType.tag "math"
  let audienceOf (font : Tex.WordFont) (family : String) : List String :=
    if isForMath font then []
    else if (Face.ofBytes font.data font.number).toOption.any (·.has '一'.val) then ["Chinese"] else [family, "text"]
  for { font, char, place } in found.missing do
    let some (place, _, command?) := at? place char | continue
    let some letter := written? char | continue
    let name := wordNames[font]!.get
    losses := losses.push {
      font := name, letter, char? := char, place, command?, isMath := isForMath wordFonts[font]!
      audience := audienceOf wordFonts[font]! name.family }
  let encoding := "\\usepackage[T1]{fontenc}"
  let isEncoded := texts.any fun text => (((String.fromUTF8? text.bytes).getD "").splitOn "\n").any (·.trimAsciiStart.startsWith encoding)
  let hasMath := fonts.any fun { name, .. } => (name.splitOn "script=math").length > 1
  let mut names : Std.HashMap String FontName := {}
  let mut known : Std.HashSet (FontName × String × MarkPlace) := {}
  for { font, char, place, isMath } in lostLetters do
    if found.used.contains place then continue
    let some (place, source, command?) := at? place char | continue
    let typed? := if command?.isSome then none else (source.toList.head?.map (·.val)).filter fun typed => typed > 0x7F || typed == char
    let char? := if char > 0xFF then some char else typed?
    -- Nobody knows which letter that is, or whether it is to be seen at all.
    if char?.isNone && !(isMath && command?.isSome) then continue
    let some letter := char?.elim (some source) written? | continue
    let { name, .. } := fonts[font]!
    if !names.contains name then names := names.insert name (← nameOfTeXFont files extras.fontMap name)
    let name := names[name]!
    if known.contains (name, letter, place) then continue
    known := known.insert (name, letter, place)
    losses := losses.push {
      font := name, letter, char?, place, command?, isMath
      audience := if char ≤ 0xFF then [] else if isMath then if hasMath then [] else ["formula"] else if isEncoded then ["encoded"] else ["old"] }
  return losses

/-- A line of `remedies.txt`. -/
structure Remedy where
  audience : String
  words : String
  /-- The first and the last character of each run of them. -/
  runs : Array (Nat × Nat)

def remedies : Thunk (List Remedy) := .mk fun _ =>
  let number (text : String) : Nat := text.toUTF8.foldl (init := 0) fun number byte => number * 16 + ((Syntax.hexValue? byte).getD 0).toNat
  ((include_str "remedies.txt").splitOn "\n").filterMap fun line => match line.splitOn "\t" with
    | [audience, words, runs] => some { audience, words, runs := (Pdf.words runs).map fun run => match run.splitOn "-" with
        | [first, last] => (number first, number last)
        | _ => (number run, number run) }
    | _ => none

/-- Whether it helps with a character. The runs also go over numbers that no character has. -/
def Remedy.has (remedy : Remedy) (char : UInt32) : Bool :=
  (traits char).category != .cn && remedy.runs.any fun (first, last) => first ≤ char.toNat && char.toNat ≤ last

/-- Some of these letters, and how many others there are. -/
def enumerate (letters : Array String) : String :=
  let shown := if letters.size ≤ 5 then letters else letters.extract 0 3 |>.push s!"{letters.size - 3} others"
  match shown.back? with
  | some last => if shown.size == 1 then last else s!"{", ".intercalate shown.pop.toList} and {last}"
  | none => ""

/-- What the document can use for these letters, with their numbers in Unicode. What has the most of them comes first. -/
private partial def advice (remedies : List Remedy) (count : Nat) (letters : Array (String × UInt32)) : String :=
  let best := remedies.foldl (init := ("", #[])) fun best remedy =>
    let has := letters.filter (remedy.has ·.2)
    if has.size > best.2.size then (remedy.words, has) else best
  if best.2.isEmpty then "" else
    let all := if best.2.size < count then enumerate (best.2.map (·.1)) else if count == 1 then "it" else "them all"
    s!" {best.1.replace "*" all}.{advice remedies count (letters.filter fun letter => !best.2.contains letter)}"

/-- What to tell the author about the letters that are missing in one font. If a `command?` brings them, the message names it. -/
private def message (name : String) (command? : Option String) (losses : Array Loss) : String :=
  let letters := losses.foldl (init := #[]) fun letters { letter, .. } => if letters.contains letter then letters else letters.push letter
  let known := losses.foldl (init := #[]) fun known { letter, char?, .. } =>
    if known.any (·.1 == letter) then known else known ++ (char?.map (letter, ·)).toArray
  let audience := losses[0]!.audience
  let purpose := command?.elim "" (s!" for {·}")
  let statement := match letters with
    | #[letter] => s!"{name} has no “{letter}”{purpose}, so {if losses.size == 1 then "it is" else s!"{losses.size} of them are"} missing in the PDF."
    | _ => s!"{name} has none of the characters {enumerate letters}{purpose}, so {losses.size} characters are missing in the PDF."
  statement ++ advice (remedies.get.filter (audience.contains ·.audience)) letters.size known

/-- What to tell the author about all letters that are missing. `texts` has the contents of the document's source files. Each message has
two lines. The second one says where the first letter is, and the web client reads it. -/
def report (files : Tex.FileAccess) (document : Tex.Document) (texts : Array ByteArray) (found : Findings) : IO (Array String) := do
  if found.missing.isEmpty && document.lostLetters.isEmpty then return #[]
  let texts := texts.map SourceText.ofBytes
  let losses ← lossesOf files document texts found
  let order := compareLex (compareOn (·.command?.isSome)) (compareOn Loss.place)
  let losses := losses.qsort fun a b => (order a b).isLT
  -- The usual font of a family speaks for the others if it does not have a letter either.
  let usual := Std.HashSet.ofArray ((losses.filter (·.font.style.isEmpty)).map fun { font, letter, .. } => (font.family, letter))
  let nameOf (loss : Loss) : String :=
    let { family, style } := loss.font
    if usual.contains (family, loss.letter) then family else family ++ style
  -- A command such as `\maketitle` has a message for itself. One for a letter that also stands in the source has none, and neither has one in a
  -- formula, where commands stand for letters.
  let typed := Std.HashSet.ofArray ((losses.filter (·.command?.isNone)).map fun loss => (nameOf loss, loss.letter))
  let groupOf (loss : Loss) : String × List String × Option String :=
    let name := nameOf loss
    (name, loss.audience, if loss.isMath || typed.contains (name, loss.letter) then none else loss.command?)
  let groups := losses.foldl (init := #[]) fun groups loss =>
    let group := groupOf loss
    if groups.contains group then groups else groups.push group
  return groups.map fun group@(name, _, command?) =>
    let losses := losses.filter (groupOf · == group)
    let { file, line, column } := losses[0]!.place
    let text := texts[file]!
    s!"leantex Warning: {message name command? losses}\n   -- {document.sources.getD file ""}, line {line}: \
      {excerpt text line (text.indexOf line column)}"

end Pdf.LostLetters
