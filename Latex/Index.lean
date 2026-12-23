import Latex.Bibliography
import Latex.Definition
import Latex.Engine
import Latex.Prose

/-! Reads a file for its labels, for the commands that it defines and uses, for what can be cited from it, and for how long it
is. -/

namespace Latex

open Argument
open Collab (FileIndex Label Meaning Publication WordCount)
open Web.Highlight (Language State after findEnd headingLevel isLetter isMathEnvironment isVerbatimEnvironment languageOf)
open Web.Text (byteAt scan between)

namespace Index

/-- Something that labels can belong to. -/
private structure Part where
  /-- The name of an environment, without the star that turns its number off, or of a heading. -/
  name : String
  /-- What its labels are listed as, or `none` if they belong to what is around it. -/
  kind : Option String := none
  title : Option String := none
  /-- Where what it says starts. -/
  start : Nat
  /-- The places of its labels among all of them. -/
  labels : List Nat := []

private structure Reading where
  /-- While the file is being read, `line` has the byte offset of a label. -/
  labels : Array Label := #[]
  publications : Array Publication := #[]
  commands : Array String := #[]
  uses : Std.HashMap String Nat := ∅
  meanings : Array Meaning := #[]
  /-- The files that it reads, each with the byte offset of the command for it. -/
  reads : Array (String × Nat) := #[]
  /-- The options of its class. -/
  classOptions : String := ""
  mainLanguage : Option String := none
  /-- The environments that are open, innermost first. -/
  environments : List Part := []
  heading : Option Part := none

/-- How many environments inside each other are followed. -/
private def deepest : Nat := 100

/-- How much of a file is read to say how something begins, in bytes. -/
private def excerptLength : Nat := 400

/-- How long the body of a command can be to be of use in a title, in bytes. -/
private def longestMeaning : Nat := 200

/-- Formulas in which each row has a number. -/
private def tables : List String := ["align", "gather", "flalign", "alignat", "eqnarray", "IEEEeqnarray"]

private def lists : List String := ["enumerate", "itemize", "description"]

private def floats : List String :=
  ["subfigure", "subtable", "figure", "table", "algorithm", "listing", "scheme", "chart"]

/-- Environments that only arrange what is in them. -/
private def frames : List String := [
  "document", "abstract", "appendices", "proof", "frame", "center", "flushleft", "flushright", "quote", "quotation",
  "minipage", "multicols", "columns", "column", "tabular", "tabularx", "threeparttable", "adjustbox", "landscape", "spacing",
  "array", "split", "aligned", "alignedat", "gathered", "cases", "matrix", "pmatrix", "bmatrix", "vmatrix", "smallmatrix",
  "tikzpicture", "scope", "axis", "thebibliography"]

/-- A piece of source on one line, without comments and labels. -/
private def flattened (source : String) : String :=
  let pieces := (" ".intercalate ((source.splitOn "\n").map withoutComment)).splitOn "\\label{"
  let kept := pieces.take 1 ++ (pieces.drop 1).map fun piece => ((piece.dropWhile (· != '}')).drop 1).copy
  let words := (String.join kept).splitToList fun c => c.isWhitespace || c == '&'
  " ".intercalate (words.filter (!["", "\\nonumber", "\\notag"].contains ·))

/-- The text between two byte offsets, of which `stop` can be inside a character. -/
private def excerpt (text : String) (start stop : Nat) : String :=
  let isInside (index : Nat) : Bool := byteAt text index &&& 0xC0 == 0x80
  let stop := min stop (start + excerptLength)
  between text start (((List.range 4).map (stop - ·)).find? (!isInside ·) |>.getD start)

/-- A title as readers see it, or its source if someone here has to explain a command in it. -/
private def titleOf (source : String) (length : Nat := 120) : String :=
  if hasOwnCommands source then excerpt (flattened source) 0 source.utf8ByteSize else shortened (readable source) length

/-- Titles the labels of a part that ends at `stop`. -/
private def Reading.finish (reading : Reading) (text : String) (part : Part) (stop : Nat) : Reading :=
  if part.labels.isEmpty then reading
  else
    let title := part.title.getD <|
      let source := flattened (excerpt text part.start stop)
      if part.kind == some "equation" then shortened source 100 else titleOf source 100
    { reading with labels := part.labels.foldl (init := reading.labels) fun labels place =>
        labels.modify place fun label => if label.title.isEmpty then { label with title } else label }

/-- Adds a label to what is around it: the innermost environment that can have one, or a heading that came after its start. -/
private def Reading.addLabel (reading : Reading) (name : String) (index : Nat) : Reading :=
  let owner := reading.environments.find? (·.kind.isSome)
  let heading := reading.heading.filter fun heading => owner.all (·.start < heading.start)
  let part := heading <|> owner
  let label := { name, kind := (part.bind (·.kind)).getD "", title := (part.bind (·.title)).getD "", line := index }
  let place := reading.labels.size
  { reading with
    labels := reading.labels.push label
    environments := if heading.isSome then reading.environments
      else inInnermost reading.environments fun part => { part with labels := place :: part.labels } }
where
  inInnermost : List Part → (Part → Part) → List Part
    | [], _ => []
    | part :: outer, change => if part.kind.isSome then change part :: outer else part :: inInnermost outer change

/-- What the labels in an environment belong to that starts before `index`. -/
private def part (text name : String) (index : Nat) : Part :=
  let name := (name.dropSuffix "*").copy
  if isMathEnvironment name || name == "subequations" then
    let start := if name == "alignat" || name == "IEEEeqnarray" then skipBraces text index 1 else index
    { name, kind := some "equation", start }
  else if let some kind := floats.find? (name.endsWith ·) then { name, kind := some kind, title := some "", start := index }
  else if lists.contains name || frames.contains name then { name, start := index }
  else
    let title := (brackets? text index).map fun options => titleOf (options.of text)
    { name, kind := some name, title := title.filter (!·.contains '='), start := skipBrackets text index }

private def Reading.start (reading : Reading) (part : Part) : Reading :=
  { reading with environments := (part :: reading.environments).take deepest }

private def Reading.stop (reading : Reading) (text name : String) (index : Nat) : Reading :=
  let name := (name.dropSuffix "*").copy
  let (inner, outer) := reading.environments.span (·.name != name)
  match outer with
  | [] => reading
  | part :: outer => { (inner ++ [part]).foldl (·.finish text · index) reading with environments := outer }

/-- Goes on with the next row of a formula or the next entry of a list, if the innermost environment is one of `names`. -/
private def Reading.goOn (reading : Reading) (text : String) (names : List String) (kind : String) (stop next : Nat) : Reading :=
  match reading.environments with
  | part :: outer =>
    if names.contains part.name then
      { reading.finish text part stop with environments := { name := part.name, kind := some kind, start := next } :: outer }
    else reading
  | [] => reading

private def Reading.addHeading (reading : Reading) (text name : String) (index : Nat) : Reading :=
  match braces? text (skipBrackets text (skipStar text index)) with
  | some title =>
    { reading with heading := some { name, kind := some name, title := some (titleOf (title.of text)), start := index } }
  | none => reading

/-- Titles the float around a caption, and the labels that come before it. -/
private def Reading.addCaption (reading : Reading) (text : String) (index : Nat) : Reading :=
  match braces? text (skipBrackets text (skipStar text index)) with
  | some caption =>
    let title := titleOf (caption.of text)
    let (inner, outer) := reading.environments.span (·.title != some "")
    match outer with
    | float :: outer =>
      let float := { float with title := some title }
      { reading.finish text float index with environments := inner ++ float :: outer }
    | [] => reading
  | none => reading

/-- The value of a key among options such as `caption={Sorting}, label=lst:sort`. -/
private def option? (options key : String) : Option String := do
  let value := (← (options.splitOn s!"{key}=")[1]?)
  return (if value.startsWith "{" then (value.drop 1).takeWhile (· != '}') else value.takeWhile (· != ',')).trimAscii.copy

/-- Adds the label of a listing, which is one of its options. -/
private def Reading.addListing (reading : Reading) (text : String) (start index : Nat) : Reading :=
  let options := (brackets? text index).elim "" (·.of text)
  match option? options "label" with
  | some name =>
    let title := titleOf ((option? options "caption").getD "")
    { reading with labels := reading.labels.push { name, kind := "listing", title, line := start } }
  | none => reading

/-- Adds what a `\bibitem` lists, which goes on up to the next one. -/
private def Reading.addPublication (reading : Reading) (text key : String) (index : Nat) : Reading :=
  let title := shortened (readable (flattened (excerpt text index (stop index)))) 200
  { reading with publications := reading.publications.push { key, author := "", title, year := "" } }
where
  stop (index : Nat) : Nat :=
    let next := scan text (· == 0x5C) index
    let isLast := ["\\bibitem", "\\end{"].any fun command => between text next (next + command.utf8ByteSize) == command
    if inside : !isLast ∧ index ≤ next ∧ next < text.utf8ByteSize then stop (next + 2) else next
  termination_by text.utf8ByteSize - index

/-- Adds the languages that the options of a package or a class ask for. -/
private def Reading.addLanguages (reading : Reading) (text name : String) (index : Nat) : Reading :=
  let options := (brackets? text index).elim "" (·.of text)
  match name, braces? text (skipBrackets text index) with
  | "documentclass", _ => { reading with classOptions := options }
  | "setmainlanguage", some language | "setdefaultlanguage", some language =>
    { reading with mainLanguage := variant? (language.of text) options <|> reading.mainLanguage }
  | "PassOptionsToPackage", some options =>
    if (braces? text options.next).any (·.of text == "babel") then
      { reading with mainLanguage := mainLanguage? (options.of text) <|> reading.mainLanguage }
    else reading
  | "usepackage", some package | "RequirePackage", some package =>
    let packages := ((package.of text).splitOn ",").map (·.trimAscii.copy)
    if packages.contains "babel" then
      { reading with mainLanguage := mainLanguage? options <|> reading.mainLanguage <|> mainLanguage? reading.classOptions }
    else { reading with mainLanguage := reading.mainLanguage <|> packages.findSome? dictionary? }
  | _, _ => reading

/-- Adds a file that this one reads. The name of its folder can be an argument of its own. -/
private def Reading.addRead (reading : Reading) (text : String) (start stop : Nat) (hasFolder : Bool) : Reading × Nat :=
  let add (name : String) (next : Nat) : Reading × Nat :=
    ({ reading with reads := reading.reads.push (name.trimAscii.copy, start) }, next)
  match braces? text stop with
  | some folder => if !hasFolder then add (folder.of text) folder.next
    else match braces? text folder.next with
      | some name => add s!"{(folder.of text).dropEndWhile (· == '/')}/{name.of text}" name.next
      | none => (reading, stop)
  | none =>
    let first := scan text (0x20 < ·) stop
    let last := scan text (fun byte => byte ≤ 0x20 || byte == 0x5C || byte == 0x7D || byte == 0x25) first
    if first == stop || first == last then (reading, stop) else add (between text first last) last

/-- Reads the command `name` between the byte offsets `start` and `stop`, and returns where reading goes on. -/
private def Reading.addCommand (reading : Reading) (text name : String) (start stop : Nat) : Reading × Nat :=
  let count (reading : Reading) (name : String) : Reading :=
    { reading with uses := reading.uses.alter name fun count => some (count.getD 0 + 1) }
  match name, braces? text stop with
  | "begin", some environment =>
    let name := environment.of text
    let reading := count reading s!"\\begin\{{name}}"
    let next := environment.next
    if isVerbatimEnvironment name then
      let reading := if name == "lstlisting" then reading.addListing text start next else reading
      (reading, (findEnd text name next).getD text.utf8ByteSize)
    else (reading.start (part text name next), next)
  | "end", some environment => (reading.stop text (environment.of text) start, environment.next)
  | _, _ =>
    let reading := count reading s!"\\{name}"
    match name with
    | "label" => match braces? text (skipBrackets text stop) with
      | some label => (reading.addLabel (label.of text) start, label.next)
      | none => (reading, stop)
    | "caption" => (reading.addCaption text stop, stop)
    | "item" => (reading.goOn text lists "item" start (skipBrackets text stop), stop)
    | "bibitem" => match braces? text (skipBrackets text stop) with
      | some key => (reading.addPublication text (key.of text) key.next, key.next)
      | none => (reading, stop)
    | "lstinputlisting" => (reading.addListing text start stop, stop)
    | "input" | "include" | "subfile" | "subfileinclude" => reading.addRead text start stop false
    | "import" | "subimport" | "includefrom" | "subincludefrom" => reading.addRead text start stop true
    | "documentclass" | "usepackage" | "RequirePackage" | "PassOptionsToPackage" | "setmainlanguage" | "setdefaultlanguage" =>
      (reading.addLanguages text name stop, stop)
    | "verb" | "lstinline" =>
      let mark := byteAt text (skipStar text stop)
      (reading, scan text (fun byte => byte == mark || byte == 0x0A) (skipStar text stop + 1) + 1)
    | _ =>
      if (headingLevel name).isSome then (reading.addHeading text name stop, stop)
      else match Definition.read? text name stop with
        | some { names, meaning, next } =>
          let meaning := meaning.filter fun { name, body, .. } => body.utf8ByteSize ≤ longestMeaning && !name.contains '@'
          ({ reading with commands := reading.commands ++ names, meanings := reading.meanings ++ meaning.toArray }, next)
        | none => (reading, stop)

private partial def Reading.read (reading : Reading) (text : String) (index : Nat) : Reading :=
  let start := scan text (fun byte => byte == 0x5C || byte == 0x25) index
  if text.utf8ByteSize ≤ start then reading
  else if byteAt text start == 0x25 then reading.read text (scan text (· == 0x0A) start)
  else
    let stop := scan text (!isLetter ·) (start + 1)
    if start + 1 < stop then
      let (reading, next) := reading.addCommand text (between text (start + 1) stop) start stop
      reading.read text next
    else if byteAt text stop == 0x5C then
      (reading.goOn text tables "equation" start (skipBrackets text (stop + 1))).read text (stop + 1)
    else reading.read text (stop + 1)

/-- Replaces the byte offsets of labels, which are in order, by the numbers of their lines. -/
private def withLines (text : String) (labels : Array Label) : List Label :=
  let (labels, _) := labels.foldl (init := (#[], 0, 0)) fun (labels, line, index) label =>
    let line := lineAt index label.line line
    (labels.push { label with line }, line, label.line)
  labels.toList
where
  lineAt (index stop line : Nat) : Nat :=
    if index < stop then lineAt (index + 1) stop (if byteAt text index == 0x0A then line + 1 else line) else line

/-- What `survey` has found up to a line. -/
private structure Survey where
  /-- What is open where the line starts, and its byte offset. -/
  state : State := []
  start : Nat := 0
  words : WordCount := {}
  /-- The files that are read before it, and then those that are not. -/
  known : Array (String × Option String) := #[]
  rest : List (String × Nat)

/-- Goes through the lines of a file once more, for the words in it, and for the language in which it reads other files. -/
private def survey (text : String) (reads : Array (String × Nat)) : Survey :=
  (text.splitOn "\n").foldl (init := { rest := reads.toList }) fun { state, start, words, known, rest } line =>
    let next := start + line.utf8ByteSize + 1
    let (here, rest) := rest.span (·.2 < next)
    { state := after .tex line state
      start := next
      words := words + WordCount.ofLine line state
      known := known ++ here.toArray.map fun (name, index) =>
        (name, languageOf (after .tex (between line 0 (index - start)) state))
      rest }

private def source (text : String) : FileIndex :=
  let reading := ({} : Reading).read text 0
  let reading := reading.environments.foldl (·.finish text · text.utf8ByteSize) reading
  let { words, known := reads, .. } := survey text reading.reads
  { labels := withLines text reading.labels
    publications := reading.publications.toList
    commands := (reading.commands.filter (!·.contains '@')).toList
    uses := (reading.uses.toList.filter (!·.1.contains '@'))
    meanings := reading.meanings.toList
    words
    reads := reads.toList
    program := (Engine.asked? text).map (·.name)
    language := spellcheck? text
    mainLanguage := reading.mainLanguage <|> mainLanguage? reading.classOptions }

end Index

/-- Whether a file can have something that others in its project write about. -/
def hasIndex (path : String) : Bool := Language.ofPath path != .plain

/-- What a file has that others in its project write about. -/
def index (path text : String) : FileIndex :=
  match Language.ofPath path with
  | .tex => Index.source text
  | .bib => { publications := (Bibliography.entries text).toList }
  | .plain => {}

end Latex
