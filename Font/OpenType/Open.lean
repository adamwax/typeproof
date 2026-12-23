import Font.OpenType.Choose
import Font.OpenType.Lists
import Font.OpenType.Mapping
import Font.OpenType.Sized
import Font.OpenType.StandIns
import Std.Data.HashMap
import Tex.Files

/-!
# Opening fonts

XeTeX asks the system for a font by its name. A document here can use the fonts of its project and those of TeX Live, wherever
it's compiled. `fonts.txt` has the names of the latter, since there are thousands of them. A line is what `NamedFont.line` makes
of a font, and `lake exe list-fonts` writes them.
-/

namespace Font.OpenType

/-- The font to open for a name. -/
structure Chosen where
  font : NamedFont
  /-- The part of the variant that isn't done by choosing the font. -/
  variant : String
  standIn? : Option StandIn := none

/-- The only script that it's to be opened for. -/
private def Chosen.script? (chosen : Chosen) : Option Tag := chosen.standIn?.bind (·.script?)

/-- What a document gets for the name of a font. -/
structure OpenedFont where
  font : SizedFont
  /-- The file that it's in, by the name to read it with, and which of its fonts it is. -/
  file : String
  number : Nat
  /-- What replaces characters before the font sees them. -/
  mapping? : Option Mapping
  /-- What XeTeX writes into the log about options that mean nothing to it. -/
  complaints : Array String
  /-- What to tell the author if this isn't the font that the document asked for. -/
  substitution? : Option String
  /-- What can take the place of the font that the document asked for, if that isn't here. -/
  standIns : Array Chosen

/-- The scripts that the document can use the font for, also those for which another one takes its place. -/
def OpenedFont.scripts (opened : OpenedFont) : Array Tag :=
  opened.standIns.foldl (init := opened.font.face.scripts) fun scripts standIn =>
    scripts ++ standIn.script?.toArray.filter (!scripts.contains ·)

/-- The fonts of TeX Live. -/
private def texLive : Thunk (Array NamedFont) := .mk fun _ =>
  ((include_str "fonts.txt").splitOn "\n").toArray.filterMap NamedFont.ofLine?

/-- The font of TeX Live that has a name for PostScript. -/
def ofTeXLive? (postScriptName : String) : Option NamedFont := texLive.get.find? (·.postScriptName == postScriptName)

/-- A font that has been read. -/
private structure Found where
  file : String
  number : Nat
  face : Face
  /-- Its name, and that with all that the document asked for. -/
  shortName : String
  wholeName : String
  substitution? : Option String := none

/-- The fonts that a document can open. They stay in memory once they're read, because a document needs most of them at several
sizes. -/
structure Library where
  private mk ::
  private files : Tex.FileAccess
  private faces : IO.Ref (Std.HashMap (String × Nat) Face)
  private mappings : IO.Ref (Std.HashMap String Mapping)
  private opened : IO.Ref (Std.HashMap (String × Int) OpenedFont)
  /-- The fonts in the project, and those that TeX Live has beyond `texLive`, once someone has asked for a name. -/
  private own : IO.Ref (Option (Array NamedFont))
  private others : IO.Ref (Option (Array NamedFont))

namespace Library

def make (files : Tex.FileAccess) : IO Library :=
  return { files, faces := ← IO.mkRef {}, mappings := ← IO.mkRef {}, opened := ← IO.mkRef {}, own := ← IO.mkRef none, others := ← IO.mkRef none }

variable (library : Library)

/-- Returns what makes the library forget all that it reads from now on. -/
def remember : BaseIO (BaseIO Unit) := do
  let faces ← library.faces.get
  let mappings ← library.mappings.get
  let opened ← library.opened.get
  let own ← library.own.get
  let others ← library.others.get
  return do
    library.faces.set faces
    library.mappings.set mappings
    library.opened.set opened
    library.own.set own
    library.others.set others

private def face? (file : String) (number : Nat) : IO (Option Face) := do
  if let some face := (← library.faces.get)[(file, number)]? then return face
  let some data ← library.files.read file | return none
  let .ok face := Face.ofBytes data number | return none
  unless face.hasOutlines do return none
  library.faces.modify (·.insert (file, number) face)
  return face

/-- The face of a font, if that's here and has the script that it's to be opened for. -/
private def faceOf? (chosen : Chosen) : IO (Option Face) :=
  return (← library.face? chosen.font.file chosen.font.number).filter fun face => chosen.script?.all face.scripts.contains

/-- The face for texts in a script, which belongs to another font if that takes the place of this one for them. -/
def faceFor (opened : OpenedFont) (script : Tag) : IO Face := do
  let others := if opened.font.face.scripts.contains script then #[] else opened.standIns.filter (·.script? == some script)
  return (← others.findSomeM? library.faceOf?).getD opened.font.face

/-- What the fonts in some files are called. -/
private def namesIn (files : Array String) : IO (Array NamedFont) :=
  files.flatMapM fun file => return (← library.files.read file).elim #[] (NamedFont.ofFile file)

/-- The fonts in the project. -/
private def ownFonts : IO (Array NamedFont) := do
  if let some own := ← library.own.get then return own
  let own ← library.namesIn (← library.files.ownFiles fileEndings)
  library.own.set own
  return own

private def otherFonts : IO (Array NamedFont) := do
  if let some others := ← library.others.get then return others
  let files := Std.HashSet.ofArray (texLive.get.map (·.file))
  let others ← library.namesIn ((← library.files.treeFiles fileEndings).filter (!files.contains ·))
  library.others.set others
  return others

/-- How a family is called whose name differs from another one only in capital letters, which mean nothing in style sheets. -/
def spelled? (name : String) : IO (Option String) := do
  let isIt (other : String) : Bool := other.toLower == name.toLower
  return ((← library.ownFonts) ++ texLive.get).findSome? (·.families.find? isIt)

/-- Finds a font by a name. Those in the project come before all others. -/
private def named? (name variant : String) (size : Float) : IO (Option Chosen) := do
  let own ← library.ownFonts
  if let some (font, variant) := choose? (own ++ texLive.get) name variant size then return some { font, variant }
  return (choose? (own ++ (← library.otherFonts)) name variant size).map fun (font, variant) => { font, variant }

/-- Finds the fonts that can take the place of one that isn't here, the best one first. If a family has more than two weights, only the
usual ones count, since the bold font would be a lighter or a heavier one otherwise. -/
private def inPlaceOf (name variant : String) (size : Float) : IO (Array Chosen) := do
  let some (standIns, style) := standInsFor? name | return #[]
  let fonts := texLive.get ++ (← library.otherFonts)
  return standIns.filterMap fun (standIn : StandIn) => do
    let family := fonts.filter (·.families.contains standIn.present)
    let hasMore := (family.map (·.weight)).toList.eraseDups.length > 2
    let isUsual := (·.styles.any ["Regular", "Book", "Italic", "Oblique", "Bold", "Bold Italic", "Bold Oblique"].contains)
    let fonts := if hasMore then family.filter isUsual else fonts
    let (font, variant) ← choose? fonts standIn.present s!"{style}/{variant}" size
    return { font, variant, standIn? := standIn }

private def mapping? (name fontName : String) : IO (Option Mapping × Array String) := do
  if let some mapping := (← library.mappings.get)[name]? then return (mapping, #[])
  let complain (problem : String) : Option Mapping × Array String := (none, #[s!"Font mapping `{name}.tec' for font `{fontName}' {problem}"])
  let some file ← library.files.read s!"{name}.tec" | return complain "not found."
  let .ok mapping := Mapping.ofBytes file | return complain "not usable;\nbad mapping file or incorrect mapping type."
  library.mappings.modify (·.insert name mapping)
  return (mapping, #[])

/-- Tells the author which package of TeX Live has a font, if that isn't here. -/
private def blame (chosen : Chosen) : IO Unit := do
  let { file, package, .. } := chosen.font
  if package.isEmpty || (← library.files.read file).isSome then return
  let missing := chosen.standIn?.elim s!"{file} isn't installed" fun { missing, .. } =>
    s!"{missing} isn't installed, and neither is {file}, which could take its place"
  throw <| .userError s!"{missing}. The package {package} of TeX Live has it"

/-- Opens a font. `name` is all that a document writes between quotation marks. A negative size is a part of the one that the font
is made for, in thousandths. If `isExact` holds, there is no font for the name of one that isn't here. This throws what to tell the author
if TeX Live has the font in a package that isn't here. -/
def open? (name : String) (size : Int) (isExact : Bool := false) : IO (Option OpenedFont) := do
  if let some known := (← library.opened.get)[(name, size)]? then return if isExact && known.substitution?.isSome then none else known
  let { source, variant, options := given } := FontName.parse name
  let options := Options.parse given
  let points : Float := .ofInt size / 65536
  let read? (chosen : Chosen) : IO (Option Found) := do
    let { file, number, fullNames, postScriptName, .. } := chosen.font
    let shortName := fullNames.getD 0 postScriptName
    let wholeName := shortName ++ (if chosen.variant.isEmpty then "" else s!"/{chosen.variant}") ++ if given.isEmpty then "" else s!":{given}"
    return (← library.faceOf? chosen).map ({ file, number, face := ·, shortName, wholeName, substitution? := chosen.standIn?.map (·.notice) })
  let (found?, chosen?, wanted) ← match source with
    | .file file number => do
      let files := if fileEndings.any (file.toLower.endsWith ·) then [file] else fileEndings.map (file ++ ·) ++ [file]
      let found? ← files.findSomeM? fun file => return (← library.face? file number).map ({ file, number, face := ·, shortName := name, wholeName := name })
      let font? := texLive.get.find? (files.contains ·.file)
      pure (found?, font?.map ({ font := ·, variant }), (System.FilePath.mk file).fileStem.getD file)
    | .name wanted => do
      let chosen? ← library.named? wanted variant points
      pure (← chosen?.bindM read?, chosen?, wanted)
  let standIns ← if isExact || found?.isSome || chosen?.isSome then pure #[] else library.inPlaceOf wanted variant points
  let fitting := standIns.filter (·.script?.all (· == options.script))
  let found? ← found?.elim (fitting.findSomeM? read?) (pure ∘ some)
  let some { file, number, face, shortName, wholeName, substitution? } := found?
    | (chosen? <|> fitting[0]?).forM library.blame; return none
  let (mapping?, complaints) ← match options.mapping with
    | some mapping => library.mapping? mapping shortName
    | none => pure (none, #[])
  let opened := {
    font := .make face wholeName options size, file, number, mapping?, substitution?, standIns
    complaints := complaints ++ options.unknown.map fun option => s!"Unknown feature `{option}' in font `{shortName}'." }
  library.opened.modify (·.insert (name, size) opened)
  return opened

end Library

end Font.OpenType
