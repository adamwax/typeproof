import Tex.Dvipdfmx.Pictures

/-!
# All `\special`s

What `xdvipdfmx` doesn't know either is ignored with a warning.
-/

namespace Tex.Dvipdfmx

open Engine (TexM)

/-! ## Pages -/

/-- Gives the page that is being shipped out another size, in PDF points. -/
private def resizePage (width height : Float) : TexM Unit := do
  let size (points : Float) : Tex.Scaled := (points * scaledPerPoint).round.toInt64.toInt
  if width > 0 && height > 0 then
    (← Engine.env).pages.modify fun pages => pages.modify (pages.size - 1) ({ · with width := size width, height := size height })

/-- Carries out `pdf:pagesize`. -/
private def setPageSize : SpecialM Unit := do
  if ← readKeyword "default" then return
  let { width?, height?, .. } ← readPlacement
  resizePage (width?.getD 0) (height?.getD 0)

/-- Carries out `papersize`, which comes from `dvips`. -/
private def setPaperSize : SpecialM Unit := do
  if (← nextByte) == '='.toUInt8 then modify (· + 1)
  let width ← readLength
  if (← nextByte) == ','.toUInt8 then modify (· + 1)
  resizePage width (← readLength)

/-- Carries out `landscape`, which comes from `dvips`. -/
private def turnPaper : TexM Unit := do
  (← Engine.env).pages.modify fun pages => pages.modify (pages.size - 1) fun page =>
    { page with width := max page.width page.height, height := min page.width page.height }

/-- Gets ready for a page whose origin is at a place on the paper. -/
def startPage (x y : Tex.Scaled) : TexM Unit := do
  changeSpecials fun state => { state with page := {}, resources := state.pageResources }
  startGraphics x y

/-- Ends what must not go on over the end of a page. -/
def endPage : TexM Unit := do
  leavePage
  endGraphics

/-- Adds to the page what macros want besides its text, once that is there. -/
def completePage : TexM Unit := do
  let { background?, pageStart, pageEnd, page := entries, resources, .. } ← specials
  let write (dict : Pdf.Dict) : ByteArray := Pdf.Serialize.items dict .empty
  (← Engine.env).pages.modify fun pages => pages.modify (pages.size - 1) fun page =>
    let points (length : Tex.Scaled) : Float := Float.ofInt length / scaledPerPoint
    let operators (content : ByteArray) : Array Mark := if content.isEmpty then #[] else #[.literal 0 page.height content]
    let paper := background?.elim #[] fun color => operators (color.painting (points page.width) (points page.height))
    { page with
      marks := operators pageStart ++ paper ++ page.marks ++ operators pageEnd
      attributes := write ⟨entries.entries.filter fun (key, _) => !ownKeys.contains key⟩
      resources := write resources }
where
  ownKeys : List String := ["Type", "Parent", "Contents", "Resources", "Annots"]

/-! ## Commands -/

private def readVersion (change : Nat → State → State) : SpecialM Unit := do
  let version := (← readFloat).toUInt64.toNat
  changeSpecials (change version)

private def readRest (change : ByteArray → State → State) : SpecialM Unit := do
  skipBlanks
  let content ← rest
  changeSpecials (change content)

/-- The commands after `pdf:`, by their names. -/
private def pdfCommands : Thunk (Std.HashMap String (SpecialM Unit)) := .mk fun _ =>
  let commands : List (List String × SpecialM Unit) := [
    (["bcolor", "begincolor", "bc"], beginColor), (["ecolor", "endcolor", "ec"], endColor),
    (["scolor", "setcolor", "sc"], setColor),
    (["bgcolor", "bgc", "bbc", "bbg"], do doBackground (← readPdfColor)),
    (["btrans", "begintransform", "begintrans", "bt"], beginTransform),
    (["etrans", "endtransform", "endtrans", "et"], restoreGraphics),
    (["literal"], doLiteral), (["content"], doContent), (["code"], doCode),
    (["bcontent"], beginContent), (["econtent"], restoreGraphics),
    (["object", "obj"], makeObject), (["stream"], makeStream false), (["fstream"], makeStream true),
    (["put"], put), (["close"], closeObject), (["pageresources"], addPageResources),
    (["docinfo"], addInfo), (["docview"], addView), (["names"], addNames),
    (["destination", "dest"], addDestination), (["outline", "out"], addBookmark),
    (["annotation", "annotate", "annot", "ann"], addAnnotation),
    (["bannot", "beginann", "bann"], beginLink), (["eannot", "endann", "eann"], endLink),
    (["link"], switchLinks true), (["nolink"], switchLinks false),
    (["image", "img", "epdf"], addImage),
    (["bform", "beginxobj", "bxobj"], beginForm), (["eform", "endxobj", "exobj"], endForm),
    (["usexobj", "uxobj"], useDrawing),
    (["pagesize"], setPageSize),
    (["bop"], readRest fun pageStart state => { state with pageStart }),
    (["eop"], readRest fun pageEnd state => { state with pageEnd }),
    (["majorversion"], readVersion fun majorVersion state => { state with majorVersion }),
    (["minorversion"], readVersion fun minorVersion state => { state with minorVersion }),
    (["trailerid"], do
      let id ← readObject
      changeSpecials ({ · with trailerId? := some id })),
    /- Strings are in UTF-8 here, whatever macros say about them. -/
    (["tounicode"], pure ())]
  commands.foldl (init := {}) fun known (names, command) => names.foldl (·.insert · command) known

/-- Carries out `dvipdfmx:config`, which has the letter and the value of an option of `xdvipdfmx`. Only those count that make a
difference here. -/
private def configure : SpecialM Unit := do
  match ← readWord with
  | "g" =>
    let linkMargin ← readFloat
    changeSpecials ({ · with linkMargin })
  | "z" =>
    let level ← readFloat
    changeSpecials ({ · with isCompressed := level > 0 })
  | "C" =>
    let flags := (Engine.decode (← rest)).trimAscii
    if flags == "0x40" || flags == "64" then changeSpecials ({ · with hasObjectStreams := false })
  | _ => return

/-- The commands after `x:`. -/
private def xeTeXCommands : List (String × SpecialM Unit) := [
  ("gsave", saveGraphics), ("grestore", restoreGraphics),
  ("scale", do transform (Pdf.Matrix.scale (← readFloat) (← readFloat))),
  ("rotate", do transform (rotation (← readFloat)))]

/-- Carries out a command, and tells the author if that fails. -/
private def run (name : String) (command : SpecialM Unit) (special : Special) (position : Nat) : TexM Unit := do
  match ← ((command.run special).run position).run with
  | .ok _ => return
  | .error problem =>
    warn problem
    warn s!"Interpreting special command {name} failed."
    let text := Engine.decode special.text
    warn s!">> xxx \"{if text.length > 60 then s!"{text.take 57}..." else text}\""

/-- Carries out a `\special` at a place on the paper. -/
def carryOut (text : ByteArray) (x y : Tex.Scaled) : TexM Unit := do
  coverMarks
  let special : Special := { text, x, y }
  let start := Pdf.Syntax.skipWhile Pdf.Syntax.isSpace text 0
  let after? (prefix_ : String) : Option Nat :=
    if Pdf.Syntax.startsWith text start prefix_ then some (start + prefix_.utf8ByteSize) else none
  let nameAt (position : Nat) : TexM (String × Nat) := do
    match ← ((readWord.run special).run position).run with
    | .ok found => return found
    | .error _ => return ("", position)
  let unknown : TexM Unit := do
    let text := Engine.decode text
    warnOnce s!"Unknown special ignored: {if text.length > 60 then s!"{text.take 57}..." else text}"
  if let some position := after? "pdf:" then
    let (name, position) ← nameAt position
    match pdfCommands.get[name]? with
    | some command => run s!"{name} (pdf:)" command special position
    | none => unknown
  else if let some position := after? "x:" then
    let (name, position) ← nameAt position
    match xeTeXCommands.lookup name with
    | some command => run s!"{name} (x:)" command special position
    | none => unknown
  else if let some position := after? "dvipdfmx:" then
    let (name, position) ← nameAt position
    match name with
    | "config" => run name configure special position
    | "catch_phantom" => run name setStrut special position
    | _ => unknown
  else
    let (name, position) ← nameAt start
    match name with
    | "color" => run name doColor special position
    | "background" => run name (do doBackground (← readColor)) special position
    | "pdfcolorstack" => run name useStack special position
    | "pdfcolorstackinit" => run name makeStack special position
    | "papersize" => run name setPaperSize special position
    | "landscape" => turnPaper
    | "" | "src" | "header" => pure ()
    | _ => unknown

end Tex.Dvipdfmx
