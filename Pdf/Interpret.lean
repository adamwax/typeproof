import Pdf.Stamp

/-! Running content streams. -/

namespace Pdf

namespace Canvas

@[inline] def modifyGraphics (f : Graphics → Graphics) (canvas : Canvas) : Canvas :=
  { canvas with graphics := f canvas.graphics }

def modifyPen (f : Pen → Pen) (canvas : Canvas) : Canvas :=
  canvas.modifyGraphics fun graphics => { graphics with pen := f graphics.pen }

def readCap (value : Float) : LineCap :=
  if value == 1 then .round else if value == 2 then .square else .butt

def readJoin (value : Float) : LineJoin :=
  if value == 1 then .round else if value == 2 then .bevel else .miter

/-- A pattern of nothing but zeros means a solid line. -/
def setDash (lengths : Object) (phase : Float) (canvas : Canvas) : Canvas :=
  let dash := lengths.toItems.map fun length => (length.toFloat?.getD 0)
  canvas.modifyPen ({ · with dash := if dash.all (· ≤ 0) then #[] else dash, dashPhase := phase })

def readBlend? (name : String) : Option BlendMode :=
  if name == "Compatible" then some .normal else BlendMode.names.lookup name

def setColor (isFill : Bool) (space : ColorSpace) (ink : Ink) (canvas : Canvas) : Canvas :=
  if canvas.ignoresColor then canvas
  else canvas.modifyGraphics fun graphics =>
    if isFill then { graphics with fillSpace := space, fill := ink }
    else { graphics with strokeSpace := space, stroke := ink }

/-- Chooses a colour space. Some files do so before every word, so spaces that take long to read are kept. -/
def setSpace (context : Context) (isFill : Bool) (name : Object) (canvas : Canvas) : Canvas :=
  let named := colorSpaces context
  let choose (space : ColorSpace) (canvas : Canvas) : Canvas :=
    canvas.setColor isFill space (.plain (space.toColor space.initial))
  let source := match name.toName?.map named.get with
    | some (.ref number _) | some (.array #[.name "ICCBased", .ref number _]) => some number
    | _ => none
  match source.bind (canvas.spaces[·]?) with
  | some space => choose space canvas
  | none => match ColorSpace.read context.file named name 8 with
    | some space => choose space <| match source with
      | some number => { canvas with spaces := canvas.spaces.insert number space }
      | none => canvas
    | none => canvas

/-- Reads the components of a colour, followed by a name if it is a pattern. -/
def setComponents (context : Context) (isFill : Bool) (space : ColorSpace) (operands : Operands) (canvas : Canvas) : Canvas :=
  let color := space.toColor operands.values
  match operands.last with
  | .name name =>
    let pattern := context.file.get (context.file.getDict context.resources "Pattern") name
    canvas.setColor isFill space (.pattern pattern color)
  | _ => canvas.setColor isFill space (.plain color)

def readSoftMask (context : Context) (mask : Dict) (matrix : Matrix) : SoftMask :=
  let { file, .. } := context
  let group := file.get mask "G"
  let space := ColorSpace.read file {} ((file.getDict group.toDict "Group").get "CS") 8
  let backdrop := file.getFloats mask "BC"
  { group, matrix
    kind := if (file.get mask "S").toName? == some "Luminosity" then .luminosity else .alpha
    backdrop := if backdrop.isEmpty then none else space.map (·.toColor backdrop) }

/-- Applies one entry of a dictionary of graphics state parameters. -/
def setParameter (run : Run) (context : Context) (key : String) (value : Object) (canvas : Canvas) : Canvas :=
  let value := context.file.resolve value
  let number := value.toFloat?.getD 0
  let item (index : Nat) : Object := value.toItems.getD index .null
  match key with
  | "LW" => canvas.modifyPen ({ · with width := number })
  | "LC" => canvas.modifyPen ({ · with cap := readCap number })
  | "LJ" => canvas.modifyPen ({ · with join := readJoin number })
  | "ML" => canvas.modifyPen ({ · with miterLimit := number })
  | "D" => canvas.setDash (context.file.resolve (item 0)) ((item 1).toFloat?.getD 0)
  | "CA" => canvas.modifyGraphics ({ · with strokeAlpha := number })
  | "ca" => canvas.modifyGraphics ({ · with fillAlpha := number })
  | "Font" => canvas.endSpan.modifyGraphics ({ · with face := some (context.face (item 0)), size := (item 1).toFloat?.getD 0 })
  | "BM" =>
    let names := match value with
      | .array items => items.filterMap Object.toName?
      | value => value.toName?.toArray
    let blend := (names.findSome? readBlend?).getD .normal
    if blend == canvas.graphics.blend then canvas
    else { canvas.isolate.modifyGraphics ({ · with blend }) with blends := true }.emit (.blend blend)
  | "SMask" =>
    let hasMask := canvas.graphics.opened.any fun opened => match opened with | .mask _ => true | .save => false
    let canvas := if hasMask then canvas.close run context else canvas
    match value with
    | .dict mask =>
      let mask := readSoftMask context mask canvas.graphics.matrix
      canvas.modifyGraphics (fun graphics => { graphics with opened := .mask mask :: graphics.opened })
        |>.emit (.beginGroup 1 .normal)
    | _ => canvas
  | _ => canvas

/-- Draws an image over the unit square. `id` is the number of its object, or 0. -/
def drawImage (context : Context) (dict : Dict) (raw : ByteArray) (id : Nat) (canvas : Canvas) : Canvas :=
  let { file, .. } := context
  let { matrix, fill, fillAlpha, .. } := canvas.graphics
  let place := ({ d := -1, f := 1 } : Matrix) * matrix
  match canvas.imageIndex[id]? with
  | some index => canvas.emit (.image index place fillAlpha)
  | none =>
    let named := colorSpaces context
    let ink? := if file.isTrue dict "ImageMask" then match fill with | .plain color | .pattern _ color => some color else none
    -- All that an image depends on tells it from others.
    let name := hash (file.follow 8 (.stream dict raw), file.follow 8 (.dict named), ink?)
    match context.images[name]?.or (Picture.read file named dict raw (ink?.getD {}) name context.mostUnpacked?) with
    | none => canvas
    | some image =>
      let index := canvas.images.size
      let cost := if image.data matches .packed _ then 0 else image.width * image.height / 64
      { canvas.spend cost with
        images := canvas.images.push image
        imageIndex := if id == 0 || ink?.isSome then canvas.imageIndex else canvas.imageIndex.insert id index }
        |>.emit (.image index place fillAlpha)

/-- Counts a picture that fills a box of the current space. -/
def addPicture (box : Rectangle) (canvas : Canvas) : Canvas :=
  let { isApart, isHidden, .. } := canvas
  let (number, canvas) := canvas.countNext
  if isApart || isHidden then canvas
  else
    let unit : Matrix := { a := box.width, d := box.height, e := box.left, f := box.low }
    { canvas with pictures := canvas.pictures.push { number, place := unit * canvas.graphics.matrix } }

/-- What tells a picture that is a form from all that would look different. There is no such name if it may have parts that are hidden, or if a
pattern of the page could show in it. A page with very many pictures has small ones, which are read in no time. -/
def nameFigure? (context : Context) (dict : Dict) (raw : ByteArray) (canvas : Canvas) : Option UInt64 := do
  let { matrix, pen, fill, stroke, fillAlpha, strokeAlpha, blend, .. } := canvas.graphics
  let (.plain fill, .plain stroke) := (fill, stroke) | none
  guard (dict.contains "Resources" && !context.file.catalog.contains "OCProperties" && canvas.pictures.size ≤ 100)
  let form := dict.only ["BBox", "DecodeParms", "Filter", "Group", "Matrix", "Resources", "Same"]
  return hash (context.file.follow 12 (.stream form raw), context.bounds, matrix, pen, (fill, stroke), (fillAlpha, strokeAlpha), blend)

/-- Adds a picture to the page. All glyphs in it have its number. -/
def showFigure (figure : Figure) (canvas : Canvas) : Canvas :=
  let { commands, glyphs, images, shown, .. } := canvas
  let canvas := { canvas with commands := #[], glyphs := #[], images := #[] }
  let text := figure.text.map fun span => { span with numbers := span.numbers.map fun _ => shown - 1 }
  let canvas := match text[0]? with
    | some first =>
      let canvas := { canvas.endSpan with span := first }.endSpan
      { canvas with text := canvas.text ++ text.extract 1 text.size }
    | none => canvas
  let own := figure.commands.map fun
    | .glyph glyph place paint => .glyph (glyphs.size + glyph) place paint
    | .stamp glyph place fill? stroke? => .stamp (glyphs.size + glyph) place fill? stroke?
    | .image image place alpha => .image (images.size + image) place alpha
    | command => command
  { canvas.spend figure.cost with
    commands := commands ++ own, glyphs := glyphs ++ figure.glyphs, images := images ++ figure.images
    blends := canvas.blends || figure.blends, isWhole := canvas.isWhole && figure.isWhole
    figures := canvas.figures.push figure }

/-- Draws a picture that is a form, unless it is known what that adds to the page. A form that shows text is taken to choose the font itself.
However much there is in the picture, it leaves some of the budget for the text around it. -/
def drawFigure (run : Run) (context : Context) (dict : Dict) (raw : ByteArray) (canvas : Canvas) : Canvas :=
  let kept := canvas.budget / 10
  let draw (canvas : Canvas) : Canvas :=
    let canvas := (canvas.spend kept).drawForm run context (.stream dict raw)
    { canvas with budget := canvas.budget + kept }
  match canvas.nameFigure? context dict raw with
  | none => draw canvas
  | some name => match context.figures[name]? with
    | some figure => canvas.showFigure figure
    | none =>
      let { graphics, shown, budget, .. } := canvas
      let { commands, glyphs, images, text, blends, isWhole, budget := rest, .. } := draw { graphics, shown, budget, isApart := true }
      canvas.showFigure { name, commands, glyphs, images, text, blends, isWhole, cost := budget - rest }

/-- Hides what is drawn from here on, unless `shows`. It still counts. -/
def hideUnless (shows : Bool) (canvas : Canvas) : Canvas :=
  { canvas with isHidden := canvas.isHidden || !shows }

/-- Draws an image or a form. The forms that TeX makes of parts of its pages are called `Fm1`, `Fm2` and so on. -/
def drawObject (run : Run) (context : Context) (name : String) (canvas : Canvas) : Canvas :=
  match canvas.stampNamed? name, canvas.graphics.colors? with
  | some stamp, some (fill, stroke) => canvas.addPicture stamp.box |>.press stamp fill stroke
  | _, _ =>
  let entry := context.objects.get.getD name .null
  match context.file.resolve entry with
  | .stream dict raw =>
    let { isHidden, .. } := canvas
    let canvas := canvas.hideUnless (context.layers.shows (dict.get "OC"))
    let canvas : Canvas := match (context.file.get dict "Subtype").toName? with
      | some "Form" =>
        let isPart := name.startsWith "Fm"
        let matrix := (Matrix.ofFloats? (context.file.getFloats dict "Matrix")).getD {}
        let box := (Rectangle.ofFloats? (context.file.getFloats dict "BBox")).map (·.transform matrix)
        let canvas := if isPart then canvas else canvas.addPicture (box.getD default)
        if isPart then canvas.drawForm run context (.stream dict raw) isPart
        else if canvas.isHidden then canvas
        else
          let (stamp?, canvas) := canvas.makeStamp run context name dict raw
          match stamp?, canvas.graphics.colors? with
          | some stamp, some (fill, stroke) => canvas.press stamp fill stroke
          | _, _ =>
            if canvas.isApart then canvas.drawForm run context (.stream dict raw) else canvas.drawFigure run context dict raw
      | some "Image" =>
        let canvas := canvas.addPicture { left := 0, low := 0, right := 1, high := 1 }
        if canvas.isHidden then canvas
        else canvas.drawImage context dict raw (match entry with | .ref number _ => number | _ => 0)
      | _ => canvas
    { canvas with isHidden }
  | _ => canvas

/-- Starts a marked piece of content. It may belong to a layer, and its text may be another than its characters stand for. -/
def beginMark (context : Context) (operands : Operands) (canvas : Canvas) : Canvas :=
  let { file, layers, resources, .. } := context
  let properties := match operands.other 1 with
    | .name name => (file.getDict resources "Properties").get name
    | properties => properties
  let isShown := operands.name 0 != "OC" || layers.shows properties
  let actualText? := (file.get (file.resolve properties).toDict "ActualText").toBytes?.map CMap.textString
  let canvas := if actualText?.isSome then canvas.endSigns else canvas
  let mark : Mark := { wasHidden := canvas.isHidden, actualText? := actualText?.map (·, canvas.text.size) }
  { canvas.hideUnless isShown with marks := mark :: canvas.marks }

def endMark (canvas : Canvas) : Canvas :=
  match canvas.marks with
  | [] => canvas
  | { wasHidden, actualText? } :: marks =>
    let canvas := match actualText? with
      | some (text, first) => canvas.endSigns.replaceText (Spelling.fromLeft text) first
      | none => canvas
    { canvas with isHidden := wasHidden, marks }

open Syntax in
/-- Carries out an operator, which is given as `Syntax.operator` has it. -/
def operate (run : Run) (context : Context) (operator : UInt32) (operands : Operands) (canvas : Canvas) : Canvas :=
  let number (index : Nat) : Float := operands.number index
  let resource (kind : String) : Object := (context.file.getDict context.resources kind).get (operands.name 0)
  let matrix (_ : Unit) : Matrix :=
    { a := number 0, b := number 1, c := number 2, d := number 3, e := number 4, f := number 5 }
  match operator with
  | letters! "Tj" => canvas.showString run context (operands.string 0)
  | letters! "TJ" => canvas.showItems run context (operands.other 0).toItems
  | letters! "Td" => canvas.moveLine (number 0) (number 1)
  | letters! "Tf" => canvas.endSpan.modifyGraphics ({ · with face := some (context.face (resource "Font")), size := number 1 })
  | letters! "Tm" => canvas.setTextMatrix (matrix ())
  | letters! "BT" => canvas.setTextMatrix {}
  | letters! "ET" => canvas.endText
  | letters! "q" => canvas.save
  | letters! "Q" => canvas.restore run context
  | letters! "cm" => canvas.modifyGraphics fun graphics => { graphics with matrix := matrix () * graphics.matrix }
  | letters! "m" => canvas.moveTo (number 0) (number 1)
  | letters! "l" => canvas.lineTo (number 0) (number 1)
  | letters! "c" => canvas.curveTo (some (number 0, number 1)) (number 2) (number 3) (number 4) (number 5)
  | letters! "v" => canvas.curveTo none (number 0) (number 1) (number 2) (number 3)
  | letters! "y" => canvas.curveTo (some (number 0, number 1)) (number 2) (number 3) (number 2) (number 3)
  | letters! "h" => canvas.closePath
  | letters! "re" => canvas.addRectangle (number 0) (number 1) (number 2) (number 3)
  | letters! "S" => canvas.paintPath run context none true
  | letters! "s" => canvas.closePath.paintPath run context none true
  | letters! "f" | letters! "F" => canvas.paintPath run context (some .nonzero) false
  | letters! "f*" => canvas.paintPath run context (some .evenOdd) false
  | letters! "B" => canvas.paintPath run context (some .nonzero) true
  | letters! "B*" => canvas.paintPath run context (some .evenOdd) true
  | letters! "b" => canvas.closePath.paintPath run context (some .nonzero) true
  | letters! "b*" => canvas.closePath.paintPath run context (some .evenOdd) true
  | letters! "n" => canvas.paintPath run context none false
  | letters! "W" => { canvas with clipRule := some .nonzero }
  | letters! "W*" => { canvas with clipRule := some .evenOdd }
  | letters! "w" => canvas.modifyPen ({ · with width := number 0 })
  | letters! "J" => canvas.modifyPen ({ · with cap := readCap (number 0) })
  | letters! "j" => canvas.modifyPen ({ · with join := readJoin (number 0) })
  | letters! "M" => canvas.modifyPen ({ · with miterLimit := number 0 })
  | letters! "d" => canvas.setDash (operands.other 0) (number 1)
  | letters! "gs" =>
    (context.file.resolve (resource "ExtGState")).toDict.entries.foldl (init := canvas) fun canvas (key, value) =>
      canvas.setParameter run context key value
  | letters! "g" => canvas.setComponents context true .gray operands
  | letters! "G" => canvas.setComponents context false .gray operands
  | letters! "rg" => canvas.setComponents context true .rgb operands
  | letters! "RG" => canvas.setComponents context false .rgb operands
  | letters! "k" => canvas.setComponents context true .cmyk operands
  | letters! "K" => canvas.setComponents context false .cmyk operands
  | letters! "cs" => canvas.setSpace context true (operands.other 0)
  | letters! "CS" => canvas.setSpace context false (operands.other 0)
  | letters! "sc" | letters! "scn" => canvas.setComponents context true canvas.graphics.fillSpace operands
  | letters! "SC" | letters! "SCN" => canvas.setComponents context false canvas.graphics.strokeSpace operands
  | letters! "sh" =>
    let { matrix, fillAlpha, .. } := canvas.graphics
    canvas.fillShading context context.bounds.path .nonzero (context.file.resolve (resource "Shading")) matrix fillAlpha
  | letters! "Do" => canvas.drawObject run context (operands.name 0)
  | letters! "BMC" | letters! "BDC" => canvas.beginMark context operands
  | letters! "EMC" => canvas.endMark
  | letters! "Tc" => canvas.modifyGraphics ({ · with characterSpacing := number 0 })
  | letters! "Tw" => canvas.modifyGraphics ({ · with wordSpacing := number 0 })
  | letters! "Tz" => canvas.endSpan.modifyGraphics ({ · with stretch := number 0 / 100 })
  | letters! "TL" => canvas.modifyGraphics ({ · with leading := number 0 })
  | letters! "Tr" => canvas.modifyGraphics ({ · with mode := (number 0).toUInt64.toNat })
  | letters! "Ts" => canvas.endSpan.modifyGraphics ({ · with rise := number 0 })
  | letters! "TD" => canvas.modifyGraphics ({ · with leading := -number 1 }) |>.moveLine (number 0) (number 1)
  | letters! "T*" => canvas.nextLine
  | letters! "'" => canvas.nextLine.showString run context (operands.string 0)
  | letters! "\"" =>
    canvas.modifyGraphics ({ · with wordSpacing := number 0, characterSpacing := number 1 })
      |>.nextLine.showString run context (operands.string 2)
  | letters! "d1" => { canvas with ignoresColor := true }
  | _ => canvas

/-- Where the data of an image inside a content stream stops: at an `EI` of its own with text after it, from
`position` on. -/
partial def imageEnd (data : ByteArray) (position : Nat) : Nat :=
  match find? data "EI" position with
  | none => data.size
  | some found =>
    let isText (byte : UInt8) : Bool := Syntax.isSpace byte || (32 ≤ byte && byte < 127)
    let isAlone := (found == position || Syntax.isSpace (Syntax.byteAt data (found - 1)))
      && !Syntax.isRegular (Syntax.byteAt data (found + 2))
    if isAlone && (data.extract (found + 2) (found + 12)).data.all isText then found
    else imageEnd data (found + 1)

/-- Reads the dictionary of an image inside a content stream, which starts after `BI`, and draws the image. Returns the position after
that. If there is something else than keys and values, it is no image. -/
partial def drawInlineImage (context : Context) (data : ByteArray) (position : Nat) (canvas : Canvas) (entries : Array Object := #[]) :
    Nat × Canvas :=
  if Syntax.isWord data (Syntax.skipSpace data position) "ID" then
    let start := Syntax.skipSpace data position + 3
    let entries := (Array.range (entries.size / 2)).filterMap fun index => match entries[2 * index]! with
      | .name key => some (key, entries[2 * index + 1]!)
      | _ => none
    let dict := Picture.expandKeys ⟨entries⟩
    let isPlain := match context.file.get dict "Filter" with | .null | .array #[] => true | _ => false
    let stop := imageEnd data (start + if isPlain then Picture.plainSize context.file (colorSpaces context) dict else 0)
    (stop + 2, canvas.drawImage context dict (data.extract start stop) 0)
  else match Syntax.object data position with
    | .ok (value, next) => canvas.drawInlineImage context data next (entries.push value)
    | .error _ => (position, canvas)

open Syntax in
/-- Runs the operators from `position` on. `operands` holds what was read since the last one. -/
partial def runFrom (run : Run) (context : Context) (data : ByteArray) (position : Nat) (operands : Operands) (canvas : Canvas) :
    Canvas :=
  let start := Syntax.skipSpace data position
  if start ≥ data.size then canvas
  else if canvas.budget == 0 then canvas.leaveOut
  else
    let byte := Syntax.byteAt data start
    if Syntax.startsNumber byte then
      let stop := Syntax.numberEnd data start
      if stop == start then runFrom run context data (start + 1) operands canvas
      else runFrom run context data stop (operands.add (Syntax.float data start stop)) canvas
    else if Syntax.isRegular byte then
      let stop := Syntax.skipWhile Syntax.isRegular data start
      let operator := Syntax.operator data start stop
      if operator == letters! "BI" then
        let (next, canvas) := canvas.drawInlineImage context data stop
        runFrom run context data next operands.clear canvas
      else if operator == 0 && ["true", "false", "null"].any (Syntax.isWord data start) then
        runFrom run context data stop (operands.addOther .null) canvas
      else
        let canvas := (canvas.spend 1).operate run context operator operands
        runFrom run context data stop operands.clear canvas
    else match Syntax.object data start with
      | .ok (value, next) => runFrom run context data next (operands.addOther value) canvas
      | .error _ => runFrom run context data (start + 1) operands canvas

/-- Runs content streams, following forms, patterns and glyphs to a limited depth. -/
def runStream : (depth : Nat) → Run
  | 0 => fun _ _ canvas => canvas
  | depth + 1 => fun context data canvas =>
    let run := runStream depth
    (runFrom run context data 0 {} canvas).endSigns.finish run context

end Canvas

end Pdf
