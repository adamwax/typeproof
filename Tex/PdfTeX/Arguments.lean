import Tex.Engine.TokenLists

/-!
# What pdfTeX's primitives read, and how they complain
-/

namespace Tex.Engine

/-- Ends the job because a primitive cannot do what it is asked to. -/
def pdfError (place message : String) : Proc Unit := proc do
  normalizeSelector
  printErr s!"{if ← isXeTeX.get then "Error" else "pdfTeX error"} ({place}): {message}"
  help #[]
  succumb

/-- Ends the job because of something in a file or on a finished page, so that no line of the input is to blame. -/
def pdfFailure (message : String) : Proc Unit := proc do
  normalizeSelector
  printLn
  printNl s!"!pdfTeX error: {message}"
  history.set fatalErrorStop
  jumpOut

/-- What pdfTeX's primitives have done so far. -/
def pdfState : TexM PdfTex.State := do (← env).pdf.get

def changePdfState (change : PdfTex.State → PdfTex.State) : TexM Unit := do (← env).pdf.modify change

/-- Sets what an operand of `lastItemCmd` gives. -/
def setPdfItem (code value : Int32) : TexM Unit := pdfItems.set (code - pdfTeXVersionCode) value

/-- Prints a warning, after the name of what it is about in parentheses if there is one. One that starts with `pdftex`
comes from a part of pdfTeX that leaves a line blank before it. -/
def warnAbout (place message : String) (startsLine : Bool := true) : Proc Unit := proc do
  if startsLine then printLn
  if message.startsWith "pdftex" then printLn
  print (if place.isEmpty then "pdfTeX warning: " else s!"pdfTeX warning ({place}): ")
  print message
  printLn
  if (← history.get) == spotless then history.set warningIssued

/-- Warns about a command that does nothing yet, but only the first time. -/
def warnIgnored (chr : Int32) : Proc Unit := proc do
  if (← pdfState).ignored.contains chr then return
  changePdfState fun state => { state with ignored := state.ignored.insert chr }
  if let some name ← primitiveName? extensionCmd chr then warnAbout "" s!"\\{name} is not supported and ignored"

/-- The characters of a token list that has a reference count, as they would be written to a file. -/
def textOf (list : Pointer) : TexM ByteArray := do
  let start ← poolPtr.get
  let setting ← selector.get
  selector.set newString
  tokenShow list
  selector.set setting
  strRoom 1
  let mut bytes := .empty
  for k in upTo start ((← poolPtr.get) - 1) do bytes := bytes.push (← poolChar k).toUInt32.toUInt8
  poolPtr.set start
  return bytes

/-- The characters in a parameter that holds a token list. -/
def parameterText (list : Pointer) : TexM ByteArray := if list == null then pure .empty else textOf list

/-- Reads a text in braces, and returns the characters of its expansion. -/
def scanPdfText : TexM ByteArray := do
  let list ← scanExpandedText
  let text ← textOf list
  flushList list
  return text

/-- Reads the name of a file in braces. Quotation marks do not belong to the name. -/
def scanPdfFile : TexM String := do
  return decode ((← scanPdfText).foldl (init := .empty) fun name byte => if byte == '"'.toUInt8 then name else name.push byte)

/-- How messages about an included PDF start. -/
def aboutIncluded (file : String) : String := s!"pdftex (file {file}): PDF inclusion: "

/-- Lets an included page say which transparency group the page or form around it is. Only one can do that. pdfTeX warns about
all others, and about those that come without a page. -/
private def nameGroup (file : String) : Proc Unit := proc do
  if (← pdfState).awaitsGroup then changePdfState ({ · with awaitsGroup := false })
  else if (← pdfSuppressWarningPageGroup.get) == 0 then
    warnAbout "" (aboutIncluded file ++ "multiple pdfs with page group included in a single page")

/-- Names the files in the log that have objects and images in the PDF, as far as it does not have their names yet. In draft
mode it gets no images, and XeTeX's log never has the names. -/
def nameFiles : Proc Unit := proc do
  if ← isXeTeX.get then return
  let { extras, namedObjects, namedImages, groupedPages, settled?, .. } ← pdfState
  for object in extras.objects.extract namedObjects do
    if let some file := object.file? then print s!"<<{file}>>"
  if !settled?.any (·.draftMode > 0) then
    for image in extras.images.extract namedImages do
      print s!" <{image.file}{if image.isCopied then " (PNG copy)" else ""}"
      if groupedPages.contains image.object then nameGroup image.file
      print ">"
  changePdfState ({ · with namedObjects := extras.objects.size, namedImages := extras.images.size })

/-- The number for the next object that macros can refer to. -/
def newObject : TexM Nat := do
  (← env).pdf.modifyGet fun state =>
    let object := state.extras.objectCount + 1
    (object, { state with extras.objectCount := object })

/-- The object of a page, which can be one that is still to come. Pages are counted from 1. -/
def pageObject (page : Nat) : TexM Nat := do
  if let some object := (← pdfState).pageObjects[page]? then return object
  let object ← newObject
  changePdfState fun state => { state with pageObjects := state.pageObjects.insert page object }
  return object

/-- The object of a destination in the document's structure, which can be one that is still to come. -/
def elementObject (name : String) : TexM Nat := do
  if let some object := (← pdfState).elementObjects[name]? then return object
  let object ← newObject
  changePdfState fun state => { state with elementObjects := state.elementObjects.insert name object }
  return object

end Tex.Engine
