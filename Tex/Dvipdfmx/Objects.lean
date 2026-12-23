import Tex.Dvipdfmx.Graphics

/-!
# Objects and the document

Macros give objects names, and add to them until the job ends. Some names are always there, such as `@catalog` and
`@resources`.
-/

namespace Tex.Dvipdfmx

open Engine (TexM changePdfState)
open Pdf (Dict Object)

/-! ## Named objects -/

/-- Says what a name stands for, which is possible only once. -/
def define (name : String) (meaning : Meaning) : TexM Unit := do
  let number ← objectNumber name
  if (← specials).objects[name]?.any (!·.meaning matches .unknown) then return ← warn s!"Object @{name} already defined."
  changeSpecials fun state => { state with objects := state.objects.insert name { number, meaning } }

/-- Carries out `pdf:obj`. -/
def makeObject : SpecialM Unit := do
  let name ← readName
  define name (.object (withPdfTexts (← readObject)))

/-- Carries out `pdf:stream`, whose content is a string, or a file if `isFile`. -/
def makeStream (isFile : Bool) : SpecialM Unit := do
  let name ← readName
  let content ← readString
  let content ← if isFile then
      match ← Engine.readBytes (Engine.decode content) with
      | some bytes => pure bytes
      | none => throw s!"Could not open file: {Engine.decode content}"
    else pure content
  let entries := (withPdfTexts (.dict (← readDict?))).toDict
  define name (.object (.stream (withoutLength entries) content))
where
  withoutLength (dict : Dict) : Dict := ⟨dict.entries.filter (·.1 != "Length")⟩

/-- Carries out `pdf:close`. -/
def closeObject : SpecialM Unit := do
  let name ← readName
  changeSpecials fun state => { state with objects := state.objects.modify name ({ · with isClosed := true }) }

/-- Carries out `pdf:put`. -/
def put : SpecialM Unit := do
  let name ← readName
  match name with
  | "resources" => useResources (← readDict)
  | "thispage" =>
    let entries ← readDict
    changeSpecials fun state => { state with page := addEntries state.page entries }
  | "catalog" =>
    let entries ← readDict
    changeSpecials fun state => { state with catalog := addEntries state.catalog entries }
  | "docinfo" =>
    let entries ← readDict
    changeSpecials fun state => { state with info := addEntries state.info entries }
  | "names" =>
    let entries ← readDict
    changeSpecials fun state => { state with names := addEntries state.names entries }
  | "pages" =>
    let entries ← readDict
    changeSpecials fun state => { state with pages := addEntries state.pages entries }
  | _ =>
    let some object := (← specials).objects[name]? | throw s!"Specified object not exist: {name}"
    if object.isClosed then throw s!"Object \"{name}\" already closed."
    let changed ← match object.meaning with
      | .object (.dict entries) => return ← change name (.dict (addEntries entries (← readTextDict)))
      | .object (.stream entries data) =>
        let more := ⟨(← readTextDict).entries.filter (·.1 != "Length")⟩
        pure (.stream (addEntries entries more) data)
      | .object (.array items) => pure (.array (← readMore items))
      | .drawing .. | .annotation => throw s!"Object \"{name}\" already closed."
      | _ => throw s!"Specified object not exist: {name}"
    change name changed
where
  change (name : String) (object : Object) : TexM Unit :=
    changeSpecials fun state => { state with objects := state.objects.modify name ({ · with meaning := .object object }) }
  readMore (items : Array Object) : SpecialM (Array Object) := do
    let mut items := items
    repeat
      let some item ← readObject? | break
      items := items.push (withPdfTexts item)
    return items

/-! ## The document -/

/-- Carries out `pdf:docinfo`. An empty text counts as none. -/
def addInfo : SpecialM Unit := do
  let entries ← readTextDict
  let isEmpty : Object → Bool | .string bytes => bytes.isEmpty | _ => false
  changeSpecials fun state => { state with info := addEntries state.info ⟨entries.entries.filter (!isEmpty ·.2)⟩ }

/-- Carries out `pdf:docview`. -/
def addView : SpecialM Unit := do
  let entries ← readTextDict
  changeSpecials fun state => { state with catalog := mergeEntries state.catalog entries }

/-- Carries out `pdf:pageresources`, for this page and those after it. -/
def addPageResources : SpecialM Unit := do
  let entries ← readDict
  let pageResources ← addResources (← specials).pageResources entries
  changeSpecials ({ · with pageResources })
  useResources entries

/-- Carries out `pdf:names`, which adds to a name tree: one name and its value, or several in brackets. -/
def addNames : SpecialM Unit := do
  let .name category ← readObject | throw "Expecting a name."
  let values ← match ← readObject with
    | .array items => pure items
    | name => pure #[name, ← readObject]
  let mut entries := #[]
  for k in [0:values.size / 2] do
    let .string name := values[2 * k]! | throw "Expecting a string."
    entries := entries.push (name, values[2 * k + 1]!)
  let known := (← specials).nameTrees.getD category #[]
  let tree := known ++ entries.filter fun (name, _) => !known.any (·.1 == name)
  changeSpecials fun state => { state with nameTrees := state.nameTrees.insert category tree }

/-- Carries out `pdf:dest`. -/
def addDestination : SpecialM Unit := do
  let name ← readString
  let place := (← readObject).toItems
  changeSpecials fun state => { state with destinations := state.destinations.push { name, place } }

/-- Carries out `pdf:outline`. A pair of brackets says whether the entry starts open, which it doesn't with a `-` in it. -/
def addBookmark : SpecialM Unit := do
  let isOpen ← if (← nextByte) == '['.toUInt8 then do
      modify (· + 1)
      let isOpen := (← nextByte) != '-'.toUInt8
      let { text, .. } ← read
      modify fun position => Pdf.Syntax.skipWhile (· != ']'.toUInt8) text position + 1
      pure isOpen
    else pure false
  let level := (← readFloat).toInt64.toInt
  let entries ← readTextDict
  changeSpecials fun state => { state with bookmarks := state.bookmarks.push { level, isOpen, entries } }

/-! ## The end of the job -/

/-- Makes an object for the PDF. -/
private def addObject (number : Nat) (object : Object) : TexM Unit := do
  let compress := (← specials).isCompressed
  let object : PdfTex.RawObject := match object with
    | .stream entries data => { number, content := data, stream := some (Pdf.Serialize.items entries .empty), compress }
    | object => { number, content := Pdf.Serialize.object object .empty }
  changePdfState fun state => { state with extras.objects := state.extras.objects.push object }

/-- Gives the writer what macros have made of each named object. -/
private def finishObjects : TexM Unit := do
  let objects := (← specials).objects.toArray.qsort (·.2.number < ·.2.number)
  for (name, { number, meaning, .. }) in objects do
    match meaning with
    | .object object => addObject number object
    | .unknown =>
      warn s!"Object @{name} used, but not defined. Replaced by null."
      addObject number Object.null
    | .annotation | .drawing .. => pure ()

/-- Makes the name trees that macros have added to, and returns what refers to them. -/
private def finishNames : TexM Dict := do
  let mut names := (← specials).names
  for (category, entries) in (← specials).nameTrees.toArray.qsort (·.1 < ·.1) do
    if category == "Dests" then continue
    let entries := entries.qsort fun a b => Pdf.Syntax.latin1 a.1 < Pdf.Syntax.latin1 b.1
    let number ← Engine.newObject
    addObject number (.dict ⟨#[("Names", .array (entries.flatMap fun (name, value) => #[.string name, value]))]⟩)
    names := names.insert category (.ref number 0)
  return names

/-- How a page is shown for a destination, given its height. -/
private def viewOf (height : Tex.Scaled) (place : Array Object) : TexM PdfTex.Destination := do
  let float? (k : Nat) : Option Float := place[k]?.bind (·.toFloat?)
  let number (k : Nat) : Float := (float? k).getD 0
  let along (k : Nat) : TexM Tex.Scaled := return (number k * scaledPerPoint).round.toInt64.toInt
  let down (k : Nat) : TexM Tex.Scaled := do
    if (float? k).isNone then return 0 else return height - (← along k)
  let at_ (x y : Tex.Scaled) (view : PdfTex.View) : PdfTex.Destination := { target := .number 0, x, y, view }
  match place[1]?.bind (·.toName?) with
  | some "XYZ" =>
    let zoom := number 4
    return at_ (← along 2) (← down 3) (.xyz (if zoom > 0 then some (zoom * 1000).round.toUInt64.toNat else none))
  | some "FitH" => return at_ 0 (← down 2) .fitH
  | some "FitV" => return at_ (← along 2) 0 .fitV
  | some "FitB" => return at_ 0 0 .fitB
  | some "FitBH" => return at_ 0 (← down 2) .fitBH
  | some "FitBV" => return at_ (← along 2) 0 .fitBV
  | some "FitR" =>
    let (left, bottom, right, top) := (← along 2, ← down 3, ← along 4, ← down 5)
    return at_ 0 0 (.fitR left bottom (right - left) (bottom - top))
  | _ => return at_ 0 0 .fit

/-- A string as macros could write it. -/
private def hexText (bytes : ByteArray) : ByteArray :=
  (bytes.foldl (init := ByteArray.empty.push '<'.toUInt8) fun out byte =>
    (out.push (Pdf.Serialize.hexDigit (byte >>> 4))).push (Pdf.Serialize.hexDigit (byte &&& 15))).push '>'.toUInt8

/-- Puts each destination on its page. If two have the same name, the first one counts. -/
private def finishDestinations : TexM Unit := do
  let pages ← (← Engine.env).pages.get
  let numbers := (← Engine.pdfState).pageObjects
  let mut pageOf : Std.HashMap Nat Nat := {}
  for (page, object) in numbers do pageOf := pageOf.insert object page
  let mut seen : Std.HashSet String := {}
  for { name, place } in (← specials).destinations do
    let key := Pdf.Syntax.latin1 name
    if seen.contains key then continue
    seen := seen.insert key
    let some (Object.ref object _) := place[0]? | continue
    let some index := pageOf[object]?.map (· - 1) | continue
    let some page := pages[index]? | continue
    let destination := { ← viewOf page.height place with target := .name (hexText name) }
    (← Engine.env).pages.modify fun pages => pages.modify index fun page =>
      { page with destinations := page.destinations.push destination }

/-- The outline in the order of the document. The parent of an entry is the last one before it with a lower level. -/
private def outline (bookmarks : Array Bookmark) : Array PdfTex.Outline := Id.run do
  let mut counts := Array.replicate bookmarks.size 0
  let mut above : List (Int × Nat) := []
  for { level, .. } in bookmarks, k in [0:bookmarks.size] do
    above := above.dropWhile (·.1 >= level)
    if let (_, parent) :: _ := above then counts := counts.modify parent (· + 1)
    above := (level, k) :: above
  return (bookmarks.zip counts).map fun ({ isOpen, entries, .. }, count) =>
    let isOwn (key : String) : Bool := ["Title", "A", "Parent", "Prev", "Next", "First", "Last", "Count"].contains key
    { action := .user ((entries.find? "A").elim .empty (Pdf.Serialize.object · .empty))
      count := if isOpen then count else -count
      title := hexText ((entries.get "Title").toBytes?.getD .empty)
      attributes := Pdf.Serialize.items ⟨entries.entries.filter (!isOwn ·.1)⟩ .empty }

/-- What the glyphs of TeX fonts stand for, by their names. TeX Live has a list of its own for these, which counts before Adobe's. A name
can have several meanings there, and the first one counts. -/
private def glyphTexts : TexM (Array (String × String)) := do
  let forms := (← Engine.pdfState).extras.forms.map (·.page)
  unless ((← (← Engine.env).pages.get) ++ forms).any (·.marks.any (· matches .glyph ..)) do return #[]
  let mut texts := #[]
  for list in ["glyphlist.txt", "texglyphlist.txt"] do
    for line in (Engine.decode ((← Engine.readBytes list).getD .empty)).splitOn "\n" do
      if let [name, meanings] := line.splitOn ";" then texts := texts.push (name, (meanings.takeWhile (· != ',')).trimAscii.copy)
  return texts

/-- Gives the PDF writer all that macros have made. -/
def finish : TexM Unit := do
  finishDestinations
  let names ← finishNames
  finishObjects
  let {
    catalog, info, pages, bookmarks, trailerId?, majorVersion, minorVersion, isCompressed := compress, hasObjectStreams, ..
  } ← specials
  (← Engine.env).pages.modify (·.map ({ · with compress }))
  let glyphToUnicode ← glyphTexts
  let without (keys : List String) (dict : Dict) : ByteArray :=
    Pdf.Serialize.items ⟨dict.entries.filter (!keys.contains ·.1)⟩ .empty
  changePdfState fun state => { state with extras := { state.extras with
    forms := state.extras.forms.map fun form => { form with page.compress := compress }
    objectCompressLevel := if hasObjectStreams then 2 else 0
    outlines := outline bookmarks
    catalog := without ["Type", "Pages", "Outlines", "Names"] catalog
    info := without ["Producer"] info
    names := without ["Dests"] names
    pagesAttributes := without ["Type", "Count", "Kids"] pages
    trailer := trailerId?.elim .empty fun id => Pdf.Serialize.items ⟨#[("ID", id)]⟩ .empty
    glyphToUnicode, majorVersion, minorVersion } }

end Tex.Dvipdfmx
