import Std.Data.HashMap
import Pdf.Sources
import Web.Book
import Web.Controls
import Web.Effect
import Web.Fingertip
import Web.References
import Web.Search

/-! The PDF beside the source. Only the pages in view are on the page. -/

namespace Web

inductive Zoom where
  /-- As wide as the view allows. -/
  | fit
  /-- One is the size on paper. -/
  | times (scale : Float)
deriving BEq, Repr, Inhabited

/-- The pointer while it is held down on the PDF. -/
structure Drag where
  /-- Where it was pressed, in the window. -/
  origin : Float × Float
  /-- Where it is, from the corner of the view. -/
  place : Float × Float := (0, 0)
  /-- Whether it has moved far enough to select. -/
  isMoving : Bool := false
deriving Inhabited

/-- Two fingers that hold the pages. -/
structure Pinch where
  /-- The point between them, from the corner of the view. -/
  middle : Float × Float
  /-- How far they are apart. -/
  spread : Float
  /-- Whether that has changed enough to be meant. Until then they only scroll. -/
  isZooming : Bool := false
  /-- The scale that the pages are painted for, which they are for the next one once the fingers are gone. -/
  painted : Float
deriving Inhabited

/-- A page that is newer than the PDF. -/
structure NewPage where
  /-- Where the PDF is that it belongs to. -/
  pdf : String
  /-- It has no other page. -/
  book : Book
  /-- Where everything on it comes from in the source. -/
  sources : Option Pdf.Sources := none
deriving Inhabited

/-- A field with words that are selected, at a point of everything that can be scrolled to. -/
structure WordField where
  x : Float
  y : Float
  words : String
deriving Repr, Inhabited

structure Viewer where
  /-- Tells it from the other viewers on the page. Effects call it by that. -/
  name : String := "viewer"
  /-- What is shown: the last PDF, with the pages that are newer. It has no pages until there is a PDF. -/
  book : Book := default
  /-- The last PDF as it came. -/
  whole : Book := default
  newer : Std.HashMap Nat NewPage := {}
  /-- The pages near the view, by index. -/
  drawings : Std.HashMap Nat Pdf.Drawing := {}
  /-- The text of those pages, which is put together when something asks for it. -/
  texts : Std.HashMap Nat (Thunk PageText) := {}
  /-- Where the PDF came from. -/
  address : String := ""
  /-- Counts the PDFs shown so far, so that their pages are told apart. -/
  edition : Nat := 0
  /-- The pages that look as they did in an earlier edition, and the first one in which they did. -/
  unchanged : Std.HashMap Nat Nat := {}
  zoom : Zoom := .fit
  /-- How far it is scrolled, and how much shows. -/
  shown : View := default
  /-- Whether something else is in its place. `shown` still tells how it was. -/
  isHidden : Bool := false
  pixelRatio : Float := 1
  isMac : Bool := false
  complaint : Option String := none
  /-- How far the page before this one had scrolled, until there is a PDF. -/
  left : Option (Float × Float) := none
  /-- Whether the keyboard belongs to the PDF, and not to the source. -/
  isFocused : Bool := false
  /-- Whether that is because the pointer was pressed on it. -/
  isPressed : Bool := false
  /-- Whether the pointer is over text. -/
  isOverText : Bool := false
  selected : Option Passage := none
  /-- The picture that is selected, if it is one and not text. -/
  picked : Option Pdf.Shown := none
  /-- Where the selection started, which a drag or a click with Shift goes on from, and how much it takes at a time. -/
  origin : Option (Passage × Grain) := none
  drag : Option Drag := none
  /-- Is under the pointer when somebody asks for a menu on selected words. The browser's own only copies from a field. -/
  wordField : Option WordField := none
  /-- The last finger on the pages. -/
  finger : Fingertip := {}
  pinch : Option Pinch := none
  search : Option Search := none
  /-- The text of every page that a search has read. -/
  words : Std.HashMap Nat String := {}
  /-- Where everything on the pages comes from in the source, once that has arrived. -/
  sources : Option Pdf.Sources := none
deriving Inhabited

/-- Where a page is, in the coordinates of everything that can be scrolled to. -/
structure PagePlace where
  page : Nat
  left : Float
  top : Float
  width : Float
  height : Float
deriving Repr, Inhabited

namespace Viewer

/-- What effects call its pages. -/
def pagesName (viewer : Viewer) : String := s!"pages of {viewer.name}"

/-- What effects call the field for what to find in it. -/
def findName (viewer : Viewer) : String := s!"find in {viewer.name}"

/-- What effects call the field for the browser's menu. -/
def wordsName (viewer : Viewer) : String := s!"words in {viewer.name}"

inductive Msg where
  | scrolled (view : View)
  | zoomBy (factor : Float)
  | fit
  | wheel (pointer : Pointer) (deltaY : Float)
  | goTo (page : Nat) (top : Float)
  | focused (isOn : Bool)
  | hovered (isText : Bool)
  | press (pointer : Pointer)
  /-- Asks for the browser's menu. -/
  | openMenu (pointer : Pointer)
  /-- Goes on after that menu. -/
  | leaveMenu
  | drag (pointer : Pointer)
  | release
  | touch (touching : Touching)
  | copy
  | selectAll
  | unselect
  | find (message : Search.Msg)
deriving Repr, Inhabited

/-- Room around the pages. -/
def margin : Float := 18

/-- Room between one page and the next. -/
def gap : Float := 12

/-- How far apart lines of one paragraph can be, in points. -/
def lineGap : Float := 4

/-- The most pixels that a canvas may have. -/
def pixelLimit : Float := 16000000

def widest (viewer : Viewer) : Float :=
  viewer.book.sizes.foldl (fun most (width, _) => max most width) 1

/-- CSS pixels for each point. -/
def scale (viewer : Viewer) : Float :=
  match viewer.zoom with
  | .times zoom => zoom * 96 / 72
  | .fit => max 0.1 ((viewer.shown.width - 2 * margin) / viewer.widest)

def contentWidth (viewer : Viewer) : Float :=
  max viewer.shown.width (viewer.widest * viewer.scale + 2 * margin)

def places (viewer : Viewer) : Array PagePlace :=
  let scale := viewer.scale
  let whole := viewer.contentWidth
  (viewer.book.sizes.foldl (init := ((#[] : Array PagePlace), margin)) fun (places, top) (width, height) =>
    let (width, height) := ((width * scale).round, (height * scale).round)
    let place := { page := places.size, left := ((whole - width) / 2).floor, top, width, height }
    (places.push place, top + height + gap)).1

def contentHeight (places : Array PagePlace) : Float :=
  match places.back? with
  | some last => last.top + last.height + margin
  | none => 0

/-- The pages in view, and those that come into view with a little scrolling. -/
def near (viewer : Viewer) (places : Array PagePlace) : Array PagePlace :=
  let above := viewer.shown.top - viewer.shown.height / 2
  let below := viewer.shown.top + viewer.shown.height * 1.5
  places.filter fun place => place.top + place.height ≥ above && place.top ≤ below

/-- Whether somebody can see a page now, or would after a little scrolling. What is behind the last page is seen if that one is. -/
def isSeen (viewer : Viewer) : Nat → Bool :=
  let near := if viewer.isHidden then #[] else viewer.near viewer.places
  match near[0]?, near.back? with
  | some first, some last =>
    let isLast := last.page + 1 == viewer.book.sizes.size
    fun page => first.page ≤ page && (page ≤ last.page || isLast)
  | _, _ => fun _ => false

/-- Whether some of a page is in view. The place behind the last page is if the end of that one is. -/
def isInView (viewer : Viewer) : Nat → Bool :=
  let places := if viewer.isHidden then #[] else viewer.places
  let { top, height, .. } := viewer.shown
  fun page => match places[page]? with
    | some place => top < place.top + place.height && place.top < top + height
    | none => places.back?.any fun last => last.top + last.height < top + height

/-- The page that somebody is at: the one of which most is in view, and the first of those that are there as a whole. One that is taller
than the view only has to fill most of it. Whoever has scrolled to the end is at the last page. -/
def currentPage (viewer : Viewer) (places : Array PagePlace) : Nat :=
  let { top, height, .. } := viewer.shown
  let share (place : PagePlace) : Float :=
    let inView := min (top + height) (place.top + place.height) - max top place.top
    if height < place.height && height < 2 * inView then 2
    -- Browsers also scroll by parts of a pixel.
    else min 1 ((inView + 1) / place.height)
  if 0 < top && contentHeight places ≤ top + height + 1 then places.size - 1
  else (places.foldl (init := places.getD 0 default) fun current place =>
    if share current < share place then place else current).page

/-- How many pages on either side of the ones near the view are kept once they have been read. -/
def spare : Nat := 8

/-- Reads the pages near the view that have not been read yet, and lets go of the ones far from it. -/
def prepare (viewer : Viewer) : Viewer :=
  let near := viewer.near viewer.places
  let first := (near[0]?.map (·.page)).getD 0
  let last := (near.back?.map (·.page)).getD 0
  let kept := viewer.drawings.filter fun page _ => first ≤ page + spare && page ≤ last + spare
  let texts := viewer.texts.filter fun page _ => kept.contains page
  let (drawings, texts) := near.foldl (init := (kept, texts)) fun (drawings, texts) place =>
    if drawings.contains place.page then (drawings, texts)
    else
      let drawing := viewer.book.page place.page
      (drawings.insert place.page drawing, texts.insert place.page (.mk fun _ => .ofSpans drawing.text))
  { viewer with drawings, texts }

/-- What is known of the pages that have been read. -/
def known (viewer : Viewer) : Pdf.Known where
  fonts := viewer.book.fonts viewer.drawings.keys
  images := viewer.drawings.fold (init := {}) fun images _ drawing =>
    images.insertMany (drawing.images.map fun image => (image.name, image))
  figures := viewer.drawings.fold (init := {}) fun figures _ drawing =>
    figures.insertMany (drawing.figures.map fun figure => (figure.name, figure))

/-- Scrolls the browser's view to where this one is. -/
def keepPlace : Act Viewer Unit := do
  let { name, shown, .. } ← get
  cause (.scroll name shown.left shown.top)

/-- Where the corner of the view has to be, so that the point at `x`, `y` of the view stays where it is although the pages are not as in
`old`, or goes to `x'`, `y'`. -/
def cornerSince (viewer old : Viewer) (x y : Float) (x' : Float := x) (y' : Float := y) : Float × Float :=
  let (atX, atY) := (old.shown.left + x, old.shown.top + y)
  match old.places.find? fun place => place.top + place.height + gap > atY with
  | none => (old.shown.left, old.shown.top)
  | some before =>
    let places := viewer.places
    let after := places.getD (min before.page (places.size - 1)) default
    let grown := viewer.scale / old.scale
    (after.left + (atX - before.left) * grown - x', after.top + (atY - before.top) * grown - y')

/-- Moves the view to a point of the page, keeping that point at a distance from the view's corner. -/
def moveTo (left top : Float) : Act Viewer Unit := do
  modify fun viewer =>
    let shown := { viewer.shown with left := max 0 left, top := max 0 top }
    { viewer with shown }.prepare
  keepPlace

/-- Changes the size of the pages while the point at `x`, `y` of the view stays where it is, or goes to `x'`, `y'`. -/
def zoomTo (zoom : Zoom) (x y : Float) (x' : Float := x) (y' : Float := y) : Act Viewer Unit := do
  let old ← get
  let viewer := { old with zoom }
  let (left, top) := viewer.cornerSince old x y x' y'
  set viewer
  moveTo left top

/-- Makes the pages `factor` times as large, within reason, and moves them as `zoomTo` does. -/
def zoomBy (factor x y : Float) (x' : Float := x) (y' : Float := y) : Act Viewer Unit := do
  zoomTo (.times (max 0.2 (min 6 ((← get).scale * 72 / 96 * factor)))) x y x' y'

/-- How much further apart two fingers have to go, or closer together, before that changes the size. -/
private def pinchSlack : Float := 12

/-- Two fingers move the pages along, and make them larger or smaller. -/
def pinchWith (a b : Finger) : Act Viewer Unit := do
  let viewer ← get
  let middle := ((a.offsetX + b.offsetX) / 2, (a.offsetY + b.offsetY) / 2)
  let spread := max 1 ((a.x - b.x) ^ 2 + (a.y - b.y) ^ 2).sqrt
  match viewer.pinch with
  | none => set { viewer with pinch := some { middle, spread, painted := viewer.scale } }
  | some last =>
    let isZooming := last.isZooming || (spread - last.spread).abs > pinchSlack
    set { viewer with pinch := some { last with middle, isZooming, spread := if isZooming then spread else last.spread } }
    if last.isZooming then zoomBy (spread / last.spread) last.middle.1 last.middle.2 middle.1 middle.2
    else moveTo (viewer.shown.left + last.middle.1 - middle.1) (viewer.shown.top + last.middle.2 - middle.2)

/-- How far it is scrolled, or will be once there is a PDF. -/
def place (viewer : Viewer) : Float × Float := viewer.left.getD (viewer.shown.left, viewer.shown.top)

/-! ### Selecting -/

/-- The text of a page, also of one that is far from the view. -/
def textOf (viewer : Viewer) (page : Nat) : PageText :=
  match viewer.texts[page]? with
  | some text => text.get
  | none => .ofSpans (viewer.book.page page).text

/-- What is selected, unless that is nothing. -/
def passage? (viewer : Viewer) : Option Passage := viewer.selected.filter (!·.isEmpty)

/-- The text that is selected. -/
def copied (viewer : Viewer) : Option String :=
  viewer.passage?.map fun passage =>
    let around := viewer.texts.toList.filter fun (page, _) => passage.start.page ≤ page + 3 && page ≤ passage.stop.page + 3
    let words := around.foldl (init := {}) fun words (_, text) => PageText.addWords words text.get
    "\n".intercalate <| passage.pages.map fun page =>
      let text := viewer.textOf page
      let (start, stop) := passage.on page text
      text.copied words start stop

/-- The page that a point of everything that can be scrolled to belongs to, and the same point on that page. -/
def pointAt (viewer : Viewer) (x y : Float) : Option (Nat × Float × Float) := do
  let places := viewer.places
  let place ← (places.find? fun place => place.top + place.height + gap / 2 > y) <|> places.back?
  return (place.page, (x - place.left) / viewer.scale, (y - place.top) / viewer.scale)

/-- Whether there is text at a point of everything that can be scrolled to. -/
def isTextAt (viewer : Viewer) (x y : Float) : Bool :=
  (viewer.pointAt x y).any fun (page, x, y) => (viewer.texts[page]?).any (·.get.isAt x y)

/-- The selected words on a page if such a point is on them, or a line further up or down. -/
def wordsAt? (viewer : Viewer) (x y : Float) : Option String := do
  let passage ← viewer.passage?
  let (page, x, y) ← viewer.pointAt x y
  let text := (← viewer.texts[page]?).get
  guard ([0, -lineGap, lineGap].any fun rise => text.isAt x (y + rise))
  guard (passage.touches { page, position := text.positionAt x y })
  let (start, stop) := passage.on page text
  return text.copied {} start stop

/-- What the pointer selects at such a point. -/
def around? (viewer : Viewer) (x y : Float) (grain : Grain) : Option Passage := do
  let (page, x, y) ← viewer.pointAt x y
  let text ← viewer.texts[page]?
  return .around { page, position := text.get.positionAt x y } text.get grain

/-- The corners of a picture on its page. -/
def cornersOf (inset : Pdf.Inset) : PageText.Box :=
  [(0, 0), (1, 0), (1, 1), (0, 1)].map fun (x, y) => (inset.place.applyX x y, inset.place.applyY x y)

/-- The picture at such a point, unless there is text. -/
def pictureAt? (viewer : Viewer) (x y : Float) : Option Pdf.Shown := do
  guard !(viewer.isTextAt x y)
  let (page, x, y) ← viewer.pointAt x y
  let { pictures, .. } ← viewer.drawings[page]?
  let isIn (place : Float) : Bool := 0 ≤ place && place ≤ 1
  let { number, .. } ← pictures.findRev? fun { place, .. } => place.inverse?.any fun inverse =>
    isIn (inverse.applyX x y) && isIn (inverse.applyY x y)
  return { page, number }

def press (pointer : Pointer) : Act Viewer Unit := do
  let viewer ← get
  let { x, y, offsetX, offsetY, clicks, modifiers, .. } := pointer
  let isExtending := modifiers.shift && viewer.origin.isSome
  -- If the first click followed a link, the next one is on something else.
  let isSame := (viewer.around? offsetX offsetY (.ofClicks clicks)).all fun here => viewer.origin.all (here.touches ·.1.start)
  let grain := if isExtending || !isSame then .character else .ofClicks clicks
  let here := viewer.around? offsetX offsetY grain
  let origin := if isExtending then viewer.origin.map (·.1) else here
  let picked := if grain == .word then viewer.pictureAt? offsetX offsetY else none
  set { viewer with
    isPressed := true, drag := some { origin := (x, y) }, origin := origin.map (·, grain), picked
    selected := if picked.isSome then none else origin.bind fun origin => here.map origin.join
    search := viewer.search.map fun (search : Search) => { search with place := (here.map Passage.start).getD search.place } }

/-- Puts a field under the pointer if the browser's menu is for selected words. -/
def openMenu (pointer : Pointer) : Act Viewer Unit := do
  let viewer ← get
  let { offsetX := x, offsetY := y, .. } := pointer
  let words? := viewer.wordsAt? x y
  set { viewer with wordField := words?.map fun words => { x, y, words } }
  if let some words := words? then
    cause .preventDefault
    cause (.focus viewer.wordsName)
    cause (.select viewer.wordsName 0 words.length)

/-- Takes that field away again. The keys go to the pages. -/
def leaveMenu : Act Viewer Unit := do
  let { name, wordField, .. } ← get
  if wordField.isSome then
    modify ({ · with wordField := none })
    cause (.focus name)

/-- Whether the pointer was pressed twice on one thing, and has not moved since. A finger that rests on a word selects it with
less. -/
def isDoubleClick (viewer : Viewer) : Bool :=
  viewer.drag.any (!·.isMoving) && !viewer.finger.isHolding && (viewer.picked.isSome || viewer.origin.any (·.2 == .word))

/-- The two fingers are gone. Pages that nearly fit the width do so then, because nobody can aim that well. -/
def endPinch : Act Viewer Unit := do
  let viewer ← get
  if let some { middle := (x, y), isZooming, .. } := viewer.pinch then
    set { viewer with pinch := none }
    if isZooming && ({ viewer with zoom := .fit }.scale / viewer.scale - 1).abs < 0.07 then zoomTo .fit x y

/-- Follows the fingers on the pages. -/
def touch (touching : Touching) : Act Viewer Unit := do
  within (·.finger) (fun viewer finger => { viewer with finger }) (Fingertip.follow touching)
  match touching, (← get).finger.isHolding with
  | .down #[a, b], false | .move #[a, b], false =>
    cause .preventDefault
    pinchWith a b
  | _, _ => endPinch

/-- Selects the word under a finger that has rested there. -/
def rest : Act Viewer Unit := do
  if ← within (·.finger) (fun viewer finger => { viewer with finger }) Fingertip.rested then
    let { name, finger := { place := { x, y, offsetX, offsetY, .. }, .. }, shown, .. } ← get
    cause (.focus name)
    press { x, y, offsetX := shown.left + offsetX, offsetY := shown.top + offsetY, clicks := 2 }

/-- Selects up to a point of the view, and scrolls on if that is at an end of it. -/
def dragTo (x y : Float) : Act Viewer Unit := do
  let viewer ← get
  let { left, top, width, height, .. } := viewer.shown
  if let (some drag, some (origin, grain)) := (viewer.drag, viewer.origin) then
    let selected := (viewer.around? (left + x) (top + y) grain).map origin.join
    set { viewer with
      drag := some { drag with place := (x, y), isMoving := true }, selected := selected <|> viewer.selected, picked := none }
    if dragScroll x width != 0 || dragScroll y height != 0 then cause (.setAlarm .keepScrolling 30)

/-- How far the pointer can move while it is pressed before it selects. A link can be pressed with an unsteady hand. -/
def steadiness : Float := 4

/-- The pointer moved while it was held down. -/
def dragged (pointer : Pointer) : Act Viewer Unit := do
  let viewer@{ drag, shown, .. } ← get
  if let some { origin := (x, y), isMoving, .. } := drag then
    if isMoving || (pointer.x - x).abs + (pointer.y - y).abs ≥ steadiness then
      unless isMoving do cause (.capture viewer.pagesName pointer.id)
      dragTo (pointer.offsetX - shown.left) (pointer.offsetY - shown.top)

/-- Scrolls on while the pointer is held at an end of the view. -/
def keepScrolling : Act Viewer Unit := do
  let viewer ← get
  if let some { place := (x, y), isMoving := true, .. } := viewer.drag then
    let { left, top, width, height, .. } := viewer.shown
    let next (place room now whole : Float) : Float :=
      max 0 (min (max 0 (whole - room)) (now + dragScroll place room))
    let (left', top') := (next x width left viewer.contentWidth, next y height top (contentHeight viewer.places))
    if left' != left || top' != top then
      moveTo left' top'
      dragTo x y

def selectAll : Act Viewer Unit := modify fun viewer =>
  let last := viewer.book.sizes.size - 1
  let all : Passage := { start := { page := 0, position := 0 }, stop := { page := last, position := (viewer.textOf last).length } }
  { viewer with selected := some all, picked := none, origin := some (all, .character) }

/-- Brings a box on a page into view, unless it is there already. -/
def revealBox (page : Nat) (box : PageText.Box) : Act Viewer Unit := do
  let viewer ← get
  let { left, top, width, height, .. } := viewer.shown
  if let some place := viewer.places[page]? then
    let next (now room margin start : Float) (side : Float × Float → Float) : Float :=
      let low := start + viewer.scale * (box.map side).foldl min (1 / 0)
      let high := start + viewer.scale * (box.map side).foldl max (-1 / 0)
      if now + margin ≤ low && high + margin ≤ now + room then now else (low + high - room) / 2
    let (left', top') := (next left width 12 place.left (·.1), next top height 36 place.top (·.2))
    if left' != left || top' != top then moveTo left' top'

/-- Brings some text on a page into view, unless it is there already. -/
def reveal (page : Nat) (range : Nat × Nat) : Act Viewer Unit := do
  if let some box := (((← get).textOf page).boxes #[range])[0]? then revealBox page box

/-! ### From the pages to the source and back -/

/-- A page, also one that is far from the view. -/
def drawingOf (viewer : Viewer) (page : Nat) : Pdf.Drawing := viewer.drawings.getD page (viewer.book.page page)

/-- Where a picture is on its page. -/
def boxOf? (viewer : Viewer) (picture : Pdf.Shown) : Option PageText.Box :=
  ((viewer.drawingOf picture.page).pictures.find? (·.number == picture.number)).map cornersOf

/-- The first text in view. -/
def topSpot (viewer : Viewer) : TextSpot :=
  match viewer.pointAt viewer.shown.left viewer.shown.top with
  | some (page, _, y) => { page, position := (viewer.textOf page).positionAt 0 (max 0 y) }
  | none => default

/-- What is selected, or else the word that was clicked last, or the first one in view. -/
def subject (viewer : Viewer) : Passage :=
  viewer.passage?.getD <|
    let spot := (viewer.origin.map (·.1.start)).getD viewer.topSpot
    .around spot (viewer.textOf spot.page) .word

/-- What is known of where everything on a page comes from: its places, and the files that they are in. A newer page has files of its
own, because they have changed since the others were made. -/
def sourcesOf? (viewer : Viewer) (page : Nat) : Option (Pdf.SourcePage × Array Pdf.SourceFile) :=
  match viewer.newer[page]? with
  | some { sources, .. } => sources.map fun { files, pages } => (pages.getD 0 default, files)
  | none => viewer.sources.map fun { files, pages } => (pages.getD page default, files)

/-- Whether it is known where everything comes from on the page with the subject. -/
def knowsSource (viewer : Viewer) : Bool :=
  (viewer.sourcesOf? (viewer.picked.elim viewer.subject.start.page (·.page))).isSome

/-- The revisions of a file that the pages show. -/
def revisionsOf (viewer : Viewer) (name : String) : List Nat :=
  let shown := viewer.sources.toList ++ viewer.newer.values.filterMap (·.sources)
  (shown.filterMap fun { files, .. } => (files.find? (·.name == name)).map (·.revision)).eraseDups

/-- What shows some of a file. `placeIn` says what to look for in each of its revisions: from where to where, and where the line starts. -/
def shown? (viewer : Viewer) (name : String) (placeIn : Nat → Nat × Nat × Nat) : Option (Pdf.Shown × Pdf.Shown) :=
  let places := (viewer.revisionsOf name).map fun revision => (revision, placeIn revision)
  Pdf.Sources.shown? <| (Array.range viewer.book.sizes.size).map fun page => do
    let (page, files) ← viewer.sourcesOf? page
    let file ← files.findIdx? (·.name == name)
    let (start, stop, line) ← places.lookup (files.getD file default).revision
    return (page, { file, start, stop, line })

/-- Where the subject comes from: a file, and the places there of the first thing and of the last one in it. -/
def source? (viewer : Viewer) : Option (Pdf.SourceFile × Nat × Nat) := do
  let place? (page number : Nat) : Option (Pdf.SourceFile × Nat) := do
    let (places, files) ← viewer.sourcesOf? page
    let { file, position } ← places.placeOf? number
    return (← files[file]?, position)
  let ((file, first), (other, last), count) ← match viewer.picked with
    | some { page, number } => (place? page number).map fun place => (place, place, 1)
    | none =>
      let passage := viewer.subject
      let numbers (page : Nat) : Array Nat :=
        let text := viewer.textOf page
        let (start, stop) := passage.on page text
        text.numbersIn start stop
      let (first, last) := (numbers passage.start.page, numbers passage.stop.page)
      match first.findSome? (place? passage.start.page), last.findSomeRev? (place? passage.stop.page) with
      | some start, some stop => some (start, stop, first.size + last.size)
      | _, _ => none
  guard !file.name.isEmpty
  let (low, high) := (min first last, max first last)
  let isOneFile := file.name == other.name && file.revision == other.revision
  -- A word can be put together from places that are far apart.
  return if isOneFile && high ≤ low + 8 * count + 200 then (file, low, high) else (file, first, first)

/-- What the subject says, if it is in a list of references. -/
def quote? (viewer : Viewer) : Option Quote := do
  guard viewer.picked.isNone
  let (file, first, last) ← viewer.source?
  guard (first == last && file.lists.contains first)
  let passage := viewer.subject
  let page := passage.start.page
  let text := viewer.textOf page
  let (start, stop) := passage.on page text
  return .ofPage text start stop

/-- The references in the PDF and their words. -/
def references (viewer : Viewer) : Array (Passage × Array Word) :=
  (Array.range viewer.book.sizes.size).flatMap fun index =>
    let (page, files) := (viewer.sourcesOf? index).getD default
    let listed := page.foldl (init := #[]) fun listed { first, count, place?, .. } =>
      let isListed := place?.any fun { file, position } => (files[file]?).any (·.lists.contains position)
      if isListed then listed.push (first, first + count) else listed
    if listed.isEmpty then #[]
    else
      let text := viewer.textOf index
      let words := Word.ofPage text
      text.paragraphs.filterMap fun (start, stop) =>
        let isListed := (text.numbersIn start stop).any fun number => listed.any fun (first, stop) => first ≤ number && number < stop
        let passage : Passage := { start := { page := index, position := start }, stop := { page := index, position := stop } }
        if isListed then some (passage, words.filter fun word => start ≤ word.start && word.stop ≤ stop) else none

/-- Brings what is selected into view. -/
def revealSelected : Act Viewer Unit := do
  let viewer ← get
  if let some picture := viewer.picked then
    if let some box := viewer.boxOf? picture then revealBox picture.page box
  else if let some passage := viewer.passage? then
    let page := passage.start.page
    reveal page (passage.on page (viewer.textOf page))

/-- Selects some text, and brings it into view. -/
def select (passage : Passage) : Act Viewer Unit := do
  modify ({ · with picked := none, selected := some passage, origin := some (passage, .character) })
  revealSelected

/-- Selects what the pages show from one thing to another, or the whole word around a single one, and brings it into view. -/
def pointOut (first last : Pdf.Shown) : Act Viewer Unit := do
  let viewer ← get
  if first == last && (viewer.boxOf? first).isSome then
    set { viewer with picked := some first, selected := none, origin := none }
    revealSelected
  else
    let text := viewer.textOf first.page
    let some (start, _) := text.charactersOf? first.number | return
    let some (_, stop) := (viewer.textOf last.page).charactersOf? last.number | return
    let start : TextSpot := { page := first.page, position := start }
    select (if first == last then .around start text .word else { start, stop := { page := last.page, position := stop } })

/-! ### Searching -/

/-- Changes the search, and goes to the match that it aims at if that one is known by then. -/
def seek (change : Search → Search) : Act Viewer Unit := do
  let viewer ← get
  if let some search := viewer.search.map change then
    let after := search.settle viewer.book.sizes.size
    set { viewer with search := some after }
    if search.aim.any (·.isShown) && after.aim.isNone then
      if let some (page, range) := after.range? then reveal page range

/-- Looks through more pages: many that have been read before, or up to one that has not. -/
def lookOn : Act Viewer Unit := do
  for _ in [0:40] do
    let viewer ← get
    let some search := viewer.search | return
    let some page := search.nextPage? viewer.book.sizes.size | return
    let known := viewer.words[page]?
    let text := known.getD (viewer.textOf page).text
    if known.isNone then set { viewer with words := viewer.words.insert page text }
    seek fun search => { search with found := search.found.insert page (search.places text) }
    if known.isNone then break
  cause (.setAlarm .lookOn 0)

def find : Search.Msg → Act Viewer Unit
  | .open_ => do
    let viewer ← get
    unless viewer.book.sizes.isEmpty do
      let old := viewer.search.getD { place := viewer.topSpot }
      let passage := viewer.passage?
      let isShort := passage.any fun { start, stop } => start.page == stop.page && stop.position ≤ start.position + 200
      let selected := if isShort then viewer.copied.getD "" else ""
      let query := if selected.isEmpty || selected.contains '\n' then old.query else selected
      let place := (passage.map (·.start)).getD old.place
      set { viewer with search := some { old with query, place }, selected := none, picked := none, origin := none }
      seek (·.restart)
      lookOn
      cause (.focus viewer.findName)
      cause (.select viewer.findName 0 query.length)
  | .close => do
    let viewer ← get
    if let some search := viewer.search then
      set { viewer with search := none }
      if let some (page, start, stop) := search.range? then
        let passage : Passage := { start := { page, position := start }, stop := { page, position := stop } }
        modify ({ · with selected := some passage, picked := none, origin := some (passage, .character) })
      if search.isFocused then cause (.focus viewer.name)
  | .ask change => do
    seek fun search => { search with toQuestion := search.update change }.restart
    lookOn
  | .next => do
    seek (·.goOn false)
    lookOn
  | .previous => do
    seek (·.goOn true)
    lookOn
  | .focused isFocused => modify fun viewer => { viewer with search := viewer.search.map ({ · with isFocused }) }

/-! ### Showing -/

/-- The edition that a page has looked the same since. Its canvas goes by that, so it is only painted again when something
on it has changed. -/
def editionOf (viewer : Viewer) (page : Nat) : Nat := viewer.unchanged.getD page viewer.edition

/-- Scrolls so that what is in the middle of the view stays there, now that the pages are not as in `old` any more. If nothing has moved,
it leaves the browser alone, because someone may be scrolling. -/
def stayFrom (old : Viewer) : Act Viewer Unit := do
  let viewer ← get
  let { left, top, width, height, .. } := old.shown
  let (left', top') := viewer.cornerSince old (width / 2) (height / 2)
  let (left', top') := (max 0 left', max 0 top')
  if (left' - left).abs + (top' - top).abs ≥ 1 then
    set { viewer with shown := { old.shown with left := left', top := top' } }.prepare
    cause (.scrollBy viewer.name (left' - left) (top' - top))

/-- What was selected in `old`, and where that started. It has moved with the text of these pages. -/
def selectedSince (viewer old : Viewer) (pages : List Nat) : Option Passage × Option (Passage × Grain) :=
  let isOn (passage : Passage) (page : Nat) : Bool := passage.start.page == page || passage.stop.page == page
  let pages := pages.filter fun page => old.selected.any (isOn · page) || old.origin.any (isOn ·.1 page)
  let moves := pages.map fun page => (page, Moves.between (old.textOf page).text (viewer.textOf page).text)
  let follow? (passage : Passage) : Option Passage := moves.foldlM (fun passage (page, moves) => passage.follow? page moves) passage
  (old.selected.bind follow?, old.origin.bind fun (passage, grain) => (follow? passage).map (·, grain))

/-- Shows a PDF at the place where the last one was. Newer pages stay in it. What was selected stays selected if it is still there. -/
def show_ (address : String) (whole : Book) (isNewer : String → Bool := fun _ => false) : Act Viewer Unit := do
  let old : Viewer ← get
  let (left, top) := old.place
  let newer := old.newer.filter fun _ page => isNewer page.pdf
  let viewer : Viewer := { old with
    shown := { old.shown with left, top }, left := none
    whole, newer, book := whole.withPages (newer.map fun _ (page : NewPage) => page.book)
    drawings := {}, texts := {}, words := {}, address, edition := old.edition + 1, complaint := none, sources := none }.prepare
  let search := old.search.map fun search =>
    let page := search.place.page
    let isNear := old.texts.contains page && viewer.texts.contains page
    let search := if isNear then search.follow page (.between (old.textOf page).text (viewer.textOf page).text) else search
    search.restart (isShown := false)
  let unchanged := viewer.drawings.fold (init := {}) fun unchanged page drawing =>
    if old.drawings[page]?.any (looksLike drawing) then unchanged.insert page (old.editionOf page) else unchanged
  let ends := (old.selected.toList ++ old.origin.toList.map (·.1)).flatMap fun { start, stop } => [start.page, stop.page]
  let (selected, origin) := viewer.selectedSince old ends.eraseDups
  let viewer := { viewer with search, unchanged, selected, origin, picked := old.picked.filter (unchanged.contains ·.page) }
  let isKept := old.selected.any (·.pages.length ≤ 3) && viewer.copied == old.copied
  set (if isKept then viewer else { viewer with selected := none, origin := none, drag := none })
  if old.left.isSome || old.book.sizes.isEmpty then keepPlace else stayFrom old
  lookOn

/-- Puts a page in the place of the one that it is newer than, or behind the last one. What was selected and found there moves with its
text. -/
def renew (index : Nat) (page : NewPage) : Act Viewer Unit := do
  let old : Viewer ← get
  let newer := old.newer.insert index page
  let viewer : Viewer := { old with
    newer, book := old.whole.withPages (newer.map fun _ (page : NewPage) => page.book)
    drawings := old.drawings.erase index, texts := old.texts.erase index, words := old.words.erase index }.prepare
  if viewer.book.sizes.size ≤ index then
    -- The pages before it are still missing.
    set { old with newer }
    return
  let isSame := match old.drawings[index]?, viewer.drawings[index]? with
    | some before, some after => looksLike before after
    | _, _ => false
  let viewer : Viewer := if isSame then viewer else { viewer with
    edition := old.edition + 1
    unchanged := (old.drawings.erase index).fold (init := {}) fun unchanged page _ => unchanged.insert page (old.editionOf page) }
  let (selected, origin) := viewer.selectedSince old [index]
  let picked := old.picked.bind fun picture =>
    if picture.page != index then some picture
    else do
      let place ← (old.drawingOf index).pictures.findIdx? (·.number == picture.number)
      return { picture with number := (← (viewer.drawingOf index).pictures[place]?).number }
  set { viewer with selected, origin, picked }
  stayFrom old
  if let some search := old.search then
    if search.found.contains index || old.book.sizes.size ≤ index then
      let text := (viewer.textOf index).text
      seek fun search => search.renew index text (.between (old.textOf index).text text)
      lookOn


def update : Msg → Act Viewer Unit
  | .scrolled view => do
    let viewer ← get
    let viewer := { viewer with isHidden := view.width ≤ 0 }
    -- What is hidden has no size, and will be as it was.
    if viewer.isHidden then set viewer
    else if viewer.shown.width ≤ 0 then
      set { viewer with shown := view }.prepare
      revealSelected
    else if viewer.zoom == .fit && view.width != viewer.shown.width then
      let share := viewer.shown.top / max 1 (contentHeight viewer.places)
      let viewer := { viewer with shown := view }
      set viewer
      moveTo view.left (share * contentHeight viewer.places)
    else set { viewer with shown := view }.prepare
  | .zoomBy factor => do
    let { shown, .. } ← get
    zoomBy factor (shown.width / 2) (shown.height / 2)
  | .fit => do
    let viewer ← get
    zoomTo .fit (viewer.shown.width / 2) 0
  | .wheel pointer deltaY => do
    if pointer.modifiers.control || pointer.modifiers.command then
      cause .preventDefault
      zoomBy (Float.exp (-deltaY / 200)) pointer.offsetX pointer.offsetY
  | .goTo page top => do
    let viewer ← get
    if let some place := viewer.places[page]? then
      moveTo viewer.shown.left (place.top + top * viewer.scale - gap)
  | .focused isFocused => modify fun viewer => { viewer with isFocused, isPressed := viewer.isPressed && isFocused }
  | .hovered isOverText => modify ({ · with isOverText })
  | .press pointer => do
    let { name, finger, .. } ← get
    cause .preventDefault
    modify ({ · with wordField := none })
    cause (.focus name)
    press { pointer with clicks := finger.clicks pointer }
  | .openMenu pointer => openMenu pointer
  | .leaveMenu => leaveMenu
  | .touch touching => touch touching
  | .drag pointer => dragged pointer
  | .release => do
    modify ({ · with drag := none })
    cause (.stopAlarm .keepScrolling)
  | .copy => do
    if let some text := (← get).copied then cause (.copy text)
    leaveMenu
  | .selectAll => selectAll
  | .unselect => modify ({ · with selected := none, picked := none, origin := none })
  | .find message => find message

variable {μ : Type}

open Html Attribute Controls

def pixels (length : Float) : String := s!"{length}px"

/-- The size of a page's canvas in screen pixels, kept within what browsers allow. While two fingers change the size of the
page, the canvas is only stretched. -/
def picture (viewer : Viewer) (page : Nat) : Picture :=
  let scale := (viewer.pinch.map (·.painted)).getD viewer.scale
  let (width, height) := viewer.book.sizes.getD page (0, 0)
  let (width, height) := ((width * scale).round, (height * scale).round)
  let ratio := min viewer.pixelRatio (pixelLimit / max 1 (width * height)).sqrt
  { viewer := viewer.name, edition := viewer.editionOf page, page
    width := (width * ratio).round.toUInt64.toNat
    height := (height * ratio).round.toUInt64.toNat }

def link (viewer : Viewer) (link : Pdf.Link) (tell : Msg → μ) : Html μ :=
  let scale := viewer.scale
  let box : Array (Attribute μ) := #[cls "link", .style "left" (pixels (link.x * scale)),
    .style "top" (pixels (link.y * scale)), .style "width" (pixels (link.width * scale)),
    .style "height" (pixels (link.height * scale))]
  match link.target with
  | .page index top => button (box ++ #[label s!"Go to page {index + 1}",
      onClick (tell (.goTo index (top.getD 0)))]) #[]
  | .uri uri =>
    if uri.startsWith "https://" || uri.startsWith "http://" || uri.startsWith "mailto:" then
      node "a" (box ++ #[href uri, .attribute "target" "_blank", .attribute "rel" "noreferrer",
        label uri]) #[]
    else node "span" box #[]

/-- Without a keyboard, text is copied with a button. -/
def tools (viewer : Viewer) (places : Array PagePlace) (fileName : String) (isTouch : Bool) (tell : Msg → μ) :
    Array (Html μ) :=
  if places.isEmpty then #[]
  else
    let percent := (viewer.scale * 7200 / 96).round.toUInt64.toNat
    let copying := if isTouch && viewer.passage?.isSome then #[iconButton "Copy" Icon.copy (tell .copy)] else #[]
    #[textIn "span" #[cls "page-number"] s!"{viewer.currentPage places + 1} of {places.size}",
      span #[cls "grow"] #[]] ++ copying ++ #[
      div #[cls "zooming"] #[
        iconButton "Smaller" Icon.less (tell (.zoomBy (1 / 1.2))),
        textIn "span" #[cls "zoom"] s!"{percent}%",
        iconButton "Larger" Icon.add (tell (.zoomBy 1.2))],
      iconButton "Fit the width" Icon.fitWidth (tell .fit) (isOn := viewer.zoom == .fit),
      iconButton "Find in the PDF" Icon.search (tell (.find .open_)) (isOn := viewer.search.isSome),
      downloadButton "Download the PDF" viewer.address fileName]

/-- What was found on a page, and what is selected there. A picture gets an outline, too, so that it shows on dark ones.
Paths are in hundredths of a point. -/
def marks (viewer : Viewer) (page : Nat) : Array (Html μ) :=
  let found := (viewer.search.bind (·.found[page]?)).getD #[]
  let chosen := (viewer.search.bind (·.range?)).toArray.filterMap fun (page', range) => if page' == page then some range else none
  let passage := viewer.passage?.filter (·.pages.contains page)
  let picture := (viewer.picked.filter (·.page == page)).bind viewer.boxOf?
  if found.isEmpty && passage.isNone && picture.isNone then #[]
  else
    let text := (viewer.texts.getD page default).get
    let paths := #[("found", text.outline (found.filter (!chosen.contains ·))),
      ("chosen", text.outline chosen ++ PageText.outlineOf picture.toArray),
      ("selected", text.outline (passage.toArray.map (·.on page text)))]
    let paths := paths.filterMap fun (name, path) =>
      if path.isEmpty then none else some ((node "path" #[cls name, .attribute "d" path] #[]).keyed name)
    let (width, height) := viewer.book.sizes.getD page (0, 0)
    #[(node "svg" #[cls "page-marks", .attribute "viewBox" s!"0 0 {width * 100} {height * 100}",
        .attribute "preserveAspectRatio" "none", aria "hidden" "true"] paths).keyed "marks"]

/-- What the browser's menu copies from. -/
def field (viewer : Viewer) (tell : Msg → μ) : Array (Html μ) :=
  viewer.wordField.toArray.map fun { x, y, words } =>
    (node "textarea" #[cls "word-field", .known viewer.wordsName, label "Selected words", tabIndex (-1), .attribute "readonly" "",
      .style "left" (pixels x), .style "top" (pixels y), .value words, onEvent .copy (tell .copy), onKey fun _ => some (tell .leaveMenu),
      onEvent .focus (tell (.focused true)), onEvent .blur (tell (.focused false))] #[]).keyed "words"

def pages (viewer : Viewer) (places : Array PagePlace) (tell : Msg → μ) : Html μ :=
  let sheet (place : PagePlace) : Html μ :=
    let (links, isWhole) := match viewer.drawings[place.page]? with
      | some { links, isWhole, .. } => (links.map (viewer.link · tell), isWhole)
      | none => (#[], true)
    let notice := if isWhole then #[] else #[(textIn "p" #[cls "page-notice", role "note"]
      "Part of this page is missing, because there is too much on it to show here. The PDF that you download has all of it.").keyed "notice"]
    (div #[cls "page", .style "left" (pixels place.left), .style "top" (pixels place.top),
        .style "width" (pixels place.width), .style "height" (pixels place.height)]
      (#[node "canvas" #[.paint (viewer.picture place.page), role "img", label s!"Page {place.page + 1}"] #[]] ++
        viewer.marks place.page ++ links ++ notice)).keyed (toString place.page)
  div #[classes [("pages", true), ("over-text", viewer.isOverText)], .known viewer.pagesName,
      .style "width" (pixels viewer.contentWidth), .style "height" (pixels (contentHeight places)),
      .on .mouseDown fun
        | .pointer pointer =>
          if pointer.opensMenu viewer.isMac then some (tell (.openMenu pointer))
          else if pointer.button == 0 then some (tell (.press pointer)) else none
        | _ => none,
      .on .pointerMove fun
        | .pointer pointer =>
          if viewer.drag.isSome then if pointer.buttons == 1 then some (tell (.drag pointer)) else none
          else
            let isText := viewer.isTextAt pointer.offsetX pointer.offsetY
            if isText == viewer.isOverText then none else some (tell (.hovered isText))
        | _ => none,
      onEvent .pointerUp (tell .release), onEvent .pointerCancel (tell .release),
      -- A tap only presses once the finger is gone.
      .on .mouseUp fun _ => if viewer.drag.isSome then some (tell .release) else none]
    ((viewer.near places).map sheet ++ viewer.field tell)

/-- `empty` is shown until there is a PDF. -/
def view (viewer : Viewer) (places : Array PagePlace) (empty : Html μ) (tell : Msg → μ) : Html μ :=
  div (#[classes [("viewer", true), ("pressed", viewer.isPressed)], .known viewer.name, tabIndex 0, label "PDF",
      onView .scroll (tell ∘ .scrolled), onView .resize (tell ∘ .scrolled),
      onEvent .focus (tell (.focused true)), onEvent .blur (tell (.focused false)),
      .on .wheel fun
        | .wheel pointer _ deltaY =>
          if pointer.modifiers.control || pointer.modifiers.command then
            some (tell (.wheel pointer deltaY))
          else none
        | _ => none] ++
      Fingertip.watch (fun fingers => fingers.size == 2 || viewer.finger.heeds fingers) (tell ∘ .touch))
    #[if places.isEmpty then empty.keyed "empty" else (viewer.pages places tell).keyed "pages"]

end Viewer

end Web
