import Tests.Web.Check
import Web.Painter
import Web.Viewer

/-! How the pages of a PDF are laid out, and how they are painted. -/

open Web

namespace WebTests

def book : Book where
  sizes := #[(612, 792), (612, 792), (300, 400), (612, 792)]
  page index := {
    width := 612, height := 792
    links := if index == 0 then #[{ x := 72, y := 72, width := 90, height := 12, target := .page 2 (some 50) }]
      else #[] }

def doing (viewer : Viewer) (action : Act Viewer Unit) : Viewer :=
  (action viewer #[]).1.2

/-- The view after the browser has scrolled it. -/
def seen (top width height : Float) : View :=
  { left := 0, top, width, height, contentWidth := width, contentHeight := height }

/-- The page and the point on it, in points, that is under a point of the view. -/
def under (viewer : Viewer) (x y : Float) : Option (Nat × Float × Float) := do
  let (x, y) := (viewer.shown.left + x, viewer.shown.top + y)
  let place ← viewer.places.find? fun place => place.top + place.height ≥ y
  return (place.page, (x - place.left) / viewer.scale, (y - place.top) / viewer.scale)

def near (a b : Float) (tolerance : Float := 1.5) : Bool := (a - b).abs ≤ tolerance

/-- Which page the counter names, for pages of these sizes that are scrolled down by `top` in a view of 736 by 900. -/
def countingTests : Check Unit := do
  let slides (count : Nat) : Array (Float × Float) := .replicate count (453.54, 255.12)
  let a4 : Array (Float × Float) := .replicate 3 (595.28, 841.89)
  let mixed : Array (Float × Float) := #[(612, 792), (300, 370), (612, 792)]
  for (what, sizes, top, expected) in [
      ("slides at the top", slides 9, 0, 1), ("slides after one turn of the wheel", slides 9, 100, 2),
      ("slides one row further", slides 9, 412, 2), ("a slide that lacks half a pixel", slides 9, 424.5, 2),
      ("slides just before the end", slides 9, 2700, 8), ("slides at the end", slides 9, 2778, 9),
      ("the end as a browser rounds it", slides 9, 2777.4, 9), ("two slides that fit as a whole", slides 2, 0, 1),
      ("three slides at the end", slides 3, 342, 3), ("a single slide", slides 1, 0, 1),
      ("a page of A4 at the top", a4, 0, 1), ("one that still fills most of the view", a4, 540, 1),
      ("the next one as soon as it does", a4, 580, 2), ("pages of A4 at the end", a4, 2130, 3),
      ("a tall page that fills most of the view, above a small one", mixed, 470, 1),
      ("the small one once it does not", mixed, 480, 2), ("the small one as long as the next does not", mixed, 910, 2),
      ("the next tall one once it does", mixed, 930, 3), ("no pages", #[], 0, 1)] do
    let viewer := doing {} (Viewer.update (.scrolled (seen top 736 900)))
    let viewer := { viewer with book := { book with sizes } }
    expect s!"the page of {what}" (viewer.currentPage viewer.places + 1) expected

def viewerTests : Check Unit := do
  countingTests
  let viewer := doing {} (Viewer.update (.scrolled (seen 0 736 900)))
  let viewer := doing viewer (Viewer.show_ "/a.pdf" book)
  expect "a page is as wide as the view allows" (viewer.places.map (·.width)) #[700, 700, 343, 700]
  expect "smaller pages stand in the middle" (viewer.places.map (·.left)) #[18, 18, 196, 18]
  expect "only pages near the view are read" (viewer.drawings.toList.map (·.1)).mergeSort [0, 1]
  let later := doing viewer (Viewer.update (.scrolled (seen 2000 736 900)))
  check "scrolling reads the next ones" (later.drawings.contains 2 && later.drawings.contains 3)
  expect "and counts them" (later.currentPage later.places) 3
  let long := doing viewer (Viewer.show_ "/long.pdf" { book with sizes := Array.replicate 100 (612, 792) })
  let read := (List.range 100).foldl (init := long) fun viewer step =>
    doing viewer (Viewer.update (.scrolled (seen (step.toFloat * 900) 736 900)))
  let last := (read.currentPage read.places)
  check "pages far from the view are let go"
    (read.drawings.contains last && read.drawings.keys.all fun page => last - Viewer.spare - 2 ≤ page)
    fun _ => toString (read.drawings.keys)
  check "and read again when they are needed" ((doing read (Viewer.update (.scrolled (seen 0 736 900)))).drawings.contains 0)
  let reached := doing viewer (Viewer.update (.goTo 2 50))
  check "a link leads to its place" ((under reached 368 12).any fun (page, _, y) => page == 2 && near y 50)
    fun _ => toString (under reached 368 12)
  let wider := doing later (Viewer.update (.scrolled (seen 2000 1000 900)))
  expect "a wider view makes the pages wider" (wider.places.map (·.width)) #[964, 964, 473, 964]
  let editions (viewer : Viewer) : List Nat := (List.range 4).map viewer.editionOf
  let changed : Book := { book with page := fun index => if index == 3 then { book.page 0 with width := 611 } else book.page index }
  let next := doing later (Viewer.show_ "/b.pdf" changed)
  expect "a PDF that replaces another stays in its place" next.shown.top 2000
  expect "pages near the view are only painted again if they have changed" (editions next) [2, 1, 1, 2]
  expect "also in the PDF after that" (editions (doing next (Viewer.show_ "/c.pdf" changed))) [3, 1, 1, 2]
  for round in [0:200] do
    let top := (← random 0 2500).toFloat
    let start := doing viewer (Viewer.update (.scrolled (seen top 736 900)))
    let (x, y) := ((← random 200 530).toFloat, (← random 0 900).toFloat)
    let pointer : Pointer := { x, y, offsetX := x, offsetY := y, modifiers := { control := true } }
    let deltaY := (← random 0 300).toFloat - 150
    let zoomed := doing start (Viewer.update (.wheel pointer deltaY))
    match under start x y, under zoomed x y with
    | some (page, left, top), some (page', left', top') =>
      let isEdge := top > (book.sizes[page]!).2 - 20 || top < 20 || zoomed.shown.top == 0 || zoomed.shown.left == 0
      check s!"zooming keeps what is under the pointer {round}"
        (isEdge || (page == page' && near left left' 3 && near top top' 3))
        fun _ => s!"{(page, left, top)} {(page', left', top')}"
    | _, _ => pure ()

  let letter : Pdf.Path := #[.move 0 0, .line 1 0, .line 0 1, .close]
  let box : Pdf.Path := #[.move 0 0, .line 9 0, .line 9 9, .close]
  let drawing : Pdf.Drawing := {
    width := 100, height := 50, glyphs := #[{ outline := letter }]
    commands := #[
      .glyph 0 { a := 10, d := -10, e := 20, f := 30 } (.solid {}),
      .glyph 0 { a := 10, d := -10, e := 30, f := 30 } (.solid {}),
      .beginGroup 0.5 .normal, .fill box .evenOdd (.solid { red := 1 }), .beginMask .alpha,
      .fill box .nonzero (.solid { blue := 1 }), .endGroup] }
  let (painter, commands) := ({} : Painter).load drawing
  check "an outline is sent once" (commands == #[.savePath 0 (letter.map Painter.segment)])
  check "and not again" (painter.load drawing).2.isEmpty
  let steps := painter.steps drawing 200 100
  check "glyphs that are set alike are filled together"
    (steps.contains (.paintPaths (some .nonzero) false #[(0, 2, -3), (0, 3, -3)])) fun _ => reprStr steps
  check "shapes are filled in their colour"
    (steps.contains (.fillColor { red := 255, green := 0, blue := 0 }) && steps.contains (.fill .evenOdd))
  let (red, blue) := (({ red := 1 } : Pdf.Color), ({ blue := 1 } : Pdf.Color))
  let mark (x : Float) (ink : Pdf.Color) : Pdf.Command := .stamp 0 { e := x, f := 5 } (some (.evenOdd, red)) (some ({ width := 3, cap := .round }, ink))
  let marks := (painter.steps { drawing with commands := #[mark 10 blue, mark 20 blue, mark 30 red] } 200 100).extract 1
  expect "marks that are set alike are painted together, and then only what changes is set" marks
    #[.setTransform { a := 2, d := 2 }, .fillColor { red := 255, green := 0, blue := 0 }, .strokeColor { red := 0, green := 0, blue := 255 },
      .lineWidth 3, .lineCap .round, .lineJoin .miter, .miterLimit 10, .lineDash #[] 0,
      .paintPaths (some .evenOdd) true #[(0, 10, 5), (0, 20, 5)], .strokeColor { red := 255, green := 0, blue := 0 },
      .paintPaths (some .evenOdd) true #[(0, 30, 5)]]
  let busy : Pdf.Drawing := {
    drawing with
    commands := (Array.range 100000).map fun index =>
      if index % 2 == 0 then .glyph 0 {} (.solid {}) else .stroke box {} (.solid {}) }
  let started ← IO.monoMsNow
  let count ← IO.lazyPure fun _ => (painter.steps busy 200 100).size
  let time := (← IO.monoMsNow) - started
  check "many lines between letters take a moment" (count > 100000 && time < 3000) fun _ => s!"{time} ms for {count} steps"
  let layers (steps : Array Draw) : Array Draw := steps.filter fun step =>
    step matches .blend _ | .beginLayer .. | .brightnessToAlpha | .endLayer ..
  expect "a group shows through its mask" (layers steps) #[.blend "source-over", .beginLayer 200 100 false,
    .blend "destination-in", .beginLayer 200 100 false, .endLayer 0 0, .endLayer 0 0]
  let square (left top size : Float) : Pdf.Path :=
    ({ left, low := top, right := left + size, high := top + size } : Pdf.Rectangle).path
  let spot : Pdf.Drawing := { width := 100, height := 50, commands := #[
    .beginGroup 1 .multiply, .fill (square 0 0 99) .nonzero (.solid {}), .beginMask .luminosity, .save,
    .clip (square 10 20 5) .nonzero, .fill (square 0 0 99) .nonzero (.solid { red := 1 }), .restore, .endGroup] }
  expect "both are only as large as what one can see of them" (layers (({} : Painter).steps spot 200 100))
    #[.blend "multiply", .beginLayer 10 10 false, .blend "destination-in", .beginLayer 10 10 true,
      .brightnessToAlpha, .endLayer 0 0, .endLayer 20 40]
  let plain : Pdf.Drawing := { width := 100, height := 50, commands := #[
    .beginGroup 0.5 .normal, .blend .normal, .save, .clip (square 10 20 5) .nonzero, .fill (square 0 0 99) .nonzero (.solid {}), .restore,
    .endGroup] }
  expect "so is one that starts with its blend mode" (layers (({} : Painter).steps plain 200 100))
    #[.blend "source-over", .beginLayer 10 10 false, .blend "source-over", .endLayer 20 40]
  let cut (path : Pdf.Path) : Array Draw :=
    (({} : Painter).steps { width := 100, height := 50, commands := #[.clip path .nonzero] } 200 100).extract 2
  let (exact, whole) : Pdf.Rectangle × Pdf.Rectangle :=
    ({ left := 10.2, low := 20, right := 15.3, high := 25.001 }, { left := 10, low := 20, right := 15.5, high := 25 })
  expect "an upright clip goes to the next whole pixels" (cut exact.path) #[.path (whole.path.map Painter.segment), .clip .nonzero]
  expect "any other stays as it is" (cut letter) #[.path (letter.map Painter.segment), .clip .nonzero]
  let stops : Array Pdf.GradientStop := #[{ offset := 0, color := {} }, { offset := 1, color := { red := 1 } }]
  let ball : Pdf.Drawing := { width := 100, height := 50, commands := #[
    .fill box .nonzero (.radial 0 0 0 0 0 1 stops { a := 9, d := 4 })] }
  expect "circles are placed apart from the shape that they fill" ((({} : Painter).steps ball 200 100).extract 1 6)
    #[.setTransform { a := 2, d := 2 }, .path (box.map Painter.segment), .setTransform { a := 18, d := 8 },
      .fillGradient (.radial 0 0 0 0 0 1 #[(0, { red := 0, green := 0, blue := 0 }), (1, { red := 255, green := 0, blue := 0 })]),
      .fill .nonzero]

  let photo : Pdf.Drawing := {
    width := 100, height := 50, images := #[{ width := 2, height := 2, data := .jpeg (.mk #[1, 2]), name := 5 }]
    commands := #[.image 0 {} 1] }
  let isPainted (painter : Painter) : Bool := (painter.steps photo 200 100).any (· matches .image ..)
  let (painter, commands) := ({} : Painter).load photo
  check "a photo is painted once it is decoded" (commands == #[.decodeImage 0 "image/jpeg" (.mk #[1, 2])] &&
    !isPainted painter && isPainted (painter.arrive 0 2 2).1)
  let hasPhoto (commands : Array Command) : Bool :=
    commands.any fun | .draw _ steps => steps.any (· matches .image ..) | _ => false
  let shown (painter : Painter) : Painter × Array Command :=
    painter.show_ 7 { viewer := "viewer", edition := 0, page := 0, width := 200, height := 100 } photo
  let (waiting, before) := shown painter
  let (painter', after) := waiting.arrive 0 2 2
  check "a page that waits for a photo is painted again with it, and then only if something changes"
    (!hasPhoto before && hasPhoto after && !hasPhoto (shown painter').2)
  expect "a photo on none of the pages is let go" ((painter.arrive 0 2 2).1.trim {}).2.size 1
  check "one that is still on one is kept" ((painter.arrive 0 2 2).1.trim [("viewer", .ofList [(0, photo)])]).2.isEmpty
  check "whichever viewer that is in" ((painter.arrive 0 2 2).1.trim [("viewer", {}), ("other", .ofList [(0, photo)])]).2.isEmpty
  let picture : Pdf.Drawing := { photo with
    images := #[{ width := 1, height := 1, data := .rgba (.mk #[1, 2, 3, 4]), name := 7 }] ++ photo.images }
  let (next, added) := (painter.arrive 0 2 2).1.load picture
  check "the next PDF brings only what is new" (added == #[.createImage 1 1 1 (.mk #[1, 2, 3, 4])] && isPainted next)
  check "one that is decoded too late goes at once" (((painter.trim {}).1.arrive 0 2 2).2 == #[.forgetImage 0])
  let many : Pdf.Drawing := { width := 100, height := 50, glyphs := (Array.range 5000).map fun size => { outline := #[.move size.toFloat 0] } }
  let crowded := (({} : Painter).load drawing).1.load many |>.1
  expect "outlines go once there are many that no page needs" (crowded.trim [("viewer", .ofList [(0, drawing)])]).2.size 5000
  check "until then they are kept for the next PDF" (((({} : Painter).load drawing).1.trim {}).2.isEmpty)
  let paint (viewer : String) (canvas : NodeId) (painter : Painter) : Painter × Array Command :=
    painter.show_ canvas { viewer, edition := 0, page := 0, width := 200, height := 100 } drawing
  let (both, _) := paint "other" 8 (paint "viewer" 7 {}).1
  check "the first pages of two viewers don't take each other's place"
    ((paint "viewer" 7 both).2.isEmpty && (paint "other" 8 both).2.isEmpty)
  expect "what is saved is restored" (steps.filter (· == .save)).size (steps.filter (· == .restore)).size

end WebTests
