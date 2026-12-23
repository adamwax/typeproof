import Tests.Web.Check
import Web.Painter

/-! Large images are unpacked beside the page, one after the other, and each as finely as the pages show it. -/

open Web

namespace WebTests

/-- A painter, and what the browser was told since the test last looked. -/
private structure Easel where
  painter : Painter := {}
  told : Array Command := #[]
deriving Inhabited

namespace Easel

private def tell (easel : Easel) (change : Painter → Painter × Array Command) : Easel :=
  let (painter, commands) := change easel.painter
  { painter, told := easel.told ++ commands }

/-- Shows a page of 100 by 100 points on a canvas that is `size` pixels wide. The canvas of each page has its own number. -/
private def show_ (easel : Easel) (page size : Nat) (drawing : Pdf.Drawing) : Easel :=
  (easel.tell (·.load drawing)).tell (·.show_ (100 + page) { viewer := "viewer", edition := 0, page, width := size, height := size } drawing)

private def next (easel : Easel) (middle : Nat := 0) : Easel := easel.tell (·.unpackNext (.pure [("viewer", middle)]))

/-- The images that the browser has been asked to unpack: its number for each, the image's, and how small it may become. -/
private def jobs (easel : Easel) : List (ImageId × Nat × Nat) :=
  easel.told.toList.filterMap fun
    | .unpackImage id job => (Wire.decode (α := Unpacking) job).map fun { image, grain } => (id, (image.data.get! 0).toNat, grain.across)
    | _ => none

/-- The numbers of the images that the canvases have shown. A place where one is still missing has none. -/
private def shown (easel : Easel) : List (NodeId × Option ImageId) :=
  easel.told.toList.flatMap fun
    | .draw canvas steps => (steps.foldl (init := (([] : List (NodeId × Option ImageId)), false)) fun (shown, isMissing) step => match step with
      | .image id .. => (shown ++ [(canvas, some id)], isMissing)
      | .fillColor color => (shown, color == Painter.ink Painter.waitingInk)
      | .fillRect _ => (if isMissing then shown ++ [(canvas, none)] else shown, isMissing)
      | _ => (shown, isMissing)).1
    | _ => []

private def forgotten (easel : Easel) : List ImageId :=
  easel.told.toList.filterMap fun
    | .forgetImage id => some id
    | _ => none

private def heard (easel : Easel) : Easel := { easel with told := #[] }

end Easel

/-- An image of 4000 by 4000 pixels that is still packed. -/
private def packed (number : Nat) : Pdf.Image :=
  { width := 4000, height := 4000, name := number.toUInt64
    data := .packed { (default : Pdf.Packed) with data := .mk #[number.toUInt8] } }

/-- A page that shows images side by side, each as many points wide as it says. -/
private def pageOf (images : List (Nat × Nat)) : Pdf.Drawing :=
  let places : List (Nat × Nat) := images.mapIdx fun index (_, size) => (size, (images.take index).foldl (init := 0) fun left (_, size) => left + size + 5)
  { width := 100, height := 100, images := (images.map (packed ·.1)).toArray
    commands := (places.mapIdx fun index (size, left) => .image index { a := size.toFloat, d := size.toFloat, e := left.toFloat } 1).toArray }

def largeImageTests : Check Unit := do
  let start := ({} : Easel).show_ 0 200 (pageOf [(1, 50), (2, 25)])
  expect "the place of a large image is marked until it is there" start.shown [(100, none), (100, none)]
  let first := start.heard.next.next
  expect "one image is unpacked at a time, and has a pixel for each of the screen" first.jobs [(0, 1, 40)]
  let there := first.heard.tell (·.arrive 0 100 100)
  expect "it is shown as soon as it is there, and nothing else is painted" there.shown [(100, some 0)]
  let second := there.heard.next
  expect "then comes the next one" second.jobs [(1, 2, 80)]
  let both := second.tell (·.arrive 1 50 50)
  expect "until all are there" both.heard.next.jobs []

  let larger := both.heard.show_ 0 400 (pageOf [(1, 50), (2, 25)])
  expect "an image stays on a page that gets larger" larger.shown [(100, some 0), (100, some 1)]
  let finer := larger.heard.next
  expect "and is unpacked again with more pixels" finer.jobs [(2, 1, 20)]
  let sharper := finer.heard.tell (·.arrive 2 200 200)
  expect "which take the place of the old ones" (sharper.shown, sharper.forgotten) ([(100, some 2)], [0])
  let smaller := ((sharper.next.tell (·.arrive 3 100 100)).show_ 0 200 (pageOf [(1, 50), (2, 25)])).heard.next
  expect "a page that gets smaller looks in the end as if it had never been larger" smaller.jobs [(4, 1, 40)]
  let added := (both.show_ 1 200 (pageOf [(3, 50)])).show_ 0 400 (pageOf [(1, 50), (2, 25)])
  expect "an image that is not there at all comes before a finer one" added.heard.next.jobs [(2, 3, 40)]

  let pages := (List.range 5).foldl (init := ({} : Easel)) fun easel page => easel.show_ page 200 (pageOf [(10 * page + 1, 50), (10 * page + 2, 50)])
  let order := (List.range 10).foldl (init := (pages, [])) fun (easel, order) id =>
    let easel := easel.heard.next (middle := 2)
    (easel.tell (·.arrive id 100 100), order ++ easel.jobs.map (·.2.1))
  expect "the pages near the middle of the view get theirs first" order.2 [21, 22, 31, 32, 11, 12, 41, 42, 1, 2]

  let shared := (({} : Easel).show_ 0 200 (pageOf [(1, 10), (1, 50), (1, 20)])).show_ 1 200 (pageOf [(1, 100)])
  expect "an image that is there several times is as fine as its largest place needs it" shared.next.jobs [(0, 1, 20)]
  let shared := (shared.next.tell (·.arrive 0 200 200)).heard
  expect "but not finer than it needs to be on the pages that are left" ((shared.tell fun painter => (painter.forget #[101], #[])).next).jobs [(1, 1, 40)]

  let left := (first.heard.tell fun painter => (painter.forget #[100], #[])).tell (·.arrive 0 100 100)
  expect "a page that is not there any more is left alone when its image arrives" left.shown []
  let late := ((first.heard.tell fun painter => (painter.forget #[100], #[])).tell (·.trim {})).tell (·.arrive 0 100 100)
  expect "an image that no page needs by then goes at once" late.forgotten [0]
  expect "but the next one waits until the browser is done with it" (((first.tell (·.trim {})).show_ 1 200 (pageOf [(3, 50)])).heard.next).jobs []

  let broken := first.heard.tell (·.fail 0)
  check "the place of an image that cannot be unpacked stays empty" (broken.shown.isEmpty && broken.told.any (· matches .draw ..))
  let rest := (broken.next.tell (·.arrive 1 50 50)).show_ 0 200 (pageOf [(1, 50), (2, 25)])
  expect "and it is not asked for again" (rest.jobs.map (·.2.1)) [2]

  let read (pages : List Nat) : List (String × Std.HashMap Nat Pdf.Drawing) :=
    [("viewer", .ofList (pages.map fun page => (page, pageOf [(page + 1, 50)])))]
  let scrolled := (List.range 6).foldl (init := ({} : Easel)) fun easel page =>
    ((easel.show_ page 200 (pageOf [(page + 1, 50)])).next.tell (·.arrive page 3000 2000)).tell fun painter => (painter.forget #[99 + page], #[])
  expect "images on pages out of view stay as long as there is room, the nearest first" ((scrolled.heard.tell (·.trim (read (List.range 6)))).forgotten.mergeSort) [0, 1, 2]
  expect "and those on pages that are far away go" ((scrolled.heard.tell (·.trim (read [5]))).forgotten.mergeSort) [0, 1, 2, 3, 4]

  let raw : Pdf.Packed := { (default : Pdf.Packed) with
    dict := ⟨#[("Width", .int 4), ("Height", .int 2), ("BitsPerComponent", .int 8), ("ColorSpace", .name "DeviceGray")]⟩
    data := .mk #[10, 20, 100, 102, 30, 40, 98, 100] }
  let grain : Pdf.Grain := { across := 2, down := 2 }
  expect "the browser gets the pixels with the size of the picture" (← unpack (Wire.encode ({ image := raw, grain } : Unpacking))).data
    (Wire.encode ((0 : UInt8), (2, 1), ((2 : Float), (1 : Float)), ByteArray.mk #[25, 25, 25, 255, 100, 100, 100, 255])).data
  expect "or nothing if there are none" (← unpack (Wire.encode ({ image := { raw with dict := {} }, grain } : Unpacking))).size 0
  expect "also if it is asked for something else" (← unpack (.mk #[1, 2, 3])).size 0

end WebTests
