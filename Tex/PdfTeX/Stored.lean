import Tex.PdfTeX.State

/-!
# pdfTeX's part of a format file

What macros have made for the PDF by the time of `\dump` is there again for a job that starts from the format. Pages and
forms that have been shipped out are not kept.
-/

namespace Tex.PdfTex

/-- Reads values one after the other from a file, at a position that goes on with each of them. -/
abbrev Reader := StateT Nat (ReaderT ByteArray Option)

/-- A type whose values a format file can have. -/
class Stored (α : Type) where
  put : ByteArray → α → ByteArray
  take : Reader α

variable {α β : Type}

/-- Stores the `β` that stands for an `α`. -/
@[inline, instance_reducible] private def Stored.via [Stored β] (to : α → β) (of : β → α) : Stored α where
  put out a := put out (to a)
  take := of <$> take

open Stored

/-! ## Numbers, texts and collections -/

/-- Seven bits to a byte, the lowest first. The top bit says that there are more. -/
private partial def putNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then out.push n.toUInt8 else putNat (out.push (n % 128 + 128).toUInt8) (n / 128)

private partial def takeNat : Reader Nat := do
  let k ← get
  let some byte := (← read)[k]? | failure
  set (k + 1)
  if byte < 128 then return byte.toNat
  return byte.toNat - 128 + 128 * (← takeNat)

private partial def takeItems [Stored α] (count : Nat) (items : Array α) : Reader (Array α) := do
  if count == 0 then return items
  takeItems (count - 1) (items.push (← take))

instance : Stored Nat := ⟨putNat, takeNat⟩
instance : Stored Int := .via (fun n => if n < 0 then 2 * n.natAbs - 1 else 2 * n.natAbs)
  fun n => if n % 2 == 0 then n / 2 else -(n / 2 : Nat) - 1
instance : Stored Int32 := .via Int32.toInt Int32.ofInt
instance : Stored Bool := .via Bool.toNat (· != 0)

instance : Stored ByteArray where
  put out bytes := putNat out bytes.size ++ bytes
  take := do
    let size ← takeNat
    let k ← get
    let bytes ← read
    guard (k + size <= bytes.size)
    set (k + size)
    return bytes.extract k (k + size)

instance : Stored String := .via String.toUTF8 fun bytes => (String.fromUTF8? bytes).getD ""

instance [Stored α] : Stored (Array α) where
  put out items := items.foldl put (putNat out items.size)
  take := do takeItems (← takeNat) #[]

instance [Stored α] : Stored (List α) := .via List.toArray Array.toList
instance [Stored α] : Stored (Option α) := .via Option.toArray (·[0]?)

instance [Stored α] [Stored β] : Stored (α × β) where
  put out | (a, b) => put (put out a) b
  take := Prod.mk <$> take <*> take

/-! ## Objects -/

instance : Stored Target where
  put out
    | .name name => put out (0, name)
    | .number number => put out (1, number)
    | .page index view => put out (2, index, view)
  take := do
    match ← takeNat with
    | 0 => .name <$> take
    | 1 => .number <$> take
    | _ => .page <$> take <*> take

instance : Stored Action where
  put out
    | .user content => put out (0, content)
    | .goto target file newWindow element => put out (1, target, file, newWindow, element)
  take := do
    match ← takeNat with
    | 0 => .user <$> take
    | _ => return .goto (← take) (← take) (← take) (← take)

instance : Stored PageBox := .via
  (fun | .media => 0 | .crop => 1 | .bleed => 2 | .trim => 3 | .art => 4)
  (fun | 0 => .media | 2 => .bleed | 3 => .trim | 4 => .art | _ => .crop)

instance : Stored ImagePage := .via (fun | .number number => (number, .empty) | .name name => (0, name))
  fun (number, name) => if number == 0 then .name name else .number number

instance : Stored FontMapChange := .via (fun | .file argument => (true, argument) | .line argument => (false, argument))
  fun (isFile, argument) => if isFile then .file argument else .line argument

instance : Stored Outline := .via (fun o => (o.action, o.count, o.title, o.attributes))
  fun (action, count, title, attributes) => { action, count, title, attributes }

instance : Stored RawObject := .via (fun o => (o.number, o.content, o.stream, o.compress, o.file?))
  fun (number, content, stream, compress, file?) => { number, content, stream, compress, file? }

instance : Stored Image := .via
  (fun i => (i.object, i.file, i.data, i.page, i.box, i.attributes, i.colorSpace, i.isImmediate, i.isCopied))
  fun (object, file, data, page, box, attributes, colorSpace, isImmediate, isCopied) =>
    { object, file, data, page, box, attributes, colorSpace, isImmediate, isCopied }

instance : Stored ColorState := .via (fun s => (s.current, s.saved)) fun (current, saved) => { current, saved }

instance : Stored ColorStack := .via (fun s => (s.onPages, s.inForms, s.isDirect, s.isForPages))
  fun (onPages, inForms, isDirect, isForPages) => { onPages, inForms, isDirect, isForPages }

instance : Stored Sized := .via (fun s => (s.object, s.width, s.height, s.depth))
  fun (object, width, height, depth) => { object, width, height, depth }

instance : Stored WaitingForm := .via (fun f => (f.object, f.box, f.attributes, f.resources))
  fun (object, box, attributes, resources) => { object, box, attributes, resources }

instance : Stored FontExtras := .via (fun e => (e.attributes, e.characters, e.hasToUnicode))
  fun (attributes, characters, hasToUnicode) => { attributes, characters, hasToUnicode }

instance [Stored α] : Stored (Std.HashMap Nat α) := .via Std.HashMap.toArray (.ofList ·.toList)
instance : Stored (Std.HashSet Nat) := .via Std.HashSet.toArray (.ofArray ·)

instance : Stored State := .via
  (fun state =>
    let extras := state.extras
    ((extras.objectCount, extras.objects, extras.images, extras.outlines, extras.openAction),
      (extras.info, extras.catalog, extras.names, extras.trailer, state.trailerId),
      (extras.fontNumbers, extras.fontObjects, extras.fontMap, extras.glyphToUnicode, extras.spaceFont, state.fontExtras),
      (state.waitingObjects, state.waitingImages, state.waitingForms, state.filledObjects),
      (state.forms, state.images, state.imageBoxes, state.clearPictures, state.groupedPages),
      (state.colorStacks, state.pageObjects)))
  fun ((objectCount, objects, images, outlines, openAction), (info, catalog, names, trailer, trailerId),
      (fontNumbers, fontObjects, fontMap, glyphToUnicode, spaceFont, fontExtras),
      (waitingObjects, waitingImages, waitingForms, filledObjects),
      (forms, sized, imageBoxes, clearPictures, groupedPages),
      (colorStacks, pageObjects)) => {
    extras := {
      objectCount, objects, images, outlines, openAction, info, catalog, names, trailer
      fontNumbers, fontObjects, fontMap, glyphToUnicode, spaceFont }
    trailerId, fontExtras, waitingObjects, waitingImages, waitingForms, filledObjects, forms, images := sized
    imageBoxes, clearPictures, groupedPages, colorStacks, pageObjects
    namedObjects := objects.size, namedImages := images.size }

def State.toBytes (state : State) : ByteArray := put .empty state

def State.ofBytes? (bytes : ByteArray) : Option State := (((take : Reader State).run 0).run bytes).map (·.1)

end Tex.PdfTex
