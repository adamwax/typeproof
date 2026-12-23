import Web.Viewer

/-! The pages that the server makes while people type, each as a PDF of its own. A whole PDF is always a little older than the text. So the
server tells of the pages that are newer before it tells of the PDF that they belong to, and what somebody has typed never leaves
the screen again. When text moves from one page to the next, people see both change at once. -/

namespace Web

/-- A page that the server has told of. -/
structure ToldPage where
  /-- Where the PDF is that it belongs to. -/
  pdf : String
  /-- Where it is itself. -/
  address : String
  /-- Where the PDF is that has the data which it leaves out. -/
  source : String
  /-- How many pages the server had told of before this one. -/
  turn : Nat := 0
  /-- The same for the first page in its place that has been left out for a newer one, or for the page itself. -/
  since : Nat := 0
deriving Inhabited

/-- A page on its way. -/
structure ComingPage extends ToldPage where
  /-- The page, once it is here. -/
  file : Option ByteArray := none
  /-- Where everything on it comes from in the source, once that has been answered. -/
  sources : Option (Option Pdf.Sources) := none
  /-- Whether others have waited for it long enough. -/
  isLate : Bool := false
deriving Inhabited

def ComingPage.isHere (page : ComingPage) : Bool := page.file.isSome && page.sources.isSome

/-- A page that can be put in place as soon as the ones are here that belong to it. `turn` and `since` are those of the `ToldPage`. -/
structure HeldPage extends NewPage where
  turn : Nat
  since : Nat
deriving Inhabited

/-- What the server has told of and is not on screen. -/
structure Fresh where
  /-- Where the PDFs are that are newer than the one on screen, the newest first. -/
  pdfs : List String := []
  /-- The newest pages by their indexes, until somebody can see them. -/
  waiting : Std.HashMap Nat ToldPage := {}
  /-- One that is here waits for the PDF that it takes data from. -/
  coming : Std.HashMap Nat ComingPage := {}
  held : Std.HashMap Nat HeldPage := {}
  /-- Whether there is an alarm for the held pages. -/
  isHolding : Bool := false
  /-- How many pages the server has told of. -/
  told : Nat := 0
deriving Inhabited

namespace Fresh

/-- Takes in that there is a PDF, which is newer than all others. `shown` is the one on screen. -/
def hear (fresh : Fresh) (pdf shown : String) : Fresh :=
  if pdf == shown || fresh.pdfs.contains pdf then fresh else { fresh with pdfs := pdf :: fresh.pdfs }

/-- Takes in that there is a page, which is newer than all others with its index. -/
def tell (fresh : Fresh) (index : Nat) (page : ToldPage) (shown : String) : Fresh :=
  let fresh := fresh.hear page.pdf shown
  let turn := fresh.told
  { fresh with told := turn + 1, waiting := fresh.waiting.insert index { page with turn, since := (fresh.waiting[index]?).elim turn (·.since) } }

/-- A PDF, and all that are newer. -/
def since (fresh : Fresh) (pdf : String) : List String := pdf :: fresh.pdfs.takeWhile (· != pdf)

/-- Has the pages come that somebody can see, and returns their addresses. One that is on its way still comes first, because over a slow
connection there might never be a whole one otherwise. -/
def call (fresh : Fresh) (isSeen : Nat → Bool) : Fresh × List String :=
  fresh.waiting.fold (init := (fresh, [])) fun (fresh, addresses) index page =>
    if !isSeen index || fresh.coming.contains index then (fresh, addresses)
    else ({ fresh with waiting := fresh.waiting.erase index, coming := fresh.coming.insert index { page with } }, page.address :: addresses)

def keep (fresh : Fresh) (index : Nat) (page : ComingPage) : Fresh := { fresh with coming := fresh.coming.insert index page }

/-- Takes in a part of a page on its way, or gives the page up if there is `none`. Returns the page with its index once all of it is here. -/
def take (fresh : Fresh) (address : String) (add? : ComingPage → Option ComingPage) : Fresh × Option (Nat × ComingPage) :=
  match fresh.coming.toList.find? (·.2.address == address) with
  | none => (fresh, none)
  | some (index, page) =>
    let others := { fresh with coming := fresh.coming.erase index }
    match add? page with
    | none => (others, none)
    | some page => if page.isHere then (others, some (index, page)) else (others.keep index page, none)

/-- Lets go of the pages that wait for data from a PDF. Returns them with their indexes. -/
def release (fresh : Fresh) (source : String) : Fresh × List (Nat × ComingPage) :=
  let (waiting, others) := fresh.coming.toList.partition fun (_, page) => page.isHere && page.source == source
  ({ fresh with coming := .ofList others }, waiting)

/-- Takes in what people will see of a page that is here. -/
def hold (fresh : Fresh) (index : Nat) (page : ComingPage) (book : Book) : Fresh :=
  let { pdf, turn, since, sources, .. } := page
  let since := (fresh.held[index]?).elim since (·.since)
  { fresh with held := fresh.held.insert index { pdf, book, sources := sources.join, turn, since } }

/-- Takes out the pages that can be put in place now. Text may have moved from one to another, and would be on none of them for a moment if
they came one by one. So a page in view waits for the others there that the server has told of before it, or right after it. -/
def ripe (fresh : Fresh) (isInView : Nat → Bool) : Fresh × List (Nat × NewPage) :=
  let missing := (fresh.coming.toList.map fun (index, page) => (index, page.since)) ++ fresh.waiting.toList.map fun (index, page) => (index, page.since)
  let missing := missing.filter fun (index, _) => isInView index && !(fresh.coming[index]?).any (·.isLate)
  let held := fresh.held.toList.mergeSort fun (_, one) (_, other) => other.turn ≤ one.turn
  let (ripe, _) := held.foldl (init := ([], missing)) fun (ripe, missing) (index, page) =>
    let waits := isInView index && missing.any fun (other, since) => other != index && since ≤ page.turn + 1
    if waits then (ripe, (index, page.since) :: missing) else ((index, page.toNewPage) :: ripe, missing)
  ({ fresh with held := ripe.foldl (fun held (index, _) => held.erase index) fresh.held }, ripe)

/-- Lets no page wait any longer for one that is on its way now. -/
def hurry (fresh : Fresh) : Fresh := { fresh with coming := fresh.coming.map fun _ page => { page with isLate := true } }

/-- Whether a PDF has to wait for a page that somebody can see and that belongs to it or to a newer one. `shown?` tells to which PDF
the page belongs that is on screen now, if it is a new one. -/
def lacks (fresh : Fresh) (pdf : String) (isSeen : Nat → Bool) (shown? : Nat → Option String) : Bool :=
  let since := fresh.since pdf
  let isMissing (index : Nat) (belongs : String) : Bool :=
    isSeen index && since.contains belongs && !(shown? index).any since.contains
  fresh.waiting.any (fun index page => isMissing index page.pdf) || fresh.coming.any (fun index page => isMissing index page.pdf) ||
    fresh.held.any fun index page => isMissing index page.pdf

/-- Takes in that a PDF is on screen now. The pages of older ones do not matter any more. -/
def settle (fresh : Fresh) (pdf : String) : Fresh :=
  let since := fresh.since pdf
  { fresh with
    pdfs := since.tail
    waiting := fresh.waiting.filter fun _ page => since.contains page.pdf
    coming := fresh.coming.filter fun _ page => since.contains page.pdf
    held := fresh.held.filter fun _ page => since.contains page.pdf }

end Fresh

end Web
