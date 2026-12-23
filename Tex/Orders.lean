import Std.Data.String.ToNat

/-!
# What the server and an engine that stays tell each other

`leantex --stay` does not end after a pass through a document. It gets orders on its standard input and reports on its standard
output what came of them, so a page with new text can go on from what it knows already. Each order and each report is a line, with
a tab between its parts.
-/

namespace Tex

/-! ## Lines -/

namespace Line

/-- Whether something can be a part of a line, which has no way to write a tab or the end of a line. -/
def fits (part : String) : Bool := part.toList.all (' ' ≤ ·)

def join (parts : List String) : String := "\t".intercalate parts

def split (line : String) : List String := (line.split '\t').toList.map (·.copy)

theorem split_join {parts : List String} (fit : ∀ part ∈ parts, fits part) (isSome : parts ≠ []) :
    split (join parts) = parts := by
  have noTab : ∀ part ∈ parts, '\t' ∉ part.toList := fun part mem tab => by
    simpa using List.all_eq_true.mp (fit part mem) _ tab
  have split := String.toList_split_intercalate noTab
  rw [ite_eq_right isSome] at split
  exact split

theorem fits_repr (number : Nat) : fits number.repr := by
  refine List.all_eq_true.mpr fun digit mem => ?_
  have : digit.isDigit := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (Nat.toList_repr ▸ mem)
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact decide_eq_true (UInt32.le_trans (by decide) this.1)

end Line

/-- A place in a file of the project. -/
structure Place where
  path : String
  /-- How many characters come before it. -/
  position : Nat
deriving BEq, DecidableEq, Repr, Inhabited

namespace Place

private def parts (places : List Place) : List String := places.flatMap fun { path, position } => [path, position.repr]

private def ofParts? : List String → Option (List Place)
  | [] => some []
  | path :: position :: rest => do return { path, position := ← position.toNat? } :: (← ofParts? rest)
  | _ => none

private theorem ofParts?_parts (places : List Place) : ofParts? (parts places) = some places := by
  induction places with
  | nil => rfl
  | cons place places ih => simp only [parts, List.flatMap_cons] at ih ⊢; simp [ofParts?, ih]

private theorem fits_parts {places : List Place} (fit : ∀ path ∈ places.map (·.path), Line.fits path) :
    ∀ part ∈ parts places, Line.fits part := by
  intro part mem
  obtain ⟨place, isIn, mem⟩ := List.mem_flatMap.mp mem
  rcases (by simpa using mem : part = place.path ∨ part = place.position.repr) with rfl | rfl
  · exact fit _ (List.mem_map_of_mem isIn)
  · exact Line.fits_repr _

end Place

/-! ## Orders -/

/-- What the server tells the engine. Each order that takes a while has a number, which grows. -/
inductive Order where
  /-- The file at a path has this text now, for every `page` until the next `finish`. So many bytes of it follow the line. -/
  | text (path : String) (size : Nat)
  /-- Asks for the pages with these places, the latest change first. -/
  | page (id : Nat) (places : List Place)
  /-- Asks for a pass through the whole document, and for all files that come of it. -/
  | finish (id : Nat) (places : List Place)
  /-- Nobody wants the `finish` that is under way any more. -/
  | stop
  /-- Answers `missing`. -/
  | answer (name : String) (isInstalled : Bool)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Order

/-- What an order says about names. They have to fit into a line. -/
def names : Order → List String
  | .text path _ => [path]
  | .page _ places | .finish _ places => places.map (·.path)
  | .stop => []
  | .answer name _ => [name]

private def parts : Order → List String
  | .text path size => ["text", path, size.repr]
  | .page id places => "page" :: id.repr :: Place.parts places
  | .finish id places => "finish" :: id.repr :: Place.parts places
  | .stop => ["stop"]
  | .answer name isInstalled => ["answer", name, if isInstalled then "installed" else "no"]

def line (order : Order) : String := Line.join order.parts

/-- Reads a line. An order whose places make no sense still has to be carried out, because the server waits for that. -/
def ofLine? (line : String) : Option Order :=
  match Line.split line with
  | ["text", path, size] => size.toNat?.map (.text path ·)
  | "page" :: id :: places => id.toNat?.map (.page · ((Place.ofParts? places).getD []))
  | "finish" :: id :: places => id.toNat?.map (.finish · ((Place.ofParts? places).getD []))
  | ["stop"] => some .stop
  | ["answer", name, word] => some (.answer name (word == "installed"))
  | _ => none

theorem ofLine?_line {order : Order} (fit : ∀ name ∈ order.names, Line.fits name) : ofLine? order.line = some order := by
  have fits : ∀ part ∈ order.parts, Line.fits part := by
    cases order with
    | page id places | finish id places =>
      simp only [parts, List.forall_mem_cons]
      exact ⟨by decide, Line.fits_repr id, Place.fits_parts fit⟩
    | answer name isInstalled =>
      simp only [parts, List.forall_mem_cons]
      exact ⟨by decide, fit _ (List.mem_singleton_self _), by cases isInstalled <;> decide, by simp⟩
    | text path size => simpa [parts, Line.fits_repr, names] using ⟨by decide, fit _ (List.mem_singleton_self _)⟩
    | stop => decide
  rw [ofLine?, line, Line.split_join fits (by cases order <;> simp [parts])]
  cases order with
  | answer name isInstalled => cases isInstalled <;> simp [parts]
  | _ => simp [parts, Place.ofParts?_parts]

end Order

/-! ## Reports -/

/-- What the engine tells the server. -/
inductive Report where
  /-- A file for the output folder, where it belongs at this path. So many bytes of it follow the line. -/
  | file (path : String) (size : Nat)
  /-- A file that does not belong in the output folder any more. -/
  | gone (path : String)
  /-- A page of the document, which came right before this as `page.pdf` and `page.sources`. Up to its end, there are so many
  errors that the last whole pass did not have. If it `hasMore`, the next page that people have does not go on where this one ends,
  so there will be another one in its place. -/
  | shown (id page errors : Nat) (hasMore : Bool := false)
  /-- Each place of a `page` has its page, or an error has ended the search. So the next order can come. Until it does, there may be
  other pages, which have to go on from these. -/
  | free (id : Nat)
  /-- A `page` is done. -/
  | ready (id : Nat)
  /-- A `finish` is done, with the exit code that a process of its own would have. All its files came right before this. -/
  | done (id code : Nat)
  /-- An order has ended before that, because of a newer one or of `stop`. -/
  | dropped (id : Nat)
  /-- So many pages of a `finish` are done. -/
  | progress (id pages : Nat)
  /-- A `finish` waits for a file that is in no TeX tree. -/
  | missing (id : Nat) (name : String)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Report

/-- The number of the order that a report is about. A file belongs to the next report that has one. -/
def order? : Report → Option Nat
  | .file .. | .gone _ => none
  | .shown id .. | .free id | .ready id | .done id _ | .dropped id | .progress id _ | .missing id _ => some id

/-- What a report says about names. They have to fit into a line. -/
def names : Report → List String
  | .file path _ | .gone path => [path]
  | .missing _ name => [name]
  | _ => []

private def parts : Report → List String
  | .file path size => ["file", path, size.repr]
  | .gone path => ["gone", path]
  | .shown id page errors hasMore => ["shown", id.repr, page.repr, errors.repr] ++ if hasMore then ["more"] else []
  | .free id => ["free", id.repr]
  | .ready id => ["ready", id.repr]
  | .done id code => ["done", id.repr, code.repr]
  | .dropped id => ["dropped", id.repr]
  | .progress id pages => ["at", id.repr, pages.repr]
  | .missing id name => ["missing", id.repr, name]

def line (report : Report) : String := Line.join report.parts

def ofLine? (line : String) : Option Report := do
  match Line.split line with
  | ["file", path, size] => return .file path (← size.toNat?)
  | ["gone", path] => return .gone path
  | "shown" :: id :: page :: errors :: rest => return .shown (← id.toNat?) (← page.toNat?) (← errors.toNat?) (rest == ["more"])
  | ["free", id] => return .free (← id.toNat?)
  | ["ready", id] => return .ready (← id.toNat?)
  | ["done", id, code] => return .done (← id.toNat?) (← code.toNat?)
  | ["dropped", id] => return .dropped (← id.toNat?)
  | ["at", id, pages] => return .progress (← id.toNat?) (← pages.toNat?)
  | ["missing", id, name] => return .missing (← id.toNat?) name
  | _ => none

theorem ofLine?_line {report : Report} (fit : ∀ name ∈ report.names, Line.fits name) : ofLine? report.line = some report := by
  have fits : ∀ part ∈ report.parts, Line.fits part := by
    cases report with
    | shown _ _ _ hasMore => cases hasMore <;> simp [parts, Line.fits_repr] <;> decide
    | _ => simp_all [parts, names, Line.fits_repr] <;> decide
  rw [ofLine?, line, Line.split_join fits (by cases report <;> simp [parts])]
  cases report with
  | shown _ _ _ hasMore => cases hasMore <;> simp [parts]
  | _ => simp [parts]

end Report

end Tex
