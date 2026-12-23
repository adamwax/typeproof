import Std.Time.Date.PlainDate
import Tex.Files

/-!
# The folder for listings

Each document has an index there with the names of the files that it needs. A file that is in no index can go, and an index
can go when it is old.
-/

namespace Pygments.Minted

open Tex (FileAccess)

/-- The document that a folder is for. -/
structure Document where
  jobName : String
  /-- The checksum of the job's name, which is in the names of files. -/
  sum : String
  /-- When the job started, such as `20261222134056Z`. -/
  time : String

/-! ## Indexes -/

private structure Index where
  time : String
  files : List String

/-- A text in JSON. Only ASCII is as it is. -/
private def inJson (text : String) : String :=
  let unit (code : Nat) : String := "\\u" ++ String.ofList ((List.range 4).reverse.map fun place => Nat.digitChar (code / 16 ^ place % 16))
  let write (c : Char) : String :=
    if c == '"' || c == '\\' then s!"\\{c}"
    else if ' ' <= c && c <= '~' then c.toString
    else if c.toNat < 0x10000 then unit c.toNat
    else unit (0xd7c0 + c.toNat / 1024) ++ unit (0xdc00 + c.toNat % 1024)
  s!"\"{String.join (text.toList.map write)}\""

private def Index.write (index : Index) (document : Document) : String :=
  let files := ",\n".intercalate (index.files.map fun name => s!"    {inJson name}")
  s!"\{\n  \"jobname\": {inJson document.jobName},\n  \"md5\": {inJson document.sum},\n  \
    \"timestamp\": {inJson index.time},\n  \"cachefiles\": [\n{files}\n  ]\n}"

/-- Reads an index that has been written like this. -/
private def Index.read? (text : String) : Option Index := do
  let between? (start stop line : String) := ((line.dropPrefix? start).bind (·.dropSuffix? stop)).map (·.copy)
  let lines := text.splitOn "\n"
  let time ← lines.findSome? (between? "  \"timestamp\": \"" "\",")
  return { time, files := lines.filterMap fun line => (between? "    \"" "\"," line).or (between? "    \"" "\"" line) }

/-- The day of a time, counted from a certain one. -/
private def day? (time : String) : Option Int := do
  let digits ← (time.take 8).toNat?
  let month := .clip (digits / 100 % 100) (by decide)
  return (Std.Time.PlainDate.ofYearMonthDayClip (.ofNat (digits / 10000)) month (.clip (digits % 100) (by decide))).toEpochDay.toInt

/-- Whether an index counts for a job that has started at some time. -/
private def Index.isCurrent (index : Index) (time : String) : Bool :=
  match day? index.time, day? time with
  | some written, some today => today - written <= 30
  | _, _ => false

/-! ## Cleaning -/

/-- Whether a file is one of those that belong into the folder, by its name. -/
private def isCacheFile (name : String) : Bool :=
  match name.splitOn "." with
  | [stem, kind, "minted"] =>
    !stem.isEmpty && stem.all (fun c => c.isAlphanum || c == '_' || c == '-')
      && ["config", "data", "errlog", "highlight", "index", "message", "style"].contains kind
  | _ => false

/-- Deletes what no document needs, if there can be something new of that kind, and lists the files that this one needs. The name
of the folder ends with a slash. -/
def clean (files : FileAccess) (folder : String) (document : Document) (needed : List String) : IO Unit := do
  let ownName := s!"_{document.sum}.index.minted"
  let needed := (ownName :: needed).eraseDups.mergeSort
  let names := (← files.list folder).filter isCacheFile
  let mut current : List (String × Index) := []
  let mut isListed := false
  let mut hasOld := false
  for name in names do
    unless name.endsWith ".index.minted" do continue
    let index? := ((← files.read (folder ++ name)).bind String.fromUTF8?).bind Index.read?
    match index?.filter (·.isCurrent document.time) with
    | some index =>
      if name == ownName then isListed := (ownName :: index.files).eraseDups.mergeSort == needed
      else current := (name, index) :: current
    | none => if name != ownName then hasOld := true
  if isListed && !hasOld then return
  let kept := needed ++ current.flatMap fun (name, index) => name :: index.files
  for name in names do
    unless kept.contains name do files.remove (folder ++ name)
  unless isListed do
    files.write (folder ++ ownName) ({ time := document.time, files := needed : Index }.write document).toUTF8

end Pygments.Minted
