import Biber.Hash

/-!
# Reference lists of earlier versions

A paper from arXiv brings its reference list, and often no database to make another one from. The package biblatex finds
nothing in a list for another version of it, though. This brings lists that were made since 2016 into the present format. What
has changed is what differs between the outputs of Biber 2.7 and 2.24.
-/

namespace Biber.Renewal

/-- The format that this writes, and `Biber.Output`, too. -/
def format : String := "3.3"

private def olderFormats : List String := ["2.8", "2.9", "3.0", "3.1", "3.2"]

private def versionLine (format : String) : String :=
  s!"% $ biblatex bbl format version {format} $"

/-- The present name of a list, such as `nty/global//global/global/global`. The third part is a prefix for its labels, and each
of the others is the name of a template. -/
private def renewName (name : String) (isOfEntries : Bool) : String :=
  match name.splitOn "/" with
  | sorting :: key :: label :: others =>
    let sorting := if isOfEntries || sorting.contains ':' then sorting else s!"{sorting}:{sorting}"
    let isHash := label.length == 32 && label.all fun (c : Char) => c.isDigit || c.isUpper
    let label := if label.isEmpty || isHash then label else (hash label).toUpper
    "/".intercalate (sorting :: key :: label :: others ++ List.replicate (3 - others.length) "global")
  | _ => name

private def renewLine (line : String) : String := Id.run do
  let command := (line.trimAsciiStart.takeWhile fun c => c != '{' && c != '[').copy
  match command, line.splitOn "}{" with
  | "\\endsortlist", _ => line.replace command "\\enddatalist"
  | "\\sortlist", _ | "\\datalist", _ =>
    match line.splitOn "]{" with
    | [kind, name] =>
      let name := renewName (name.dropEndWhile (· == '}')).copy (kind.endsWith "[entry")
      s!"{kind.replace command "\\datalist"}]\{{name}}"
    | _ => line
  | "\\entry", [key, type, options] =>
    let options := options.replace "dataonly" "skipbib=true,skipbiblist=true,skiplab=true"
    s!"{key}}\{{type}}\{{options}\{}"
  | "\\annotation", [scope, field, item, part, value] =>
    "}{".intercalate [scope, field, "default", item, part, "0", value]
  | "\\field", [name, value] =>
    -- This has been a list since 2017.
    if let some margin := name.dropSuffix? "\\field{origlanguage" then
      return s!"{margin}\\list\{origlanguage}\{1}\{%\n{margin}  \{{value}%\n{margin}}"
    -- There is a season for each kind of date, such as `eventseason`.
    let name := (name.dropSuffix? "season").elim name (·.copy ++ "yeardivision")
    let name := name.replace "\\field{extrayear" "\\field{extradatescope}{labelyear}\\field{extradate"
    s!"{name}}\{{value}"
  | "\\name", _ => line.replace "{uniquelist=" "{ul="
  | "", _ =>
    -- How much of a name tells it from others. The part that this is about was added in 2017.
    if line.contains "uniquepart=" then line.replace "{{uniquename=" "{{un="
    else ["0", "1", "2"].foldl (init := line) fun line level =>
      line.replace s!"\{\{uniquename={level}," s!"\{\{un={level},uniquepart={if level == "0" then "base" else "given"},"
  | _, _ => line

/-- Brings a reference list into the present format, unless it is not for biblatex, or in a format that this does not know. -/
def renew? (text : String) : Option String := do
  let first :: version :: rest := text.splitOn "\n" | none
  guard (first == "% $ biblatex auxiliary file $" && olderFormats.any (versionLine · == version))
  return "\n".intercalate (first :: versionLine format :: rest.map renewLine)

end Biber.Renewal
