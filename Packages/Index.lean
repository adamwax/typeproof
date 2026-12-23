import Std.Data.HashMap
import Std.Data.HashSet
import Tex.Tree

/-!
# The packages of TeX Live

The repository of TeX Live has a file that lists every package, with its files and with the SHA-512 hash of its archive:

    name times
    relocated 1
    execute addMap utm.map
    containersize 286900
    containerchecksum 74488187fdda4db0...
    runfiles size=335
     RELOC/fonts/tfm/adobe/times/ptmr7t.tfm

An `Index` has what we need of that in one line for each package and each file. The lines are sorted, so that all lines
about one name can be found quickly:

    / 2026 https://mirrors.mit.edu/CTAN/systems/texlive/tlnet tex/ fonts/tfm/ ...
    /times 74488187fdda4db0... utm.map
    ptmr7t.tfm times fonts/tfm/adobe/times

The first line ends with the folders whose files are listed. The documentation of a package has an archive of its own, and is not
listed file by file:

    /times.doc 2b9c1f0a55e0c3d7...

A line that starts with `//` is for a package that a computer without TeX Live gets. It has the size of its archive:

    // latex 266880
-/

namespace Packages

/-- A package with its archive. -/
structure Package where
  name : String
  /-- The SHA-512 hash of the archive in hexadecimal digits. -/
  hash : String
  /-- The font maps that TeX Live turns on when it installs the package. -/
  maps : List String
deriving Repr, BEq, Inhabited

def Package.archive (package : Package) : String := s!"{package.name}.tar.xz"

/-- Where our programs look for files, the best place first. These are the search paths of `leantex` for LaTeX and those of
`leanbib`. -/
def places : List String :=
  Tex.Trees.parts true ++ ["bibtex/bst/", "bibtex/csf/", "bibtex/bib/"]

/-- The folders of a TeX tree with files that our programs can use. The metrics of fonts for other programs, for example, are
of no use to them. -/
private def useful : List String :=
  ["tex/", "fonts/tfm/", "fonts/vf/", "fonts/type1/", "fonts/truetype/", "fonts/opentype/", "fonts/enc/", "fonts/map/",
    "fonts/sfd/", "fonts/misc/xetex/", "fonts/source/", "metafont/", "bibtex/", "makeindex/", "dvips/"]

/-- What the lines of an index are about: the files in these folders, and the documentation of packages. -/
private def contents : List String := useful ++ [".doc"]

/-- The path that a file of a package has in a TeX tree, or `none` if it does not belong there. `path` is the one in the
database or the archive. -/
def pathInTree? (path : String) : Option String := do
  let path := ((path.dropPrefix? "RELOC/").orElse fun _ => path.dropPrefix? "texmf-dist/").map (·.copy) |>.getD path
  guard (useful.any (path.startsWith ·))
  guard ((path.splitOn "/").all fun part => !part.isEmpty && !part.startsWith "." && part.all fun (c : Char) => ' ' < c && c != '\\')
  return path

/-- Whether something can be the name of a package. It becomes part of a URL and of a command. -/
private def isPackageName (name : String) : Bool :=
  name.all (fun (c : Char) => c.isAlphanum || "+-._".contains c) && (name.take 1).any Char.isAlphanum

/-- What the database says about a package that others may need. -/
private structure Listed where
  needs : List String := []
  /-- The size of its archive in bytes. -/
  size : Nat := 0
  /-- Whether it has files that our programs can use. -/
  isUseful : Bool := false
deriving Inhabited

/-- Adds packages to those that were found, with everything that they need. -/
private partial def withNeeds (listed : Std.HashMap String Listed) (found : Std.HashSet String) :
    List String → Std.HashSet String
  | [] => found
  | name :: rest =>
    if found.contains name then withNeeds listed found rest
    else withNeeds listed (found.insert name) ((listed.getD name {}).needs ++ rest)

structure Index where
  /-- Its lines, in order. -/
  lines : Array String

namespace Index

/-- Turns the database into an index. `source` is the URL of the repository that it came from. -/
def ofDatabase (database source : String) : Index := Id.run do
  let mut lines : Array String := #[]
  let mut release := 0
  let mut name := ""
  let mut maps := ""
  let mut isList := false
  let mut listed : Std.HashMap String Listed := ∅
  let mut chosen := ["scheme-basic"]
  for line in database.split '\n' do
    if line.startsWith ' ' then
      if isList then
        let some path := pathInTree? ((line.drop 1).takeWhile (· != ' ')).copy | continue
        let parts := path.splitOn "/"
        lines := lines.push s!"{parts.getLastD ""} {name} {"/".intercalate parts.dropLast}"
        listed := listed.modify name ({ · with isUseful := true })
      continue
    let (key, rest) := (line.takeWhile (· != ' '), (line.dropWhile (· != ' ')).drop 1)
    isList := key == "runfiles" && !name.isEmpty
    if key == "name" then
      (name, maps) := (if isPackageName rest.copy then rest.copy else "", "")
      listed := listed.insert name {}
    else if key == "depend" then
      release := (rest.dropPrefix? "release/").bind (·.toNat?) |>.getD release
      listed := listed.modify name fun one => { one with needs := rest.copy :: one.needs }
    else if key == "containersize" then
      listed := listed.modify name ({ · with size := rest.toNat?.getD 0 })
    else if key == "execute" then
      if rest.startsWith "AddHyphen " then chosen := name :: chosen
      for command in ["addMap ", "addMixedMap "] do
        if let some map := rest.dropPrefix? command then maps := s!"{maps} {map.trimAscii}"
    else if key == "containerchecksum" && !name.isEmpty then lines := lines.push s!"/{name} {rest}{maps}"
    else if key == "doccontainerchecksum" && !name.isEmpty then lines := lines.push s!"/{name}.doc {rest}"
  for basic in withNeeds listed ∅ chosen do
    let { size, isUseful, .. } := listed.getD basic {}
    if isUseful then lines := lines.push s!"// {basic} {size}"
  return { lines := (lines.push (" ".intercalate (["/", toString release, source] ++ contents))).qsort (· < ·) }

/-- The first line that does not come before `text`, between two others. -/
private partial def search (index : Index) (text : String) (low high : Nat) : Nat :=
  if high ≤ low then low else
  let middle := (low + high) / 2
  if index.lines[middle]! < text then search index text (middle + 1) high else search index text low middle

/-- What the lines about a name say. -/
private def about (index : Index) (name : String) : List (List String) := Id.run do
  if name.contains ' ' then return []
  let start := s!"{name} "
  let mut found : List (List String) := []
  for line in index.lines[index.search start 0 index.lines.size:] do
    let some rest := line.dropPrefix? start | break
    found := rest.copy.splitOn " " :: found
  return found.reverse

/-- What the first line says. -/
private def heading (index : Index) : List String :=
  (index.about "/").headD []

/-- The year of the TeX Live that the packages are for. -/
def release (index : Index) : Nat :=
  (index.heading[0]?.bind (·.toNat?)).getD 0

/-- The URL of the repository that has these packages. -/
def source (index : Index) : String :=
  index.heading[1]?.getD ""

/-- Whether it lists everything that we can use. One that an earlier version of this program made may not. -/
def isComplete (index : Index) : Bool :=
  index.heading.drop 2 == contents

def package? (index : Index) (name : String) : Option Package := do
  let (hash :: maps) :: _ := index.about s!"/{name}" | none
  return { name, hash, maps }

/-- The documentation of a package, which has an archive like a package of its own. -/
def documentation? (index : Index) (name : String) : Option Package := index.package? s!"{name}.doc"

/-- What a computer without TeX Live gets of it, with the sizes of the archives in bytes. These are the packages of the basic
scheme that our programs can use, and the hyphenation patterns of all languages, which that scheme lacks. LaTeX cannot be built
without a file that TeX Live's list of languages names. -/
def basic (index : Index) : List (Package × Nat) :=
  (index.about "//").filterMap fun line => do
    let [name, size] := line | none
    return (← index.package? name, ← size.toNat?)

/-- Finds the package with a file, by the rules that our programs look for files in TeX trees with. The answer also has the
path of the file in the tree. -/
def find? (index : Index) (name : String) : Option (Package × String) := do
  let file := (name.splitOn "/").getLastD ""
  let candidates := (index.about file).filterMap fun line =>
    match line with
    | [package, folder] => some (package, folder)
    | _ => none
  let list := String.join (candidates.map fun (_, folder) => s!"./{folder}:\n{file}\n")
  let path ← (Tex.Trees.find #[.ofList "" places list.toUTF8] name)[0]?
  let (package, folder) ← candidates.find? fun (_, folder) => s!"/{folder}/{file}" == path
  return (← index.package? package, s!"{folder}/{file}")

end Index

end Packages
