import Packages.Installer
import Setup.Version
import Store.Hex
import Store.Sha256
import Wasm.Version

/-!
`lake exe release` packs Typeproof for people who do not build it: the programs for the system that this runs on, the client for the
browser, and the terms of everything in them. The file goes to `.lake/build/release`, with what else belongs on the page with the downloads:
the source of GMP, and in `page.md` what the page says. If a tag is named, such as `v0.1.0`, it has to be the one for this version.
-/

open System (FilePath)

def build : FilePath := ".lake" / "build"

/-- Where all of it goes. -/
def output : FilePath := build / "release"

def programs : List String := ["typeproof", "leantex", "leanbib", "leanbiber", "leanindex"]

/-- The version of GMP that Lean links into the programs. -/
def gmpVersion : String := "6.3.0"

/-- Runs a program that says nothing if all is well. -/
def run (program : String) (arguments : Array String) : IO Unit := do
  let { exitCode, stderr, .. } ← IO.Process.output { cmd := program, args := arguments }
  unless exitCode == 0 do throw <| .userError s!"`{program}` failed. {stderr}"

/-- What the file for this system is called after, such as `linux-x86_64`. -/
def systemName : IO String := do
  let processor := (← IO.Process.run { cmd := "uname", args := #["-m"] }).trimAscii.copy
  let processor := if processor == "aarch64" then "arm64" else processor
  return s!"{if System.Platform.isOSX then "mac" else "linux"}-{processor}"

/-- Makes sure that the texts are about this version, and about the versions of Lean and Emscripten that everything is built with. Others
can link other libraries into the programs, with terms of their own. -/
def checkVersions (tag? : Option String) : IO Unit := do
  let expect (file : FilePath) (words : String) (line? : Array String → Option String) : IO Unit := do
    unless (line? (← IO.FS.lines file)).any (·.contains words) do throw <| .userError s!"{file} does not say `{words}`."
  expect "lakefile.toml" s!"version = \"{Setup.version}\"" (·.find? (·.startsWith "version = "))
  expect ("Main" / "COPYING") s!"Lean {Lean.versionString} " (·[0]?)
  expect ("Main" / "COPYING") s!"GMP {gmpVersion} " (·.find? (·.startsWith "GMP "))
  expect ("Wasm" / "COPYING") s!"Emscripten {Wasm.emscriptenVersion} " (·[0]?)
  for page in ["README.md", "docs/server.md"] do
    let text ← IO.FS.readFile page
    let links := (text.splitOn "/releases/download/v").drop 1
    let names := (text.splitOn "typeproof-").drop 1 |>.filter (·.startsWith Char.isDigit)
    if links.isEmpty || !(links ++ names).all (·.startsWith Setup.version) then
      throw <| .userError s!"{page} is about another version than {Setup.version}."
  if let some tag := tag? then
    unless tag == s!"v{Setup.version}" do throw <| .userError s!"This is version {Setup.version}, and not {tag}."

/-- What the LGPL asks to say wherever someone gets the programs. -/
def terms : String := s!"\
Typeproof is under the Apache License 2.0. The programs also contain GMP {gmpVersion}.
GMP and its use are covered by the GNU Lesser General Public License, version 3.
Its source is `gmp-{gmpVersion}.tar.xz` on the page with the downloads. `licences.txt`
has the terms of all parts, and says how to build Typeproof with another GMP."

def readme : String := s!"\
Typeproof {Setup.version}

Typeproof is an editor for writing LaTeX together in the browser. Start it in a
terminal with

    ./typeproof

and open the address that it prints. The first start gets LaTeX ready, which
takes about a minute. If something has to be installed for that on Linux, it
says what to type. Stop it with Ctrl+C at any time.

Accounts and projects are not in this folder, but in ~/.local/share/typeproof,
or on a Mac in ~/Library/Application Support/Typeproof. To update Typeproof,
put the folder of a newer version in the place of this one.

`./typeproof --help` lists the options.

{terms}
"

/-- What the page with the downloads says: how to start Typeproof, in the words of our README, and the terms. On GitHub, each line of it
stays a line. -/
def page : IO String := do
  let lines := (← IO.FS.lines "README.md").toList
  let start := ((lines.dropWhile (· != "## Start it")).drop 1).takeWhile (!·.startsWith "##")
  return s!"{"\n".intercalate start}
`SHA256SUMS` has the checksums of these files.

{terms.replace "\n" " "}

The programs for Linux on arm64 also contain the start code of glibc 2.27, under the GNU Lesser General Public License, version 2.1 or later. \
Its source: https://ftp.gnu.org/gnu/glibc/glibc-2.27.tar.xz
"

/-- Downloads the source of GMP, unless it is there. -/
def provideGmp : IO Unit := do
  let name := s!"gmp-{gmpVersion}.tar.xz"
  let isRight : IO Bool := do
    unless ← (output / name).pathExists do return false
    return Store.toHex (Store.sha256 (← IO.FS.readBinFile (output / name))) ==
      "a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898"
  unless ← isRight do
    discard <| Packages.Installer.download s!"https://ftp.gnu.org/gnu/gmp/{name}" (output / name)
    unless ← isRight do throw <| .userError s!"What came from ftp.gnu.org is not the {name} that belongs to this version."

/-- Copies a program without the names that only debuggers need. A Mac runs no program whose signature does not fit, so it gets a new one. -/
def copyProgram (name : String) (folder : FilePath) : IO Unit := do
  let program := (folder / name).toString
  run "strip" (#[(build / "bin" / name).toString, "-o", program] ++ if System.Platform.isOSX then #["-S", "-x"] else #[])
  if System.Platform.isOSX then run "codesign" #["--force", "--sign", "-", program]

/-- Fills a new folder with everything that people get. -/
def fill (folder : FilePath) : IO Unit := do
  if ← folder.pathExists then IO.FS.removeDirAll folder
  IO.FS.createDirAll (folder / "bin")
  for name in programs do copyProgram name (folder / "bin")
  run "ln" #["-s", "bin/typeproof", (folder / "typeproof").toString]
  run "cp" #["-R", (build / "web").toString, (folder / "web").toString]
  for file in ["LICENSE", "NOTICE", (build / "web" / "licences.txt").toString] do run "cp" #[file, folder.toString]
  IO.FS.writeFile (folder / "README") readme

/-- Packs a folder into a file beside it. Nobody learns from it who packed it, or when: the same commit gives the same file. For that,
everything in it is as old as the commit, and the names are in order. -/
def pack (folder : FilePath) : IO FilePath := do
  let file := folder.addExtension "tar.gz"
  let paths := (#[folder] ++ (← folder.walkDir)).map (·.toString) |>.qsortOrd
  let time ← IO.Process.run { cmd := "git", args := #["log", "-1", "--format=%cd", "--date=format-local:%Y%m%d%H%M.%S"] }
  run "touch" (#["-h", "-t", time.trimAscii.copy] ++ paths)
  let same := if System.Platform.isOSX then
      #["--uid", "0", "--gid", "0", "--no-mac-metadata", "--no-xattrs", "--options", "gzip:!timestamp"]
    else #["--owner", "0", "--group", "0"]
  let names := paths.map fun path => (path.drop (output.toString.length + 1)).copy
  run "tar" (same ++ #["--numeric-owner", "--no-recursion", "-C", output.toString, "-czf", file.toString] ++ names)
  return file

def main (arguments : List String) : IO UInt32 := do
  if 1 < arguments.length then
    IO.eprintln "Usage: lake exe release [TAG]"
    return 2
  checkVersions arguments.head?
  let client ← IO.Process.spawn { cmd := (build / "bin" / "build-web").toString }
  unless (← client.wait) == 0 do return 1
  let folder := output / s!"typeproof-{Setup.version}-{← systemName}"
  fill folder
  let file ← pack folder
  provideGmp
  IO.FS.writeFile (output / "page.md") (← page)
  IO.println s!"{Store.toHex (Store.sha256 (← IO.FS.readBinFile file))}  {file}"
  return 0
