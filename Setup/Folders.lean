/-!
# Where things are

The programs come in a folder with `bin` and `web` in it. An update puts another one in its place, so what people write and what is
downloaded is kept elsewhere. Only in a checkout, where Lake builds that folder, all of it is in the checkout.
-/

namespace Setup

open System (FilePath)

/-- The folder that the programs came in. It has `bin` and `web` in it. -/
def programFolder : IO FilePath := do
  IO.FS.realPath ((← IO.appPath).parent.getD "." / "..")

/-- The checkout that Lake has built this folder with programs in, if it is one of Lake's. -/
private def checkout? (programs : FilePath) : Option FilePath := do
  let lake ← programs.parent
  guard (programs.fileName == some "build" && lake.fileName == some ".lake")
  lake.parent

/-- Where Typeproof keeps what it did not come with. -/
structure Folders where
  /-- The accounts and the projects. Everything else can be downloaded or built again. -/
  data : FilePath
  /-- What was downloaded of TeX Live for a computer that has none. -/
  texLive : FilePath
  /-- The packages that documents needed and TeX Live lacks here. -/
  packages : FilePath
  dictionaries : FilePath
  /-- What LaTeX was built into. -/
  formats : FilePath

namespace Folders

def within (home : FilePath) : Folders where
  data := home / "data"
  texLive := home / "texlive"
  packages := home / "texmf"
  dictionaries := home / "dictionaries"
  formats := home / "formats"

/-- The folder that this system has for what programs keep for whoever starts them. -/
private def usualHome : IO FilePath := do
  if let some shared := (← IO.getEnv "XDG_DATA_HOME").filter (·.startsWith "/") then return FilePath.mk shared / "typeproof"
  let some home ← IO.getEnv "HOME"
    | throw <| .userError "there is no home folder to keep everything in. Name another folder with --home."
  let home : FilePath := home
  if System.Platform.isOSX then return home / "Library" / "Application Support" / "Typeproof"
  return home / ".local" / "share" / "typeproof"

/-- Where a Typeproof from a checkout keeps the accounts and projects, seen from the folder that it is started in. -/
private def checkoutData : FilePath := "typeproof-data"

/-- Where everything is if nobody says otherwise. -/
def usual : IO Folders := do
  let programs ← programFolder
  let some checkout := checkout? programs | return within (← usualHome)
  return { within checkout with data := checkoutData, formats := programs }

/-- The data of a Typeproof from a checkout, if there is some where this one is started, and this one has none of its own yet. -/
def dataFromCheckout? (folders : Folders) : IO (Option FilePath) := do
  return if (← checkoutData.pathExists) && !(← folders.data.pathExists) then checkoutData else none

end Folders

end Setup
