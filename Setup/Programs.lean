import Net.Sandbox
import Store.Notes

/-!
# What has to be installed

A Mac has all that Typeproof needs. On Linux, a few programs can be missing, and Ubuntu 24.04 keeps bubblewrap from working until it is
told not to. A start finds out about that before it downloads anything, and says what to type on this system. If LaTeX is there, it goes
on without the programs for downloads, because not everybody may install some.
-/

namespace Setup

open Net.Sandbox (Tool)
open System (FilePath)

@[extern "geteuid"] private opaque userId : BaseIO UInt32

/-- The programs that install others: where they are, how people call them, and what the package with `xz` is called there. -/
private def installers : List (FilePath × String × String) := [
  ("/usr/bin/apt", "apt install", "xz-utils"),
  ("/usr/bin/dnf", "dnf install", "xz"),
  ("/usr/bin/zypper", "zypper install", "xz"),
  ("/usr/bin/pacman", "pacman -S", "xz")]

/-- Whether `apt` does not know any packages yet. In a new system, it first has to get the list of them. -/
private def knowsNoPackages : IO Bool := do
  let .ok lists ← (FilePath.readDir "/var/lib/apt/lists").toBaseIO | return false
  return !lists.any (·.fileName.contains "_Packages")

private def isInstalled (program : String) : IO Bool := do
  let path := (← IO.getEnv "PATH").getD "/usr/local/bin:/usr/bin:/bin"
  (System.SearchPath.parse path).anyM fun folder => (folder / program).pathExists

/-- Whether `curl` can tell that a server is the right one. Systems keep the certificates for that in different places. -/
private def hasCertificates : IO Bool :=
  let places : List FilePath := ["/etc/ssl/certs/ca-certificates.crt", "/etc/pki/tls/certs/ca-bundle.crt", "/etc/ssl/ca-bundle.pem"]
  places.anyM (·.pathExists)

/-- The packages that are missing for downloads, by the names that most systems have for them. -/
private def missingForDownloads : IO (List String) := do
  -- A Mac has all of them.
  if System.Platform.isOSX then return []
  let programs ← ["curl", "xz"].filterM fun program => return !(← isInstalled program)
  return programs ++ if ← hasCertificates then [] else ["ca-certificates"]

/-- What lets bubblewrap work on an Ubuntu that restricts what programs without a profile can do. Later ones than 24.04 bring it. -/
private def profile : String := "bwrap-userns-restrict"

private def isRestricted : IO Bool := do
  let setting ← (IO.FS.readFile "/proc/sys/kernel/apparmor_restrict_unprivileged_userns").toBaseIO
  return setting.toOption.any (·.startsWith "1")

/-- Runs the engine in the sandbox once, as compiling does. Returns what the engine says about its options, or else why the sandbox
does not work. -/
private def trySandbox (tool : Tool) (leantex : FilePath) : IO (Except String String) := do
  unless ← leantex.pathExists do return .ok ""
  IO.FS.withTempDir fun folder => do
    let access : Net.Sandbox.Access := {
      program := ← IO.FS.realPath leantex, readable := #[], writable := ← IO.FS.realPath folder }
    let { output, .. } ← Net.Sandbox.run tool access { seconds := 10 } #[]
    let said := (String.fromUTF8Lossy output).trimAscii.copy
    return if said.startsWith s!"{tool.path.fileName.getD ""}: " then .error said else .ok said

def listed : List String → String
  | [] => ""
  | [name] => name
  | [name, last] => s!"{name} and {last}"
  | name :: rest => s!"{name}, {listed rest}"

/-- What to type to install these programs, and to let bubblewrap work if it `isBlocked`. -/
private def commandsFor (missing : List String) (isBlocked : Bool) : IO (Option (List String)) := do
  let some (_, install, xz) ← installers.findM? (·.1.pathExists) | return none
  let sudo := if (← userId) == 0 then "" else "sudo "
  let update := if ← knowsNoPackages then s!"{sudo}apt update && " else ""
  let packages := missing.map (fun name => if name == "xz" then xz else name) ++ if isBlocked then ["apparmor-profiles"] else []
  return some <| s!"{update}{sudo}{install} {" ".intercalate packages}" :: if !isBlocked then [] else [
    s!"{sudo}cp /usr/share/apparmor/extra-profiles/{profile} /etc/apparmor.d/",
    s!"{sudo}apparmor_parser -r /etc/apparmor.d/{profile}"]

private def shown (commands : List String) : String := s!"\n\n{"\n".intercalate (commands.map ("    " ++ ·))}\n"

/-- Finds the sandbox of this system, and what the engine says in it about its options. If the sandbox does not work, or LaTeX has to be
downloaded and a program for that is missing, says what to do about it. -/
def findSandbox (leantex : FilePath) (downloads needsLatex : Bool) : IO (Except String (Tool × String)) := do
  let tool? ← Tool.find?
  let answer? ← tool?.mapM (trySandbox · leantex)
  let forDownloads ← if downloads then missingForDownloads else pure []
  if let (some tool, some (.ok said)) := (tool?, answer?) then
    if forDownloads.isEmpty then return .ok (tool, said)
    unless needsLatex do
      let commands? ← commandsFor forDownloads (isBlocked := false)
      Store.note s!"without {listed forDownloads}, documents have only the packages of TeX Live that this computer already has.\
        {commands?.elim "" fun commands => s!" To let them get others, type{shown commands}"}"
      return .ok (tool, said)
  let missing := (if tool?.isSome then [] else ["bubblewrap"]) ++ forDownloads
  let isBlocked ← match answer? with
    | some (.ok _) => pure false
    | some (.error _) => isRestricted
    | none => pure ((← isRestricted) && !(← ("/etc/apparmor.d" / profile : FilePath).pathExists))
  if let (some (.error said), false) := (answer?, isBlocked) then
    return .error s!"Typeproof cannot compile anything, because the sandbox does not work here. {said}"
  let reasons := (if missing.isEmpty then [] else [s!"Typeproof needs {listed missing}, which this computer does not have yet."]) ++
    if isBlocked then ["Ubuntu has to be told to let bubblewrap work."] else []
  let reasons := " ".intercalate reasons
  let some commands ← commandsFor missing isBlocked | return .error s!"{reasons} Install that, and start Typeproof again."
  return .error s!"{reasons} Type{shown commands}\nand start Typeproof again."

end Setup
