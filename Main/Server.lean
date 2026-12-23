import Net
import Setup.Latex
import Setup.Programs
import Setup.ResetPassword
import Setup.Version
import Tex.Live

open Net
open System (FilePath)

private structure Options where
  /-- Where everything is kept that has no option of its own here. -/
  home : Option FilePath := none
  data : Option FilePath := none
  address : Std.Net.IPAddr := .v4 (.ofParts 127 0 0 1)
  port : UInt16 := 8080
  names : List String := []
  client : Option FilePath := none
  leantex : Option FilePath := none
  leanbib : Option FilePath := none
  leanbiber : Option FilePath := none
  leanindex : Option FilePath := none
  texmf : Array FilePath := #[]
  format : Option FilePath := none
  xelatexFormat : Option FilePath := none
  packages : Option FilePath := none
  repository : String := Packages.ctan
  dictionaries : Option FilePath := none
  downloads : Bool := true
  limits : Sandbox.Limits := {}
  /-- How much memory the engines may take that stay after a compile, in megabytes. -/
  engineMemory : Option Nat := none
  logsPages : Bool := false

private def help : String := "\
Typeproof: write LaTeX together in the browser

  --home FOLDER     where everything is kept that people write and that is downloaded
                    (~/.local/share/typeproof, or on a Mac ~/Library/Application Support/Typeproof)
  --data FOLDER     where accounts and projects are kept (data, in that folder)
  --port NUMBER     the port to listen on (8080)
  --address IP      the address to listen on (127.0.0.1, which only this computer can reach)
  --name HOST       another name that people reach this server by, such as latex.example.org
  --client FOLDER   the browser client (web, beside the folder of this program)
  --leantex FILE    the TeX engine (leantex, beside this program)
  --leanbib FILE    BibTeX (leanbib, beside this program)
  --leanbiber FILE  Biber (leanbiber, beside this program)
  --leanindex FILE  makeindex (leanindex, beside this program)
  --texmf FOLDER    a TeX Live installation (the one that is found on this computer)
                    Give this again for another one to look in after it.
  --format FILE     a format that LaTeX was built into (one that is built at the first start)
  --xelatex-format FILE
                    the same for documents that need XeLaTeX
  --packages FOLDER where packages go that a document needs and TeX Live lacks here (texmf, in the first folder)
  --repository URL  where they and LaTeX come from (CTAN, which chooses a mirror near by)
  --dictionaries FOLDER
                    where dictionaries go when someone first writes in a language (dictionaries, in the first folder)
                    You can put your own there, such as fi_FI.aff and fi_FI.dic, in Hunspell's format.
  --no-downloads    do not download LaTeX, packages and dictionaries
  --time-limit SECONDS
                    how long a document may take to compile, without the time for downloads (240)
  --engine-memory MB
                    how much memory TeX engines may keep to show at once what someone types
                    (a third of what this computer has). A paper needs about 200 MB.
  --log-pages       write to the standard error what becomes of each page while someone types
  --version         say which version this is

typeproof reset-password [--home FOLDER] NAME makes up a new password for someone who has forgotten theirs, signs them out everywhere, and
takes back their passwords for Git. It does not matter whether Typeproof is running.

It can be stopped at any time. An edit is on the disk before anyone sees that it was accepted."

private def parse (options : Options) : List String → Except String Options
  | [] => return options
  | "--home" :: path :: rest => parse { options with home := some path } rest
  | "--data" :: path :: rest => parse { options with data := path } rest
  | "--port" :: port :: rest => do
    let some port := port.toNat? | throw s!"{port} is not a port."
    if 65535 < port then throw s!"{port} is not a port."
    parse { options with port := port.toUInt16 } rest
  | "--address" :: address :: rest => do
    let address ← match Std.Net.IPv4Addr.ofString address, Std.Net.IPv6Addr.ofString address with
      | some address, _ => pure (.v4 address)
      | none, some address => pure (.v6 address)
      | none, none => throw s!"{address} is not an IP address."
    parse { options with address } rest
  | "--name" :: name :: rest => parse { options with names := name.toLower :: options.names } rest
  | "--client" :: path :: rest => parse { options with client := path } rest
  | "--leantex" :: path :: rest => parse { options with leantex := path } rest
  | "--leanbib" :: path :: rest => parse { options with leanbib := path } rest
  | "--leanbiber" :: path :: rest => parse { options with leanbiber := path } rest
  | "--leanindex" :: path :: rest => parse { options with leanindex := path } rest
  | "--texmf" :: path :: rest => parse { options with texmf := options.texmf.push path } rest
  | "--format" :: path :: rest => parse { options with format := path } rest
  | "--xelatex-format" :: path :: rest => parse { options with xelatexFormat := path } rest
  | "--packages" :: path :: rest => parse { options with packages := path } rest
  | "--repository" :: url :: rest => parse { options with repository := url } rest
  | "--dictionaries" :: path :: rest => parse { options with dictionaries := path } rest
  | "--no-downloads" :: rest => parse { options with downloads := false } rest
  | "--time-limit" :: seconds :: rest => do
    let some limit := seconds.toNat?.filter (0 < ·) | throw s!"{seconds} is not a number of seconds."
    parse { options with limits := { options.limits with seconds := limit } } rest
  | "--engine-memory" :: size :: rest => do
    let some size := size.toNat? | throw s!"{size} is not a number of megabytes."
    parse { options with engineMemory := some size } rest
  | "--log-pages" :: rest => parse { options with logsPages := true } rest
  | option :: _ => throw s!"{option} is not an option, or something is missing after it."

private def Options.folders (options : Options) : IO Setup.Folders := do
  let usual ← options.home.elim Setup.Folders.usual (return .within ·)
  return { usual with
    data := options.data.getD usual.data
    packages := options.packages.getD usual.packages
    dictionaries := options.dictionaries.getD usual.dictionaries }

/-- How many bytes of memory there are for this server. -/
private def memory : IO Nat := do
  let all := (← Std.Internal.UV.System.totalMemory).toNat
  let allowed := (← Std.Internal.UV.System.constrainedMemory).toNat
  return if allowed == 0 then all else min all allowed

/-- Builds LaTeX into the formats that are missing or were built from something else. Nobody has to wait for XeLaTeX who does not need it,
so that is only there when the task ends. -/
private def buildLatex (compiler : Compiler) (progress : Setup.Progress) : IO Compiler := do
  let { leantex, texmf, .. } := compiler
  let build (engine : Latex.Engine) (format : FilePath) : IO Unit := do
    try Setup.buildFormat leantex texmf engine format
    catch error => Store.note s!"{engine.title} could not be built from TeX Live. {error}"
  unless ← Setup.isBuilt leantex texmf compiler.format do
    progress.during "Preparing LaTeX" (build .pdflatex compiler.format)
  if ← Setup.isBuilt leantex texmf compiler.xelatexFormat then return compiler
  let building ← IO.asTask (prio := .dedicated) (build .xelatex compiler.xelatexFormat)
  return { compiler with xelatexIsBuilt := building.map fun _ => () }

/-- Gets everything ready for compiling, and says what is missing. `programs` has `bin` in it, and `texLive` is what this computer has of
TeX Live so far. `said` is what the engine says about its options. -/
private def makeCompiler (options : Options) (programs : FilePath) (folders : Setup.Folders) (sandbox : Sandbox.Tool) (said : String)
    (leantex : FilePath) (texLive : Array FilePath) : IO Compiler := do
  let program (named : Option FilePath) (name title : String) : IO FilePath := do
    let path := named.getD (programs / "bin" / name)
    unless ← path.pathExists do Store.note s!"there is no {title} in {path}. `lake build {name}` builds it."
    return path
  let leantex ← program leantex "leantex" "TeX engine"
  let leanbib ← program options.leanbib "leanbib" "BibTeX"
  let leanbiber ← program options.leanbiber "leanbiber" "Biber"
  let leanindex ← program options.leanindex "leanindex" "makeindex"
  let engineMemory ← options.engineMemory.elim (return (← memory) / 3) fun size => return size * 1024 * 1024
  -- An engine from before that was possible does not stay.
  let engines ← if said.contains "--stay" then some <$> Engines.new engineMemory else pure none
  let progress ← Setup.Progress.new
  let mut texLive := texLive
  if texLive.isEmpty && options.downloads then
    try Setup.downloadLatex folders options.repository progress
    catch error =>
      progress.finish
      Store.note s!"LaTeX could not be downloaded, so nothing can be compiled. The next start tries it again. {error}"
    texLive ← Tex.findTexLive (return folders.texLive)
  else if texLive.isEmpty then Store.note "there is no LaTeX here, so nothing can be compiled. Without --no-downloads, it is downloaded."
  for tree in texLive do
    unless ← tree.isDir do Store.note s!"there is no folder {tree}."
  let own := folders.packages
  let texmf := texLive.push own
  let packages ← if !options.downloads then pure none else
    try some <$> Packages.Installer.openAt own options.repository (← texLive.findSomeM? Tex.releaseOf)
    catch error => Store.note s!"packages cannot be installed in {own}: {error}"; pure none
  unless texLive.isEmpty || packages.isSome || (← texmf.anyM Tex.hasOutlines) do
    Store.note "the fonts for bullet lists and the T1 encoding are missing. They are in TeX Live's package cm-super."
  let { limits, logsPages, .. } := options
  let compiler : Compiler := {
    sandbox, leantex, leanbib, leanbiber, leanindex, texmf := texLive, packages, engines, limits, logsPages
    format := options.format.getD (folders.formats / "latex.fmt")
    xelatexFormat := options.xelatexFormat.getD (folders.formats / "xelatex.fmt") }
  if texLive.isEmpty || options.format.isSome then return { compiler with texmf }
  let compiler ← buildLatex compiler progress
  progress.finish
  if let some packages := packages then discard <| IO.asTask (prio := .dedicated) (Setup.provideOutlines packages texmf)
  return { compiler with texmf }

/-- Whether an address says which network it is in. One that begins with `fe80` does not. -/
private def isClear : Std.Net.IPAddr → Bool
  | .v4 _ => true
  | .v6 address => address.segments[0] &&& 0xffc0 != 0xfe80

/-- An address that leads others in the same network to this computer, if it is in one. A UDP socket that is connected to something
outside sends nothing, and still has the address that leads there. What it is connected to here belongs to no computer. A network without
a way out also has an address. -/
private def ownAddress? (hasV6 : Bool) : IO (Option Std.Net.IPAddr) := do
  let outside : List Std.Net.SocketAddress := [.v4 { addr := .ofParts 192 0 2 1, port := 9 }, .v6 { addr := .ofParts 0x2001 0xdb8 0 0 0 0 0 1, port := 9 }]
  let connected ← outside.filterMapM fun address => do
    try
      let socket ← Std.Async.UDP.Socket.mk
      socket.connect address
      return some (← socket.getSockName).ipAddr
    catch _ => return none
  let others := (← Std.Net.interfaceAddresses).filter (!·.isLoopback) |>.map (·.address)
  return (connected ++ others.toList).find? fun address => isClear address && (hasV6 || address.family == .ipv4)

private def serve (options : Options) : IO UInt32 := do
  Store.Disk.allowManyFiles
  let programs ← Setup.programFolder
  let folders ← options.folders
  let quoted (path : FilePath) : String := if path.toString.contains ' ' then s!"\"{path}\"" else path.toString
  if let some other ← if options.data.isNone then folders.dataFromCheckout? else pure none then
    let home := folders.data.parent.getD "."
    IO.eprintln s!"The folder {other} here has the accounts and projects of a Typeproof that was built from its source. \
      To take them along, type\n\n    mkdir -p {quoted home} && mv {other} {quoted folders.data}\n\nand start Typeproof again. \
      With --data {other} it uses them where they are. To begin without them, start it in another folder."
    return 1
  let leantex := options.leantex.getD (programs / "bin" / "leantex")
  let texLive ← if options.texmf.isEmpty then Tex.findTexLive (return folders.texLive) else pure options.texmf
  let (sandbox, said) ← match ← Setup.findSandbox leantex options.downloads (needsLatex := texLive.isEmpty) with
    | .ok found => pure found
    | .error problem => IO.eprintln problem; return 1
  unless ← folders.data.pathExists do
    IO.FS.createDirAll folders.data
    -- Others who use this computer have no business in there.
    IO.setAccessRights folders.data { user := { read := true, write := true, execution := true } }
  let data ← IO.FS.realPath folders.data
  let some lock ← Store.Disk.lock? data
    | Store.note s!"another server is using {data}."
      return 1
  let client := options.client.getD (programs / "web")
  unless ← (client / "index.html").pathExists do
    Store.note s!"there is no browser client in {client}. `lake exe build-web` builds it."
  let address : Std.Net.SocketAddress := match options.address with
    | .v4 addr => .v4 { addr, port := options.port }
    | .v6 addr => .v6 { addr, port := options.port }
  let server ← try Http.listen address catch
    | .resourceBusy .. =>
      Store.note s!"port {options.port} is in use. Choose another one with --port."
      return 1
    | .permissionDenied .. =>
      Store.note s!"only an administrator can use port {options.port} here. Choose another one with --port."
      return 1
    | .unsupportedOperation .. =>
      let own := (← Std.Net.interfaceAddresses).map (·.address) |>.filter isClear
      Store.note s!"{options.address} is not an address of this computer. It has {Setup.listed (own.map toString).toList}."
      return 1
    | error => throw error
  let compiler ← makeCompiler options programs folders sandbox said leantex texLive
  let cores := (← Std.Async.System.getCPUInfo).size
  let dictionaries : Packages.Dictionaries := { folder := folders.dictionaries, downloads := options.downloads }
  let app ← App.openAt data client options.names compiler dictionaries (max 1 (cores / 2))
  let port := (← server.getSockName).port
  let isForAll := options.address == .v4 (.ofParts 0 0 0 0) || options.address == .v6 (.ofParts 0 0 0 0 0 0 0 0)
  let own? ← if isForAll then ownAddress? (options.address.family == .ipv6) else pure (some options.address)
  let host := match own? with
    | some (.v4 addr) => toString addr
    | some (.v6 addr) => s!"[{addr}]"
    | none => "127.0.0.1"
  Store.say s!"Typeproof is running at http://{host}:{port}\n"
  if own?.isNone then Store.say "Nobody else can reach it at the moment, because this computer is in no network.\n"
  Store.say s!"Accounts and projects are in {data}\n"
  (Http.serve server app.handler (← IO.mkRef false)).block
  lock.unlock
  return 0

/-- Gives someone a new password. The options come before the name. -/
private def resetPassword (options : Options) (name : String) : IO UInt32 := do
  match ← (Setup.resetPassword (← options.folders).data name).run with
  | .ok password =>
    IO.println s!"The new password of {name} is {password}. They have been signed out everywhere."
    return 0
  | .error reason =>
    IO.eprintln reason
    return 1

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" then
    IO.println help
    return 0
  if args.contains "--version" then
    IO.println s!"Typeproof {Setup.version}"
    return 0
  let (args, act) := match args, args.tail.getLast? with
    | "reset-password" :: rest, some name => (rest.dropLast, (resetPassword · name))
    | _, _ => (args, serve)
  match parse {} args with
  | .ok options => act options
  | .error problem =>
    Store.note s!"{problem}\n\n{help}"
    return 2
