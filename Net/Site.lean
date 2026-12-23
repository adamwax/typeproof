import Collab.FileTree
import Net.Http
import Pdf.Deflate
import Store.Hex
import Store.Sha256

/-!
The files of the browser client. They are looked up on the disk for every request, so a new build of the
client needs no restart.

A page can stay open while the server is replaced. So it gets the name of the build that it belongs to,
and shows that when it connects.
-/

namespace Net

open Std.Http (Header Request)
open System (FilePath)

/-- A file as it was when it had this tag, compressed. -/
private structure Packed where
  tag : String
  /-- `none` if the file does not get smaller. -/
  bytes : Option ByteArray

/-- The browser client. -/
structure Site where
  private mk ::
  private folder : FilePath
  /-- Names the client as the server found it: a hash of all its files. -/
  build : String
  /-- Compressing takes a while, so what comes of it is kept. -/
  private packed : IO.Ref (Std.HashMap FilePath Packed)

namespace Site

def mediaType (name : String) : String :=
  match (FilePath.mk name).extension.map (·.toLower) with
  | some "html" => "text/html; charset=utf-8"
  | some "js" | some "mjs" => "text/javascript; charset=utf-8"
  | some "css" => "text/css; charset=utf-8"
  | some "json" | some "map" => "application/json"
  | some "wasm" => "application/wasm"
  | some "svg" => "image/svg+xml"
  | some "png" => "image/png"
  | some "jpg" | some "jpeg" => "image/jpeg"
  | some "gif" => "image/gif"
  | some "webp" => "image/webp"
  | some "ico" => "image/x-icon"
  | some "woff2" => "font/woff2"
  | some "pdf" => "application/pdf"
  | some "txt" => "text/plain; charset=utf-8"
  | _ => "application/octet-stream"

/--
The page runs only its own scripts and talks only to this server, so a script that someone manages to
put into a project cannot run or send anything away.
-/
private def policy : String :=
  "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'; " ++
    "style-src 'self' 'unsafe-inline'; img-src 'self' blob: data:; font-src 'self' blob: data:; " ++
    "worker-src 'self'; manifest-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"

private def notFound : Http.Response :=
  .text "There is nothing here.\n" .notFound

/-- The file in `folder` that a path names, or `none` if a part of it could lead anywhere else. -/
private def locate (folder : FilePath) (path : List String) : Option FilePath :=
  let path := if path.all (·.isEmpty) then ["index.html"] else path
  if path.all fun name => Collab.nameAllowed name && !name.startsWith "." && !name.contains '\\' then
    some (folder / System.mkFilePath path)
  else none

/-- A tag that changes whenever the file does, or `none` if there is no such file. -/
private def tagOf (site : Site) (file : FilePath) : BaseIO (Option String) := do
  let .ok { type := .file, byteSize, modified, .. } ← file.metadata.toBaseIO | return none
  return s!"{site.build}-{byteSize}-{modified.sec}-{modified.nsec}"

/-- Reads a file. The page has `{build}` in the place where the name of its build belongs. -/
private def read (site : Site) (file : FilePath) : IO ByteArray := do
  let content ← IO.FS.readBinFile file
  unless file.extension == some "html" do return content
  let some page := String.fromUTF8? content | return content
  return (page.replace "{build}" site.build).toUTF8

private def pack (site : Site) (file : FilePath) (tag : String) : IO (Option ByteArray) := do
  if let some known := (← site.packed.get)[file]? then
    if known.tag == tag then return known.bytes
  let content ← site.read file
  let bytes := some (Pdf.compress content) |>.filter (·.size < content.size)
  site.packed.modify (·.insert file { tag, bytes })
  return bytes

/-- A hash of the names of some files and of what is in them. -/
private def hashOf (folder : FilePath) (files : Array FilePath) : IO String := do
  let parts ← (files.qsort (·.toString < ·.toString)).mapM fun file => do
    let name := file.toString.drop folder.toString.length
    return Store.sha256 name.copy.toUTF8 ++ Store.sha256 (← IO.FS.readBinFile file)
  return ((Store.toHex (Store.sha256 (parts.foldl (· ++ ·) .empty))).take 16).copy

/-- Finds the client, and compresses its files, so that nobody has to wait for it later. -/
def openAt (folder : FilePath) : IO Site := do
  let files ← if ← folder.isDir then (← folder.walkDir).filterM fun file => return !(← file.isDir) else pure #[]
  let site : Site := { folder, build := ← hashOf folder files, packed := ← IO.mkRef ∅ }
  for file in files do
    if let some tag ← site.tagOf file then discard <| site.pack file tag
  return site

/-- The items of a list in a header, which may be spread over several headers of that name. -/
private def itemsOf (head : Request.Head) (name : Header.Name) : List String :=
  ((head.headers.getAll? name).getD #[]).toList.flatMap fun value =>
    (value.value.splitOn ",").map (·.trimAscii.copy)

/-- Whether a browser takes a body in the format of zlib. A weight of zero means that it does not. -/
private def acceptsDeflate (head : Request.Head) : Bool :=
  (itemsOf head (.mk "accept-encoding")).any fun item =>
    match (item.splitOn ";").map (·.trimAscii.copy.toLower) with
    | [name] => name == "deflate"
    | [name, weight] => name == "deflate" && weight.any fun c => c.isDigit && c != '0'
    | _ => false

/-- Answers a request for a file of the client. The browser asks again each time whether it changed. -/
def respond (site : Site) (head : Request.Head) (path : List String) : IO Http.Response := do
  let some file := locate site.folder path | return notFound
  let some tag ← site.tagOf file | return notFound
  let packed ← if acceptsDeflate head then site.pack file tag else pure none
  let tag := if packed.isSome then s!"\"{tag}-deflate\"" else s!"\"{tag}\""
  let mediaType := mediaType (file.fileName.getD "")
  let response : Http.Response ←
    if (itemsOf head .ifNoneMatch).contains tag then pure { status := .notModified }
    else match packed with
      | some bytes => pure (.withHeader (.ofBytes mediaType bytes) .contentEncoding "deflate")
      | none => pure (.ofBytes mediaType (← site.read file))
  return response
    |>.withHeader (.mk "etag") tag
    |>.withHeader (.mk "vary") "accept-encoding"
    |>.withHeader (.mk "cache-control") "no-cache"
    |>.withHeader (.mk "content-security-policy") policy
    |>.withHeader (.mk "referrer-policy") "no-referrer"

end Site

end Net
