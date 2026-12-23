/-!
# What `minted` asks for

The package writes a file for each command that it runs. It has keys and values between quotation marks, and values with many
lines between three of them. The command `batch` gets a list of what the others would get.
-/

namespace Pygments.Minted

/-- Something to do, as keys and values. -/
abbrev Request := List (String × String)

namespace Request

def get (request : Request) (key : String) : String := (request.lookup key).getD ""

/-- The value of an option for a listing. -/
def option (request : Request) (name : String) : String := request.get s!"pyopt.{name}"

def isOn (request : Request) (name : String) : Bool := request.option name == "true"

/-- The number that an option has, or 0 if it has none. -/
def number (request : Request) (name : String) : Nat := (request.option name).toNat?.getD 0

/-- The files that the document needs, if the request is to delete the others. -/
def neededFiles (request : Request) : List String :=
  ((request.get "cachefiles").splitOn "\n").filterMap fun line =>
    ((line.dropPrefix? "\"").bind (·.dropSuffix? "\",")).map (·.copy)

end Request

/-! ## Reading -/

/-- Takes away the backslash before each quotation mark and before each other backslash. -/
private def unescape (text : String) : String :=
  let (text, _) := text.foldl (init := ("", false)) fun (text, isEscaped) c =>
    if c == '\\' && !isEscaped then (text, true) else (text.push c, false)
  text

private structure Reader where
  requests : Array Request := #[]
  /-- What has been read of the current request, the last value first. -/
  current? : Option Request := none
  /-- The key of the current value with many lines, and those that have been read. -/
  lines? : Option (String × String) := none

namespace Reader

/-- Adds a value, or starts one with many lines. -/
private def readValue (reader : Reader) (request : Request) (line : String) : Option Reader := do
  let line ← line.dropPrefix? "\""
  if let some key := line.dropSuffix? "\":" then return { reader with lines? := some (key.copy, "") }
  let line ← line.dropSuffix? "\","
  let key :: value := line.copy.splitOn "\": \"" | none
  return { reader with current? := some ((key, unescape ("\": \"".intercalate value)) :: request) }

private def readLine (reader : Reader) (line : String) : Option Reader :=
  match reader.current?, reader.lines? with
  | some request, some (key, lines) =>
    if line == "\"\"\"\\" then some reader
    else if line == "\"\"\"," then some { reader with current? := some ((key, unescape lines) :: request), lines? := none }
    else some { reader with lines? := some (key, lines ++ line ++ "\n") }
  | some request, none =>
    if line == "}" || line == "}," then some { reader with requests := reader.requests.push request.reverse, current? := none }
    else reader.readValue request line
  | none, _ =>
    if line == "{" then some { reader with current? := some [] }
    else if ["[", "]", ""].contains line then some reader
    else none

end Reader

/-- Reads the file for a command, unless something is wrong with it. -/
def readRequests? (text : String) : Option (Array Request) := do
  let lines := (((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n")
  let { requests, current?, .. } ← lines.foldlM Reader.readLine {}
  guard current?.isNone
  return requests

end Pygments.Minted
