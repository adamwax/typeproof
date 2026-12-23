import Pdf.Encoding
import Ps.Interpret

/-! The machine as a program finds it. -/

namespace Ps

/-- About how many steps a program does in a millisecond. -/
def workPerMillisecond : Nat := 10000

/-- How many steps a program may take, a minute's worth. -/
def mostWork : Nat := 60000 * workPerMillisecond

/-- The encoding that PostScript has for the languages of Western Europe. -/
def isoLatin1 : Array String :=
  Pdf.Encoding.winAnsi.mapIdx fun code name =>
    match code with
    | 39 => "quoteright"
    | 45 => "minus"
    | 96 => "quoteleft"
    | _ =>
      if 127 ≤ code && code < 160 then
        (#["dotlessi", "grave", "acute", "circumflex", "tilde", "macron", "breve", "dotaccent", "dieresis", "", "ring", "cedilla", "",
          "hungarumlaut", "ogonek", "caron"][code - 144]?).getD "" |> fun name => if code < 144 then "" else name
      else name

/-- What programs call to choose the paper, which is no business of a picture. -/
def paperNames : Array String := #["letter", "legal", "note", "a4", "a4small", "lettersmall", "ledger", "11x17"]
  ++ (List.range 11).toArray.flatMap fun size => #[s!"a{size}", s!"b{size}", s!"c{size}"]

def errorNames : Array String := #["configurationerror", "dictfull", "dictstackoverflow", "dictstackunderflow", "execstackoverflow",
  "handleerror", "interrupt", "invalidaccess", "invalidexit", "invalidfileaccess", "invalidfont", "invalidrestore", "ioerror",
  "limitcheck", "nocurrentpoint", "rangecheck", "stackoverflow", "stackunderflow", "syntaxerror", "timeout", "typecheck",
  "undefined", "undefinedfilename", "undefinedresource", "undefinedresult", "unmatchedmark", "unregistered", "VMerror"]

/-- What programs find in the categories of resources that say what an interpreter can do. -/
def abilities : List (String × List String) := [
  ("ColorSpaceFamily", ["DeviceGray", "DeviceRGB", "DeviceCMYK", "CIEBasedA", "CIEBasedABC", "CIEBasedDEF", "CIEBasedDEFG", "Indexed",
    "Pattern", "Separation", "DeviceN"]),
  ("Filter", readers.toList ++ ["ReusableStreamDecode"])]

/-- The same where they are known by numbers. -/
def types : List (String × List Nat) := [("FontType", [0, 1, 3, 9, 10, 11, 42]), ("FMapType", [2, 3, 4, 5, 6, 7, 8, 9]), ("FormType", [1]),
  ("ImageType", [1, 3, 4]), ("PatternType", [1, 2])]

def categoryNames : List String := ["Category", "CIDFont", "CMap", "ColorRendering", "ColorSpace", "ColorSpaceFamily", "Encoding",
  "Filter", "FMapType", "Font", "FontType", "Form", "FormType", "Generic", "ImageType", "Pattern", "PatternType", "ProcSet"]

/-- Runs something with global memory as the place for new things. -/
def inGlobal {α : Type} (action : M α) : M α := do
  modify fun s => s.withMemory fun m => { m with isGlobal := true }
  let result ← action
  modify fun s => s.withMemory fun m => { m with isGlobal := false }
  return result

/-- Makes the procedure set for character maps and the two maps that every program may expect, in which codes are CIDs. -/
def prepareCidInit : M Unit := do
  let block ← newDict
  let first := operators.size - cidInit.size
  for { name, .. } in cidInit, number in [first:operators.size] do storeEntry block name (.operator number)
  storeEntry (← newInstances (← categoryKey "ProcSet")) "CIDInit" (.dict block)
  let identity : CodeMap := {
    regions := #[(⟨#[0, 0]⟩, ⟨#[255, 255]⟩)]
    ranges := #[{ size := 2, first := 0, last := 0xffff, font := 0, target := .number 0 }] }
  modify fun s => s.withAround fun around => { around with codeMaps := #[identity] }
  let system ← newDict
  for (key, value) in [("Registry", ← newString "Adobe".toUTF8), ("Ordering", ← newString "Identity".toUTF8), ("Supplement", .int 0)] do
    storeEntry system key value
  for (name, mode) in [("Identity-H", 0), ("Identity-V", 1)] do
    let map ← newDict
    for (key, value) in [("CMapName", Value.name (← intern name) false), ("CMapType", .int 1), ("WMode", .int mode),
        ("CIDSystemInfo", .dict system), ("CodeMap", .int 0)] do
      storeEntry map key value
    storeEntry (← newInstances (← categoryKey "CMap")) name (.dict map)

/-- Fills the categories of resources, which leaves `systemdict` with those for fonts under names of their own. -/
def prepareResources : M Unit := do
  let system := Machine.systemDict
  storeEntry system " local" (.dict (← newDict))
  storeEntry system "FontDirectory" (.dict (← newInstances (← categoryKey "Font")))
  storeEntry system "StandardEncoding" (← newArray (← newNames Pdf.Encoding.standard))
  storeEntry system "ISOLatin1Encoding" (← newArray (← newNames isoLatin1))
  inGlobal do
    storeEntry system " global" (.dict (← newDict))
    let fonts ← newInstances (← categoryKey "Font")
    for name in ["SharedFontDirectory", "GlobalFontDirectory"] do storeEntry system name (.dict fonts)
    for name in ["StandardEncoding", "ISOLatin1Encoding"] do
      storeEntry (← newInstances (← categoryKey "Encoding")) name ((← entry? system name).getD .null)
    storeEntry (← newInstances (← categoryKey "ColorRendering")) "DefaultColorRendering" (.dict (← newDict))
    for (category, names) in abilities do
      let block ← newInstances (← categoryKey category)
      for name in names do storeEntry block name (.name (← intern name) false)
    for (category, numbers) in types do
      let block ← newInstances (← categoryKey category)
      for number in numbers do store block (Value.intKey number) (.int number)
    prepareCidInit
    let block ← newInstances (← categoryKey "Category")
    for name in categoryNames do storeEntry block name (.dict (← newDict))

/-- Fills `systemdict` and puts the first dictionaries on the stack. `work` is how many steps the program may take. -/
def prepare (work : Nat) : M Unit := do
  modify fun s => { s with work, files := #[{}] }
  for block in [0:5] do if block == Machine.globalDict then discard (inGlobal newDict) else discard newDict
  let system := Machine.systemDict
  for name in operatorNames, number in [0:operators.size - cidInit.size] do storeEntry system name (.operator number)
  for (name, block) in [("systemdict", system), ("globaldict", Machine.globalDict), ("shareddict", Machine.globalDict),
      ("userdict", Machine.userDict), ("errordict", Machine.errorDict), ("$error", Machine.dollarError)] do
    storeEntry system name (.dict block)
  let version ← newString "3010".toUTF8
  /- Packages look for Ghostscript in here to find out what an interpreter can do. -/
  let product ← newString "Typeproof, which works like Ghostscript".toUTF8
  let status ← newDict
  for (name, value) in [("statusdict", Value.dict status), ("languagelevel", .int 3), ("version", version), ("product", product),
      ("revision", .int 1000), ("serialnumber", .int 0)] do
    storeEntry system name value
  for (name, value) in [("processcolors", Value.int 4), ("product", product), ("revision", .int 1), ("jobname", .null),
      ("manualfeed", .bool false), ("waittimeout", .int 0)] do
    storeEntry status name value
  prepareResources
  for name in paperNames do storeEntry Machine.userDict name (.array {} true)
  storeEntry Machine.userDict "#copies" (.int 1)
  storeEntry Machine.userDict "=string" (← newString (Pdf.zeros 128))
  storeEntry (← keptDict " internaldict") "superexec" ((← entry? system "exec").getD .null)
  let settle := (← entry? system settleName).getD .null
  for name in errorNames do
    storeEntry Machine.errorDict name (← newArray #[.name (← intern name) false, settle] true)
  storeEntry Machine.errorDict "handleerror" (.array {} true)
  storeEntry Machine.dollarError "newerror" (.bool false)
  updateScopes fun _ => #[system, Machine.globalDict, Machine.userDict]

/-- How the run of a program ended. -/
inductive Outcome where
  | finished
  | refused (reason : String)
  /-- It has to start again once somebody has looked for something outside. -/
  | wants (need : Need)

/-- Runs what a program consists of, and says how that ended. -/
def runProgram (program : ByteArray) : M Outcome := do
  modify ({ · with running := #[] })
  let run : M Unit := do runFile 0 (← newFile { data := program })
  let outcome ← fun s =>
    match run s with
    | .ok _ s => .ok none s
    | .error signal s => .ok (some signal) s
  match outcome with
  | none | some .quit => return .finished
  | some (.wants need) => return .wants need
  | some (.refuse reason) => return .refused reason
  | some (.error name) => return .refused s!"an error called {name}"
  | some .exit => return .refused "an exit outside of a loop"
  | some .stop =>
    match (← get).around.complaint with
    | some (name, command) => return .refused s!"an error called {name} in {command}"
    | none => return .refused "a stop"

/-- The page of a program that does not say where its picture is. -/
def usualBox : Pdf.Rectangle := { left := 0, low := 0, right := 612, high := 792 }

/-- A machine with an empty page on which a rectangle is to be seen. -/
def newMachine (box : Pdf.Rectangle) (supplies : Supplies) (isInDocument : Bool) : Machine :=
  let base : Pdf.Matrix := .translate (-box.left) (-box.low) * .scale pageUnit pageUnit
  let page : Page := {
    area := { left := 0, low := 0, right := box.width * pageUnit, high := box.height * pageUnit }, base, graphics := { matrix := base }
    canvas := { places := 2, unit := pageUnit }, isInDocument }
  { page, around := { supplies } }

/-- Runs a program whose picture lies in a rectangle. -/
def runOn (program : ByteArray) (box : Pdf.Rectangle) (supplies : Supplies) (work : Nat := mostWork) (isInDocument : Bool := false) :
    Outcome × Machine :=
  let run : M Outcome := do
    prepare work
    runProgram program
  match run.run (newMachine box supplies isInDocument) with
  | .ok outcome s => (outcome, s)
  | .error _ s => (.refused "it cannot be run", s)

end Ps
