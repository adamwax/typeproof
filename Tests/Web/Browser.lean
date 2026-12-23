import Std.Data.HashMap
import Web.Command

open Web

namespace WebTests

/-- What a real browser would hold for one node. Settings are kept as readable text. -/
structure Element where
  tag : String := ""
  text : String := ""
  settings : List (String × String) := []
  listeners : List EventKind := []
  children : Array NodeId := #[]
  parent : Option NodeId := none
deriving Inhabited

/-- How the browser's storage keeps up with the page. -/
inductive Disk where
  | fast
  /-- Everything takes until `Session.turn`. -/
  | slow
  /-- There is no room for anything. -/
  | full
deriving BEq

/-- A browser that only follows commands, and records the ones that make no sense. -/
structure Browser where
  nodes : Std.HashMap NodeId Element := .ofList [
    (NodeId.window, { tag := "window" }), (NodeId.head, { tag := "head" }), (NodeId.body, { tag := "body" })]
  focused : Option NodeId := none
  selection : Nat × Nat := (0, 0)
  clipboard : Option String := none
  sent : Array ByteArray := #[]
  /-- What this page keeps in the browser's storage. -/
  stored : List (String × ByteArray) := []
  disk : Disk := .fast
  /-- What the storage has still to do, the next thing first. Without data it takes something out. -/
  writing : List (WriteId × String × Option ByteArray) := []
  /-- What there was no room for. -/
  dropped : List String := []
  /-- The settings that pages in this browser start with. -/
  kept : Option String := none
  /-- The notes that it remembers for all pages, each with its name, the last one first. -/
  remembered : List (String × ByteArray) := []
  /-- The one of them that this window still has when it is loaded again. -/
  own : Option (String × ByteArray) := none
  /-- What the next page gets, if the browser was asked to load the page again. -/
  note : Option ByteArray := none
  /-- The timers that are running. -/
  timers : List TimerId := []
  /-- How long each of them takes, and those that ran before. -/
  pauses : List (TimerId × Nat) := []
  scrolls : Array (NodeId × Float) := #[]
  other : Array Command := #[]
  mistakes : Array String := #[]

namespace Browser

def insertSetting (name value : String) : List (String × String) → List (String × String)
  | [] => [(name, value)]
  | (other, old) :: rest =>
    if name == other then (name, value) :: rest
    else if name < other then (name, value) :: (other, old) :: rest
    else (other, old) :: insertSetting name value rest

def showValue : Value → String
  | .text value => value
  | .number value => toString value
  | .flag value => toString value

def mistake (browser : Browser) (what : String) : Browser :=
  { browser with mistakes := browser.mistakes.push what }

def update (browser : Browser) (node : NodeId) (change : Element → Element) : Browser :=
  match browser.nodes[node]? with
  | some element => { browser with nodes := browser.nodes.insert node (change element) }
  | none => browser.mistake s!"no node {node}"

def create (browser : Browser) (node : NodeId) (element : Element) : Browser :=
  if browser.nodes.contains node then browser.mistake s!"node {node} already exists"
  else { browser with nodes := browser.nodes.insert node element }

def detach (browser : Browser) (node : NodeId) : Browser :=
  match browser.nodes[node]?.bind (·.parent) with
  | some parent =>
    let browser := browser.update parent fun element =>
      { element with children := element.children.filter (· != node) }
    browser.update node fun element => { element with parent := none }
  | none => browser

partial def forget (browser : Browser) (node : NodeId) : Browser :=
  let children := (browser.nodes[node]?.map (·.children)).getD #[]
  let browser := children.foldl forget browser
  { browser with nodes := browser.nodes.erase node, focused := browser.focused.filter (· != node) }

def set (browser : Browser) (node : NodeId) (name value : String) : Browser :=
  browser.update node fun element =>
    { element with settings := insertSetting name value element.settings }

def unset (browser : Browser) (node : NodeId) (name : String) : Browser :=
  browser.update node fun element =>
    { element with settings := element.settings.filter (·.1 != name) }

def run (browser : Browser) : Command → Browser
  | .createElement node tag => browser.create node { tag }
  | .createSvgElement node tag => browser.create node { tag }
  | .createText node text => browser.create node { text }
  | .setText node text =>
    match browser.nodes[node]? with
    | some element =>
      if element.children.isEmpty then browser.update node fun element => { element with text }
      else browser.mistake s!"set text of node {node}, which has children"
    | none => browser.mistake s!"no node {node}"
  | .setAttribute node name value => browser.set node name value
  | .removeAttribute node name => browser.unset node name
  | .setProperty node name value =>
    let shown := showValue value
    if shown == "" || shown == "false" then browser.unset node s!".{name}"
    else browser.set node s!".{name}" shown
  | .setStyle node name value =>
    if value == "" then browser.unset node s!"~{name}" else browser.set node s!"~{name}" value
  | .insert parent node before =>
    let browser := browser.detach node
    let children := (browser.nodes[parent]?.map (·.children)).getD #[]
    let position := match before with
      | some sibling => children.idxOf? sibling
      | none => some children.size
    match position with
    | some position =>
      let children := children.extract 0 position ++ #[node] ++ children.extract position children.size
      let browser := browser.update parent fun element => { element with children }
      browser.update node fun element => { element with parent := some parent }
    | none => browser.mistake s!"node {node} goes before a node that is not in {parent}"
  | .remove node =>
    if browser.nodes.contains node then (browser.detach node).forget node
    else browser.mistake s!"removed node {node}, which is not there"
  | .listen node kind => browser.update node fun element =>
    { element with listeners := kind :: element.listeners }
  | .unlisten node kind => browser.update node fun element =>
    { element with listeners := element.listeners.erase kind }
  | .focus node =>
    if browser.nodes.contains node then { browser with focused := some node }
    else browser.mistake s!"focused node {node}, which is not there"
  | .blur node => { browser with focused := browser.focused.filter (· != node) }
  | .select node start stop =>
    if browser.nodes.contains node then { browser with selection := (start, stop) }
    else browser.mistake s!"selected in node {node}, which is not there"
  | .writeClipboard text => { browser with clipboard := some text }
  | .send _ data => { browser with sent := browser.sent.push data }
  | .startTimer timer pause => { browser with
      timers := timer :: browser.timers.erase timer, pauses := (timer, pause) :: browser.pauses.filter (·.1 != timer) }
  | .stopTimer timer => { browser with timers := browser.timers.erase timer }
  | .store write name data => { browser with writing := browser.writing ++ [(write, name, some data)] }
  | .unstore write name => { browser with writing := browser.writing ++ [(write, name, none)] }
  | .reload note => { browser with note := some note }
  | .keep settings => { browser with kept := some settings }
  | .remember name note most isOpen => { browser with
      remembered := ((name, note) :: browser.remembered.filter (·.1 != name)).take most
      own := if isOpen then some (name, note) else none }
  | .forget start => { browser with
      remembered := browser.remembered.filter (!·.1.startsWith start), own := browser.own.filter (!·.1.startsWith start) }
  | .scrollTo node _ top => { browser with scrolls := browser.scrolls.push (node, top) }
  | command => { browser with other := browser.other.push command }

def runAll (browser : Browser) (commands : Array Command) : Browser :=
  commands.foldl run browser

/-- What the browser remembers under a name. -/
def noteOf (browser : Browser) (name : String) : Option ByteArray :=
  (browser.own.toList ++ browser.remembered).lookup name

/-- The storage does the next thing that it was asked for, and then the browser tells of it. -/
def turn (browser : Browser) : Browser × Option Event :=
  match browser.writing with
  | [] => (browser, none)
  | (write, name, data?) :: writing =>
    let browser := { browser with writing }
    let others := browser.stored.filter (·.1 != name)
    match browser.disk, data? with
    -- The page does not go away then.
    | .full, some _ => ({ browser with dropped := name :: browser.dropped, note := none }, some (.written write false))
    | .full, none => (browser, some (.written write false))
    | _, some data => ({ browser with stored := (name, data) :: others }, some (.written write true))
    | _, none =>
      let isThere := others.length < browser.stored.length || browser.dropped.contains name
      let browser := if isThere then browser else browser.mistake s!"nothing is stored as {name}"
      ({ browser with stored := others }, some (.written write true))

/-- The page below `node` as text, with settings and listeners in a fixed order. -/
partial def markup (browser : Browser) (node : NodeId) : String :=
  match browser.nodes[node]? with
  | none => "?"
  | some element =>
    if element.tag.isEmpty then element.text
    else
      let settings := String.join (element.settings.map fun (name, value) => s!" {name}={value}")
      let listeners := element.listeners.map (fun kind => EventKind.ctorIdx kind) |>.mergeSort
      let listening := if listeners.isEmpty then "" else s!" on={listeners}"
      let inside := String.join (element.children.map browser.markup).toList
      s!"<{element.tag}{settings}{listening}>{element.text}{inside}</{element.tag}>"

end Browser

end WebTests
