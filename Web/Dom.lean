import Web.Html

/-!
Keeps the browser's page equal to an `Html` description by sending only what changed.
-/

namespace Web

variable {μ : Type}

/-- The page as last sent to the browser. An element's only text child shares the element's node. -/
inductive Mounted (μ : Type) where
  | text (node : NodeId) (content : String)
  /-- `live` is set when this element or one below it has a handler or a name. -/
  | element (node : NodeId) (tag key : String) (attributes : Array (Attribute μ))
      (children : Array (Mounted μ)) (live : Bool)
  | lasting (version : String) (inner : Mounted μ)
deriving Inhabited

namespace Mounted

def node : Mounted μ → NodeId
  | text node _ => node
  | element node .. => node
  | lasting _ inner => inner.node

def live : Mounted μ → Bool
  | text .. => false
  | element _ _ _ _ _ live => live
  | lasting _ inner => inner.live

def fits : Mounted μ → Html μ → Bool
  | text .., .text _ => true
  | element _ tag key .., .element newTag newKey .. | element _ tag key .., .lasting newTag newKey .. =>
    tag == newTag && key == newKey
  | lasting _ inner, html => inner.fits html
  | _, _ => false

/-- The element that goes by a name. -/
partial def named (name : String) : Mounted μ → Option NodeId
  | text .. => none
  | element node _ _ attributes children live =>
    if !live then none
    else if attributes.any fun | .known known => known == name | _ => false then some node
    else children.findSome? (named name)
  | lasting _ inner => inner.named name

/-- Whether this is on the page and people write in it or scroll it with the keys. What is not a field has a name for that. -/
partial def takesKeys (target : NodeId) : Mounted μ → Bool
  | text .. => false
  | element node tag _ attributes children live =>
    let isPlace := ["input", "textarea", "select"].contains tag || tag != "button" && attributes.any (· matches .known _)
    live && (node == target && isPlace || children.any (takesKeys target))
  | lasting _ inner => inner.takesKeys target

/-- What effects call the field for words that has this node, if there is one on the page. One without a name goes by the empty one. -/
partial def fieldAt? (target : NodeId) : Mounted μ → Option String
  | text .. => none
  | element node tag _ attributes children live =>
    if !live then none
    else if node == target then do
      let isForWords := !attributes.any fun
        | .attribute "type" type => ["file", "checkbox"].contains type
        | _ => false
      guard (["input", "textarea", "select"].contains tag && isForWords)
      return (attributes.findSome? fun | .known name => some name | _ => none).getD ""
    else children.findSome? (fieldAt? target)
  | lasting _ inner => inner.fieldAt? target

/-- The canvases in a part of the page. -/
partial def canvases : Mounted μ → Array NodeId
  | text .. => #[]
  | element node _ _ attributes children _ =>
    (if attributes.any (· matches .paint _) then #[node] else #[]) ++ children.flatMap canvases
  | lasting _ inner => inner.canvases

/-- What the handler on a node makes of an event. -/
partial def message (kind : EventKind) (target : NodeId) (detail : Detail) : Mounted μ → Option μ
  | text .. => none
  | element node _ _ attributes children live =>
    if !live then none
    else if node == target then
      (attributes.findSome? fun
        | .on other handler => if other == kind then some handler else none
        | _ => none).bind (· detail)
    else children.findSome? (message kind target detail)
  | lasting _ inner => inner.message kind target detail

/-- The page once the browser has changed what a field holds by itself, if the field is on it. -/
partial def withValue? (target : NodeId) (value : String) : Mounted μ → Option (Mounted μ)
  | .element node tag key attributes children true =>
    if node == target then
      let attributes := attributes.map fun
        | .property "value" _ => .property "value" (.text value)
        | other => other
      some (.element node tag key attributes children true)
    else (List.range children.size).findSome? fun index =>
      (children[index]!.withValue? target value).map fun child =>
        .element node tag key attributes (children.set! index child) true
  | .lasting version inner => (inner.withValue? target value).map (.lasting version)
  | _ => none

end Mounted

structure Patch where
  nextNode : NodeId := NodeId.firstFree
  commands : Array Command := #[]
  /-- Canvases that are new or show something else now. -/
  pictures : Array (NodeId × Picture) := #[]
  /-- Canvases that are not on the page any more. -/
  gone : Array NodeId := #[]

abbrev PatchM := StateM Patch

namespace Dom

def send (command : Command) : PatchM Unit :=
  modify fun patch => { patch with commands := patch.commands.push command }

def remove (part : Mounted μ) : PatchM Unit :=
  modify fun patch => { patch with commands := patch.commands.push (.remove part.node), gone := patch.gone ++ part.canvases }

def freshNode : PatchM NodeId :=
  modifyGet fun patch => (patch.nextNode, { patch with nextNode := patch.nextNode + 1 })

def svgTags : List String := ["svg", "path", "g", "circle", "rect", "line", "polyline"]

def sameSlot : Attribute μ → Attribute μ → Bool
  | .attribute a _, .attribute b _ => a == b
  | .property a _, .property b _ => a == b
  | .style a _, .style b _ => a == b
  | .known _, .known _ => true
  | .paint _, .paint _ => true
  | .on a _, .on b _ => a == b
  | _, _ => false

def sameSetting : Attribute μ → Attribute μ → Bool
  | .attribute _ a, .attribute _ b => a == b
  | .property _ a, .property _ b => a == b
  | .style _ a, .style _ b => a == b
  | .known _, .known _ => true
  | .paint a, .paint b => a == b
  | .on _ _, .on _ _ => true
  | _, _ => false

def setAttribute (node : NodeId) : Attribute μ → PatchM Unit
  | .attribute name value => send (.setAttribute node name value)
  | .property name value => send (.setProperty node name value)
  | .style name value => send (.setStyle node name value)
  | .known _ => pure ()
  | .paint picture => modify fun patch => { patch with pictures := patch.pictures.push (node, picture) }
  | .on kind _ => send (.listen node kind)

def clearAttribute (node : NodeId) : Attribute μ → PatchM Unit
  | .attribute name _ => send (.removeAttribute node name)
  | .property name value =>
    send (.setProperty node name (match value with
      | .text _ => .text ""
      | .number _ => .number 0
      | .flag _ => .flag false))
  | .style name _ => send (.setStyle node name "")
  | .known _ | .paint _ => pure ()
  | .on kind _ => send (.unlisten node kind)

def patchAttributes (node : NodeId) (old new : Array (Attribute μ)) : PatchM Unit := do
  -- What is in the same place as before is found at once, so that an element can have many settings.
  for item in old, index in [0:old.size] do
    unless new[index]?.any (sameSlot item) || new.any (sameSlot item) do
      clearAttribute node item
  for item in new, index in [0:new.size] do
    match old[index]?.filter (sameSlot item) <|> old.find? (sameSlot item) with
    | some previous => unless sameSetting previous item do setAttribute node item
    | none => setAttribute node item

def isLive (attributes : Array (Attribute μ)) (children : Array (Mounted μ)) : Bool :=
  children.any (·.live) || attributes.any fun
    | .known _ | .on _ _ => true
    | _ => false

partial def mount : Html μ → PatchM (Mounted μ)
  | .text content => do
    let node ← freshNode
    send (.createText node content)
    return .text node content
  | .element tag key attributes children => do
    let node ← freshNode
    if svgTags.contains tag then
      send (.createSvgElement node tag)
    else
      send (.createElement node tag)
    let mounted ← match children with
      | #[.text content] => do
        unless content.isEmpty do send (.setText node content)
        pure #[.text node content]
      | _ => children.mapM fun child => do
        let mounted ← mount child
        send (.insert node mounted.node none)
        return mounted
    for item in attributes do
      setAttribute node item
    return .element node tag key attributes mounted (isLive attributes mounted)
  | .lasting _ key version make => return .lasting version (← mount ((make ()).keyed key))

/-- The first unclaimed old child from `start` on, wrapping around, that `html` can take over. -/
def findMatch (old : Array (Mounted μ)) (claimed : Array Bool) (first stop start : Nat)
    (html : Html μ) : Option Nat :=
  let usable (index : Nat) : Bool :=
    !claimed.getD index true && (old[index]?.any (·.fits html))
  (List.range' start (stop - start)).find? usable <|>
    (List.range' first (start - first)).find? usable

mutual

/-- Changes a mounted node into `html`, which must match it. -/
partial def patch (mounted : Mounted μ) (html : Html μ) : PatchM (Mounted μ) := do
  match mounted, html with
  | .text node old, .text new =>
    unless old == new do send (.setText node new)
    return .text node new
  | .element node tag key oldAttributes oldChildren _, .element _ _ attributes children =>
    let children ← patchChildren node oldChildren children
    patchAttributes node oldAttributes attributes
    return .element node tag key attributes children (isLive attributes children)
  | .lasting old inner, .lasting _ _ version _ => if old == version then return mounted else patch inner html
  | .lasting _ inner, html => patch inner html
  | inner, .lasting _ key version make => return .lasting version (← patch inner ((make ()).keyed key))
  | mounted, _ => return mounted

partial def patchChildren (parent : NodeId) (old : Array (Mounted μ)) (new : Array (Html μ)) :
    PatchM (Array (Mounted μ)) := do
  let wasText := old.size == 1 && old.all (·.node == parent)
  match new with
  | #[.text content] =>
    match old with
    | #[.text node previous] =>
      if node == parent then
        unless previous == content do send (.setText parent content)
        return #[.text parent content]
    | _ => pure ()
    for child in old do
      remove child
    send (.setText parent content)
    return #[.text parent content]
  | _ =>
    if wasText then
      send (.setText parent "")
    reconcile parent (if wasText then #[] else old) new

/--
Matches children from both ends first, which settles the common cases, then the middle by tag and
key. Placing the middle from last to first means the sibling to insert before is always in place.
-/
partial def reconcile (parent : NodeId) (old : Array (Mounted μ)) (new : Array (Html μ)) :
    PatchM (Array (Mounted μ)) := do
  let shorter := min old.size new.size
  let mut first := 0
  let mut front := #[]
  while first < shorter && (old[first]?.any fun child => new[first]?.any child.fits) do
    front := front.push (← patch old[first]! new[first]!)
    first := first + 1
  let mut last := 0
  let mut back := #[]
  while last < shorter - first &&
      (old[old.size - 1 - last]?.any fun child => new[new.size - 1 - last]?.any child.fits) do
    back := back.push (← patch old[old.size - 1 - last]! new[new.size - 1 - last]!)
    last := last + 1

  let oldStop := old.size - last
  let mut claimed := Array.replicate old.size false
  let mut sources := #[]
  let mut start := first
  for html in new.extract first (new.size - last) do
    let source := findMatch old claimed first oldStop start html
    if let some index := source then
      claimed := claimed.set! index true
      start := index + 1
    sources := sources.push source
  for index in [first:oldStop] do
    unless claimed[index]! do remove old[index]!

  let mut before := back.back?.map (·.node)
  let mut lowest := oldStop
  for offset in [0:sources.size] do
    let index := sources.size - 1 - offset
    let html := new[first + index]!
    let child ← match sources[index]! with
      | some source => do
        let child ← patch old[source]! html
        if source < lowest then
          lowest := source
        else
          send (.insert parent child.node before)
        pure child
      | none => do
        let child ← mount html
        send (.insert parent child.node before)
        pure child
    before := some child.node
    back := back.push child
  return front ++ back.reverse

end

end Dom

end Web
