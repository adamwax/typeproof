import Web.Command

namespace Web

/-- What a canvas shows: a page of a PDF, at a size in screen pixels. `edition` tells one PDF from the
next. -/
structure Picture where
  /-- The name of the viewer that the page is in. -/
  viewer : String
  edition : Nat
  page : Nat
  width : Nat
  height : Nat
deriving BEq, Repr, Inhabited

/-- One thing set on an element. `μ` is the type of messages its handlers send. -/
inductive Attribute (μ : Type) where
  | attribute (name value : String)
  | property (name : String) (value : Value)
  | style (name value : String)
  /-- A name for effects to find the element by. -/
  | known (name : String)
  /-- What a canvas shows. Painting it is left to whoever carries out the commands. -/
  | paint (picture : Picture)
  /-- Sends a message when an event of this kind reaches the element, unless the answer is `none`. -/
  | on (kind : EventKind) (handler : Detail → Option μ)

/-- A description of part of the page. -/
inductive Html (μ : Type) where
  | text (content : String)
  /-- Among its siblings, an element keeps its DOM node as long as its tag and `key` stay the same. -/
  | element (tag key : String) (attributes : Array (Attribute μ)) (children : Array (Html μ))
  /-- An element with this tag that stays as it is as long as its `version` does. Only when that changes, it is made again. -/
  | lasting (tag key version : String) (make : Unit → Html μ)
deriving Inhabited

namespace Attribute

variable {μ : Type}

def cls (names : String) : Attribute μ := .attribute "class" names

/-- The names whose condition holds, as a class list. -/
def classes (names : List (String × Bool)) : Attribute μ :=
  cls (" ".intercalate (names.filterMap fun (name, present) => if present then some name else none))

def id (name : String) : Attribute μ := .attribute "id" name
def title (text : String) : Attribute μ := .attribute "title" text
def role (name : String) : Attribute μ := .attribute "role" name
def label (text : String) : Attribute μ := .attribute "aria-label" text
def aria (name value : String) : Attribute μ := .attribute s!"aria-{name}" value
def type (name : String) : Attribute μ := .attribute "type" name
def placeholder (text : String) : Attribute μ := .attribute "placeholder" text
def tabIndex (index : Int) : Attribute μ := .attribute "tabindex" (toString index)
def href (url : String) : Attribute μ := .attribute "href" url
def value (text : String) : Attribute μ := .property "value" (.text text)
def disabled (off : Bool) : Attribute μ := .property "disabled" (.flag off)

def onEvent (kind : EventKind) (message : μ) : Attribute μ := .on kind fun _ => some message

def onClick (message : μ) : Attribute μ := .onEvent .click message

def onPointer (kind : EventKind) (message : Pointer → μ) : Attribute μ :=
  .on kind fun
    | .pointer pointer => some (message pointer)
    | _ => none

def onKey (message : Key → Option μ) : Attribute μ :=
  .on .keyDown fun
    | .key key => message key
    | _ => none

def onEdit (kind : EventKind) (message : Edit → μ) : Attribute μ :=
  .on kind fun
    | .edit edit => some (message edit)
    | _ => none

def onInput (message : String → μ) : Attribute μ := .onEdit .input fun edit => message edit.value

def onView (kind : EventKind) (message : View → μ) : Attribute μ :=
  .on kind fun
    | .view view => some (message view)
    | _ => none

end Attribute

namespace Html

variable {μ : Type}

abbrev Attributes (μ : Type) := Array (Attribute μ)
abbrev Children (μ : Type) := Array (Html μ)

def keyed (key : String) : Html μ → Html μ
  | .element tag _ attributes children => .element tag key attributes children
  | .lasting tag _ version make => .lasting tag key version make
  | .text content => .text content

def node (tag : String) (attributes : Attributes μ) (children : Children μ) : Html μ :=
  .element tag "" attributes children

/-- An element with much in it, which is only made again when its `version` changes. -/
def lastingNode (tag version : String) (make : Unit → Attributes μ × Children μ) : Html μ :=
  .lasting tag "" version fun _ => let (attributes, children) := make (); node tag attributes children

def div (attributes : Attributes μ) (children : Children μ) : Html μ := node "div" attributes children
def span (attributes : Attributes μ) (children : Children μ) : Html μ := node "span" attributes children
def button (attributes : Attributes μ) (children : Children μ) : Html μ :=
  node "button" (#[.type "button"] ++ attributes) children
def input (attributes : Attributes μ) : Html μ := node "input" attributes #[]

/-- An element whose only content is text. -/
def textIn (tag : String) (attributes : Attributes μ) (content : String) : Html μ :=
  node tag attributes #[.text content]

/-- An outline icon drawn on a 16 by 16 grid. -/
def icon (paths : Array String) (attributes : Attributes μ := #[]) : Html μ :=
  node "svg" (#[.attribute "viewBox" "0 0 16 16", .cls "icon", .aria "hidden" "true"] ++ attributes)
    (paths.map fun path => node "path" #[.attribute "d" path] #[])

end Html

end Web
