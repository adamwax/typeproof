import Std.Internal.Parsec.ByteArray

/-!
# XML

What the control files of biblatex and drawings in SVG are written in. The prefixes of namespaces are dropped.
-/

namespace Xml

open Std.Internal.Parsec Std.Internal.Parsec.ByteArray

/-- An element of an XML document. -/
structure Element where
  /-- The name without the prefix of its namespace. -/
  name : String
  attributes : Array (String × String) := #[]
  children : Array Element := #[]
  /-- The text before the first child, or all of it if there is none. -/
  text : String := ""
  /-- The text that comes right after the element. -/
  tail : String := ""
deriving Inhabited

namespace Element

/-- The value of an attribute. -/
def value? (element : Element) (name : String) : Option String :=
  (element.attributes.find? (·.1 == name)).map (·.2)

/-- The value of an attribute, or nothing if it is missing. -/
def value (element : Element) (name : String) : String :=
  (element.value? name).getD ""

/-- The elements with a name that are directly in this one. -/
def all (element : Element) (name : String) : Array Element :=
  element.children.filter (·.name == name)

def first? (element : Element) (name : String) : Option Element :=
  element.children.find? (·.name == name)

/-- The texts of the elements with a name that are directly in this one. -/
def texts (element : Element) (name : String) : Array String :=
  (element.all name).map (·.text)

/-- Adds text at the end of what is in an element. -/
private def push (element : Element) (text : String) : Element :=
  if text.isEmpty then element
  else if element.children.isEmpty then { element with text := element.text ++ text }
  else { element with
    children := element.children.modify (element.children.size - 1) fun last => { last with tail := last.tail ++ text } }

end Element

/-- The texts that a document has names for. -/
private abbrev Entities := List (String × String)

private def isSpace (c : UInt8) : Bool :=
  c == 32 || c >= 9 && c <= 13

private def codePoint? (digits : String) (base : Nat) : Option Char := do
  let value ← digits.foldl (init := some 0) fun value? c => do
    let digit := if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
    guard (c.isAlphanum && digit < base)
    return (← value?) * base + digit
  if value.isValidChar then some (.ofNat value) else none

/-- What the name of an entity stands for. -/
private def Entities.find? (entities : Entities) : String → Option String
  | "amp" => some "&"
  | "lt" => some "<"
  | "gt" => some ">"
  | "quot" => some "\""
  | "apos" => some "'"
  /- Only HTML has this one, but people write it all the same. -/
  | "nbsp" => some "\u00a0"
  | name =>
    if name.startsWith "#x" then (codePoint? (name.drop 2).copy 16).map .singleton
    else if name.startsWith "#" then (codePoint? (name.drop 1).copy 10).map .singleton
    else entities.lookup name

/-- Whether a text comes next. It is passed over if it does. -/
private def skips (text : String) : Parser Bool :=
  (attempt (skipString text) *> pure true) <|> pure false

private def decode (bytes : ByteSlice) : Parser String :=
  match String.fromUTF8? bytes.toByteArray with
  | some text => return text
  | none => fail "not in UTF-8"

/-- Text up to a character that ends it, with its entities replaced. If an `&` starts none, it stays as it is. -/
private partial def text (entities : Entities) (stop : UInt8) (before : String := "") : Parser String := do
  let piece ← decode (← takeUntil fun c => c == stop || c == '&'.toUInt8)
  if (← peek!) == stop then return before ++ piece
  skip
  let entity : Parser String := attempt do
    let name ← decode (← takeUntil fun c => c == ';'.toUInt8 || c == stop)
    skipByteChar ';'
    (entities.find? name).elim (fail "unknown entity") pure
  text entities stop (before ++ piece ++ (← entity <|> pure "&"))

private def name : Parser String := do
  let name ← decode (← takeUntil fun c => isSpace c || c == '='.toUInt8 || c == '/'.toUInt8 || c == '>'.toUInt8)
  if name.isEmpty then fail "a name is missing"
  return ((name.splitOn ":").getLast?.getD name)

private def quoted (entities : Entities) : Parser String := do
  let quote ← any
  unless quote == '"'.toUInt8 || quote == '\''.toUInt8 do fail "a quotation mark is missing"
  text entities quote <* skip

private def attributeAndSpace (entities : Entities) : Parser (String × String) := do
  let name ← name
  ws; skipByteChar '='; ws
  return (name, ← quoted entities <* ws)

/-- Everything up to a text, which is passed over. -/
private partial def upTo (last : String) (before : ByteArray := .empty) : Parser ByteArray := do
  let piece ← takeUntil (· == last.front.toUInt8)
  let before := before ++ piece.toByteArray
  if ← skips last then return before
  upTo last (before.push (← any))

/-- Passes over what says nothing: comments, and instructions for other programs. -/
private def skipsNote : Parser Bool := do
  if ← skips "<!--" then discard (upTo "-->"); return true
  if ← skips "<?" then discard (upTo "?>"); return true
  return false

/-- Passes over white space and notes. -/
private partial def skipMisc : Parser Unit := do
  ws
  if ← skipsNote then skipMisc

mutual

private partial def element (entities : Entities) : Parser Element := do
  skipByteChar '<'
  let name ← name
  ws
  let attributes ← many (attributeAndSpace entities)
  if ← skips "/>" then return { name, attributes }
  skipByteChar '>'
  content entities { name, attributes }

/-- What is in an element, up to the tag that closes it. -/
private partial def content (entities : Entities) (outer : Element) : Parser Element := do
  let outer := outer.push (← text entities '<'.toUInt8)
  if ← skips "</" then
    unless (← name) == outer.name do fail "the wrong element is closed"
    ws; skipByteChar '>'
    return outer
  else if ← skipsNote then content entities outer
  else if ← skips "<![CDATA[" then content entities (outer.push (← decode (← upTo "]]>").toByteSlice))
  else
    let inner ← element entities
    content entities { outer with children := outer.children.push inner }

end

/-- The entities that a document declares before it starts. Nothing else there counts. -/
private partial def declared (entities : Entities) : Parser Entities := do
  skipMisc
  if ← skips "]" then return entities
  if ← skips "<!ENTITY" then
    ws
    let name ← name
    ws
    let value? ← optional (quoted entities)
    discard (upTo ">")
    declared (value?.elim entities fun value => (name, value) :: entities)
  else
    discard (upTo (if (← peek!) == '%'.toUInt8 then ";" else ">"))
    declared entities

/-- What a document says about its kind. -/
private def documentType : Parser Entities := do
  unless ← skips "<!DOCTYPE" do return []
  discard (takeUntil fun c => c == '['.toUInt8 || c == '>'.toUInt8)
  let entities ← if ← skips "[" then declared [] else pure []
  ws; skipByteChar '>'
  return entities

/-- Reads a document. If it is not one, returns the number of the line that is wrong. -/
def parse (document : ByteArray) : Except Nat Element :=
  let whole : Parser Element := do
    discard (skips "\ufeff")
    skipMisc
    let entities ← documentType
    skipMisc *> element entities <* skipMisc <* eof
  match whole document.iter with
  | .success _ root => .ok root
  | .error place _ =>
    .error ((document.extract 0 place.pos).foldl (init := 1) fun line byte => if byte == 10 then line + 1 else line)

/-- Reads a document. Returns `none` if it is not one, for example because the program that wrote it was stopped. -/
def parse? (document : ByteArray) : Option Element := (parse document).toOption

end Xml
