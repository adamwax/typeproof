import Svg.Values
import Xml

/-!
# Style sheets

An SVG file can say how its elements look in attributes, in the attribute `style`, and in style sheets. `Css.apply` turns all of
that into attributes, so that nothing else has to know where it was said.
-/

namespace Svg.Css

open Std.Internal.Parsec Std.Internal.Parsec.String
open Xml (Element)

/-- An element with what is around it, which selectors go by. -/
inductive Place where
  | mk (element : Element) (parent? : Option Place) (before : List Element)

namespace Place

def element : Place → Element
  | mk element _ _ => element

def parent? : Place → Option Place
  | mk _ parent? _ => parent?

/-- The element that comes before it in the same parent. -/
def previous? : Place → Option Place
  | mk _ parent? (previous :: before) => some (mk previous parent? before)
  | _ => none

/-- How many elements come before it in the same parent. -/
def index : Place → Nat
  | mk _ _ before => before.length

/-- Whether something holds for one of the places that a step leads to. -/
partial def any (place : Place) (step : Place → Option Place) (holds : Place → Bool) : Bool :=
  (step place).any fun next => holds next || next.any step holds

end Place

/-- What a style sheet asks of the elements that a rule is for. -/
structure Selector where
  holds : Place → Bool
  /-- How exact it is. Of two rules that say different things, the more exact one counts. -/
  weight : Nat := 0
deriving Inhabited

structure Declaration where
  name : String
  value : String
  isImportant : Bool
deriving Inhabited

structure Rule where
  selector : Selector
  declarations : Array Declaration
deriving Inhabited

/-! ## Reading them -/

private def isNamePart (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c.toNat > 127

private def name : Parser String := many1Chars (skipChar '\\' *> any <|> satisfy isNamePart)

/-- The text up to a character that ends it. In quotation marks and parentheses, that character is one like all others. -/
private partial def upTo (isEnd : Char → Bool) (open_ : List Char := []) (before : String := "") : Parser String := do
  let some c ← peek? | return before
  if open_.isEmpty && isEnd c then return before
  skip
  let isQuoted := open_.head?.any fun mark => mark != ')'
  let open_ := if open_.head? == some c then open_.tail
    else if isQuoted then open_
    else if c == '(' then ')' :: open_
    else if c == '"' || c == '\'' then c :: open_
    else open_
  upTo isEnd open_ (before.push c)

private def trimmed (text : String) : String := text.trimAscii.toString


private def declaration : Parser Declaration := do
  let name := trimmed (← upTo fun c => c == ':' || c == ';' || c == '}')
  let value ← (skipChar ':' *> upTo fun c => c == ';' || c == '}') <|> pure ""
  let value := trimmed value
  let plain := (value.dropSuffix? "!important").map (trimmed ·.toString)
  return { name := if name.startsWith "--" then name else name.toLower, value := plain.getD value, isImportant := plain.isSome }

/-- Reads declarations up to the end of a rule. Negative sizes are no declarations, so what another rule says counts then. -/
private partial def declarations (before : Array Declaration := #[]) : Parser (Array Declaration) := do
  ws
  match ← peek? with
  | none | some '}' => return before
  | some ';' => skip; declarations before
  | some _ =>
    let next ← declaration
    let isLeftOut := ["stroke-width", "font-size"].contains next.name && next.value.startsWith "-"
    declarations (if isLeftOut then before else before.push next)

/-- Compares the value of an attribute with what a selector has in brackets. -/
private def comparison : Parser (String → Bool) := do
  let sign ← manyChars (satisfy ("~|^$*=".contains ·))
  let wanted := withoutMarks (← upTo (· == ']'))
  return match sign with
    | "" => fun _ => true
    | "=" => (· == wanted)
    | "~=" => (·.splitToList (·.isWhitespace) |>.contains wanted)
    | "|=" => fun value => value == wanted || value.startsWith (wanted ++ "-")
    | "^=" => (·.startsWith wanted)
    | "$=" => (·.endsWith wanted)
    | "*=" => fun value => (value.splitOn wanted).length > 1
    | _ => fun _ => false

mutual

private partial def pseudoClass : Parser Selector := do
  skipChar ':'
  let exact (holds : Place → Bool) : Selector := { holds, weight := 1000 }
  let name ← name
  let inside ← (skipChar '(' *> ws *> pure true) <|> pure false
  let selector ← match name, inside with
    | "root", false => pure (exact (·.parent?.isNone))
    | "first-child", false => pure (exact (·.index == 0))
    | "not", true =>
      let inner ← compound
      pure { inner with holds := (!inner.holds ·) }
    | "nth-child", true =>
      let which := trimmed (← upTo (· == ')'))
      pure <| exact fun place => match which with
        | "odd" => place.index % 2 == 0
        | "even" => place.index % 2 == 1
        | _ => which.toNat? == some (place.index + 1)
    | _, _ =>
      if inside then discard (upTo (· == ')'))
      pure (exact fun _ => false)
  if inside then ws *> skipChar ')'
  return selector

/-- What a selector asks of one element. -/
private partial def compound : Parser Selector := do
  let having (name : String) (fits : String → Bool) (weight : Nat) : Selector :=
    { holds := fun place => (place.element.value? name).any fits, weight }
  let hasWord (word value : String) : Bool := (value.splitToList (·.isWhitespace)).contains word
  let part : Parser Selector :=
    (skipChar '*' *> pure { holds := fun _ => true })
    <|> (skipChar '.' *> name <&> fun name => having "class" (hasWord name) 1000)
    <|> (skipChar '#' *> name <&> fun name => having "id" (· == name) 1000000)
    <|> (do
      skipChar '[' *> ws
      let name ← name <* ws
      let fits ← comparison
      skipChar ']'
      return having name fits 1000)
    <|> pseudoClass
    <|> (name <&> fun name => { holds := (·.element.name == name), weight := 1 })
  let parts ← many1 part
  return { holds := fun place => parts.all (·.holds place), weight := parts.foldl (· + ·.weight) 0 }

end

/-- Reads a selector such as `.axis > text`. -/
private partial def selector : Parser Selector := do
  ws
  rest (← compound)
where
  rest (before : Selector) : Parser Selector := do
    let hasSpace := (← many (satisfy (·.isWhitespace))).size > 0
    let sign? ← optional (satisfy (">+~".contains ·))
    ws
    if sign?.isNone && (!hasSpace || (← peek?).isNone) then return before
    let here ← compound
    let found (place : Place) : Bool := match sign? with
      | some '>' => place.parent?.any before.holds
      | some '+' => place.previous?.any before.holds
      | some _ => place.any (·.previous?) before.holds
      | none => place.any (·.parent?) before.holds
    rest { holds := fun place => here.holds place && found place, weight := before.weight + here.weight }

/-- Whether what `@media` says holds for a page that is printed in light colours. -/
private def isForPrint (condition : String) : Bool :=
  ["", "all", "print", "screen"].contains (trimmed condition).toLower

/-- Passes over a block with all blocks in it. -/
private partial def skipBlock : Parser Unit := do
  discard (upTo fun c => c == '{' || c == '}')
  if (← any) == '{' then skipBlock *> skipBlock

/-- Reads rules up to the end of the style sheet, or of the block that they are in. -/
private partial def rules (before : Array Rule := #[]) : Parser (Array Rule) := do
  ws
  match ← peek? with
  | none => return before
  | some '}' => skip; return before
  | some '@' =>
    let start ← upTo fun c => c == '{' || c == ';'
    if (← peek?) != some '{' then discard (optional any); rules before
    else if let some condition := start.dropPrefix? "@media" then
      skip
      let inside ← rules
      rules (if isForPrint condition.toString then before ++ inside else before)
    else skip *> skipBlock *> rules before
  | some _ =>
    let selectors ← upTo (· == '{')
    skipChar '{'
    let declarations ← declarations
    discard (optional (skipChar '}'))
    let selectors := (selectors.splitOn ",").toArray.filterMap fun text => ((selector <* ws <* eof).run text).toOption
    rules (before ++ selectors.map ({ selector := ·, declarations }))

/-- A style sheet without its comments. -/
private def withoutComments (text : String) : String :=
  match text.splitOn "/*" with
  | first :: rest => rest.foldl (init := first) fun before part => before ++ "/".intercalate ((part.splitOn "*/").drop 1)
  | [] => ""

private partial def sheets (element : Element) : Array String :=
  if element.name == "style" then #[element.text] else element.children.flatMap sheets

/-- The rules of a document, the most exact ones last. -/
private def rulesOf (root : Element) : Array Rule :=
  let found := (sheets root).flatMap fun sheet => (rules.run (withoutComments sheet)).toOption.getD #[]
  (found.toList.mergeSort fun one other => one.selector.weight ≤ other.selector.weight).toArray

/-! ## Applying them -/

/-- Parts the property `font` into those that it stands for. -/
private def partsOfFont (value : String) : List (String × String) :=
  go (value.splitToList (·.isWhitespace) |>.filter (!·.isEmpty)) []
where
  go : List String → List (String × String) → List (String × String)
    | [], _ => []
    | word :: rest, before =>
      let isWeight := ["bold", "bolder", "lighter"].contains word || word.length == 3 && word.isNat
      if ["italic", "oblique"].contains word then go rest (("font-style", word) :: before)
      else if isWeight then go rest (("font-weight", word) :: before)
      else if ["normal", "small-caps"].contains word then go rest before
      else
        let (size, leading) := match word.splitOn "/" with
          | [size, leading] => (size, leading)
          | _ => (word, "normal")
        let others := [("font-style", "normal"), ("font-weight", "normal")].filter fun (name, _) => (before.lookup name).isNone
        [("font-size", size), ("line-height", leading), ("font-family", " ".intercalate rest)] ++ before ++ others

private def set (attributes : Array (String × String)) (name value : String) : Array (String × String) :=
  let parts := match name with
    | "font" => partsOfFont value
    | "marker" => ["marker-start", "marker-mid", "marker-end"].map (·, value)
    | _ => [(name, value)]
  parts.foldl (init := attributes) fun attributes (name, value) =>
    match attributes.findIdx? (·.1 == name) with
    | some index => attributes.set! index (name, value)
    | none => attributes.push (name, value)

/-- Puts the values of variables in the place of `var(--name)`. A value with an unknown one means nothing. -/
private partial def resolved? (variables : List (String × String)) (value : String) (depth : Nat := 8) : Option String :=
  match value.splitOn "var(" with
  | first :: rest@(_ :: _) => do
    guard (depth > 0)
    let after := "var(".intercalate rest
    let inside ← ((upTo (· == ')')).run after).toOption
    let name :: otherwise := inside.splitOn "," | none
    let otherwise? := if otherwise.isEmpty then none else some (trimmed (",".intercalate otherwise))
    let known ← (variables.lookup (trimmed name)).or otherwise?
    resolved? variables (first ++ known ++ (after.drop (inside.length + 1)).toString) (depth - 1)
  | _ => value

/-- Gives an element, and all that is in it, the attributes that rules say. -/
private partial def styled (rules : Array Rule) (variables : List (String × String)) (place : Place) : Element :=
  let element := place.element
  let fromRules := (rules.filter (·.selector.holds place)).flatMap (·.declarations)
  let own := ((declarations.run (element.value "style")).toOption).getD #[]
  let said := fromRules ++ own
  let ordered := said.filter (!·.isImportant) ++ said.filter (·.isImportant)
  let attributes := ordered.foldl (init := element.attributes) fun attributes { name, value, .. } => set attributes name value
  let variables := (attributes.toList.filter (·.1.startsWith "--")) ++ variables
  let attributes := attributes.filterMap fun (name, value) => (resolved? variables value).map (name, ·)
  let (children, _) := element.children.foldl (init := (#[], [])) fun (children, before) child =>
    (children.push (styled rules variables (.mk child place before)), child :: before)
  { element with attributes, children }

/-- Turns what style sheets and the attribute `style` say about each element into attributes. -/
def apply (root : Element) : Element := styled (rulesOf root) [] (.mk root none [])

end Svg.Css
