import Font.OpenType.LineEnds
import Svg.Box
import Svg.Formula
import Svg.Image

/-!
# Labels in HTML

SVG doesn't break lines. So programs such as draw.io write labels in HTML, which browsers lay out. This reads them into boxes, with
as much of HTML and of style sheets as labels have in them.
-/

namespace Svg.Html

open Pdf (Color)
open Xml (Element)

/-! ## What elements say -/

/-- What browsers do with an element if nothing else is said, given the name of the one around it. -/
private def defaults (element : Element) (parent : String) : List (String × String) :=
  let heading (size margin : String) := [("font-size", size), ("font-weight", "bold"), ("margin", s!"{margin} 0")]
  match element.name with
  | "b" | "strong" => [("font-weight", "bolder")]
  | "i" | "em" | "cite" | "var" | "dfn" | "address" => [("font-style", "italic")]
  | "u" | "ins" => [("text-decoration", "underline")]
  | "s" | "strike" | "del" => [("text-decoration", "line-through")]
  | "a" => if (element.value? "href").isSome then [("color", "#0000ee"), ("text-decoration", "underline")] else []
  | "mark" => [("background-color", "yellow")]
  | "code" | "kbd" | "samp" | "tt" => [("font-family", "monospace")]
  | "pre" => [("font-family", "monospace"), ("white-space", "pre"), ("margin", "1em 0")]
  | "small" => [("font-size", "smaller")]
  | "big" => [("font-size", "larger")]
  | "sub" => [("font-size", "smaller"), ("vertical-align", "sub")]
  | "sup" => [("font-size", "smaller"), ("vertical-align", "super")]
  | "center" => [("text-align", "center")]
  | "nobr" => [("white-space", "nowrap")]
  | "p" | "dl" => [("margin", "1em 0")]
  | "ul" | "ol" =>
    let inner := if parent == "li" then [("margin", "0"), ("list-style-type", "circle")] else [("margin", "1em 0")]
    ("padding", "0 0 0 40px") :: inner
  | "dd" => [("margin", "0 0 0 40px")]
  | "blockquote" | "figure" => [("margin", "1em 40px")]
  | "hr" =>
    let isPlain := !element.attributes.any (·.1.startsWith "border")
    [("margin", "0.5em 0"), ("border", "1px solid gray")] ++ if isPlain then [("border-color", "#9a9a9a #eee #eee")] else []
  | "table" => [("box-sizing", "border-box"), ("border-spacing", "2px")]
  | "td" => [("padding", "1px")]
  | "th" => [("padding", "1px"), ("text-align", "center"), ("font-weight", "bold")]
  | "h1" => heading "2em" "0.67em"
  | "h2" => heading "1.5em" "0.83em"
  | "h3" => heading "1.17em" "1em"
  | "h4" => heading "1em" "1.33em"
  | "h5" => heading "0.83em" "1.67em"
  | "h6" => heading "0.67em" "2.33em"
  | _ => []

/-- The sizes that the element `font` counts from 1 on. -/
private def fontSizes : List Nat := [10, 13, 16, 18, 24, 32, 48]

/-- What an attribute from before there were style sheets means. -/
private def modern? (element : String) : String × String → Option (String × String)
  | ("align", value) => some ("text-align", value)
  | ("valign", value) => some ("vertical-align", value)
  | ("bgcolor", value) => some ("background-color", value)
  | ("face", value) => some ("font-family", value)
  | ("nowrap", _) => some ("white-space", "nowrap")
  | ("cellspacing", value) => some ("border-spacing", value)
  | ("size", value) => do
    let number ← value.toInt?
    let isRelative := value.startsWith "+" || value.startsWith "-"
    let index := (if isRelative then number + 2 else number - 1).toNat
    match element with
    | "font" => return ("font-size", s!"{fontSizes.getD index 48}px")
    | "hr" => return if number < 2 then ("border-bottom-width", "0") else ("height", s!"{number - 2}px")
    | _ => none
  | _ => none

/-- An element with all that is meant by it in attributes. -/
private def explained (element : Element) (parent : String := "") : Element :=
  let more := element.attributes.filterMap (modern? element.name) ++ defaults element parent
  { element with attributes := element.attributes ++ more.filter fun (name, _) => (element.value? name).isNone }

/-- The words of a value. What is in parentheses belongs to the word before it. -/
private def wordsOf (value : String) : List String :=
  let (words, _) := value.foldl (init := ([""], 0)) fun ((words, depth) : List String × Nat) char =>
    match words with
    | word :: before =>
      if char.isWhitespace && depth == 0 then (if word.isEmpty then words else "" :: words, 0)
      else (word.push char :: before, if char == '(' then depth + 1 else if char == ')' then depth - 1 else depth)
    | [] => (words, depth)
  (words.filter (!·.isEmpty)).reverse

/-- Reads a value for each side of a box, such as `margin`. It can also be said for one side only, as in `margin-top`. -/
private def sidesOf {α : Type} (element : Element) (before after : String) (read? : String → Option α) : Sides (Option α) :=
  let (top, right, bottom, left) := match (element.value? (before ++ after)).elim [] (wordsOf · |>.map read?) with
    | [all] => (all, all, all, all)
    | [down, across] => (down, across, down, across)
    | [top, across, bottom] => (top, across, bottom, across)
    | [top, right, bottom, left] => (top, right, bottom, left)
    | _ => (none, none, none, none)
  let side (name : String) (all? : Option α) : Option α := ((element.value? s!"{before}-{name}{after}").bind read?).or all?
  ⟨side "top" top, side "right" right, side "bottom" bottom, side "left" left⟩

/-! ## What is handed down -/

/-- What an element hands down to what is in it. -/
private structure Flow where
  style : Style
  /-- How far above the line letters stand. -/
  rise : Float := 0
  /-- How much smaller all of it will be drawn, so that its letters get smaller. All other lengths are larger here for that. -/
  scale : Float := 1

/-- What the names of sizes mean in a browser. -/
private def namedSizes : List (String × String) := [
  ("xx-small", "9px"), ("x-small", "10px"), ("small", "13px"), ("medium", "16px"), ("large", "18px"), ("x-large", "24px"),
  ("xx-large", "32px")]

/-- Letters have the colour of the text, whatever is said about areas. Their opacity is the one of all that they are in. -/
private def lettered (opacity : Float) (style : Style) : Style :=
  { style with fill? := some .current, fillOpacity := opacity, stroke := .none, baseline := .alphabetic }

private def Flow.within (outer : Flow) (element : Element) : Flow :=
  let sized := { element with attributes := element.attributes.map fun (name, value) =>
    (name, if name == "font-size" then (namedSizes.lookup value).getD value else value) }
  let style := outer.style.within sized (0, 0)
  let opacity := ((element.value? "opacity").bind share?).getD 1
  { outer with style := { lettered (outer.style.fillOpacity * opacity) style with
      isUnderlined := style.isUnderlined || outer.style.isUnderlined, isStruck := style.isStruck || outer.style.isStruck } }

/-- How far above the line around it something stands. -/
private def riseOf (outer : Flow) (value : String) (fontSize : Float) : Float :=
  match value with
  | "sub" => -(outer.style.fontSize / 5 + 1)
  | "super" => outer.style.fontSize / 3 + 1
  | _ => (read? length value).elim 0 (·.units fontSize fontSize)

/-- Browsers count in 64ths of a pixel. -/
private def rounded (length : Float) : Float := (length * 64).floor / 64

/-- How far a line of a text reaches. -/
private def Flow.reach (flow : Flow) : DrawM Reach := do
  let size := flow.style.fontSize
  let { ascent, descent, gap } ← measuresFor flow.style
  let around (height : Float) : Reach :=
    let above := ascent + ((height - ascent - descent) / 2).floor
    { above, below := height - above }
  let reach : Reach := match flow.style.leading with
    | .normal => { above := ascent, below := descent + gap }
    | .times sizes => around (rounded (sizes * size))
    | .fixed height => around (rounded height)
  return reach.lifted flow.rise

/-! ## Boxes -/

/-- How a colour looks with the opacity of the letters. -/
def faded (style : Style) (color : Color) : Color :=
  { color with alpha := color.alpha * if style.isVisible then style.fillOpacity else 0 }

/-- The first colour in a value. -/
private def Flow.color? (flow : Flow) (value : String) : Option Color :=
  let read? (word : String) : Option Color := if word.toLower == "currentcolor" then some flow.style.color else Svg.color? word
  ((wordsOf value).findSome? read?).map (faded flow.style)

private def Flow.background? (flow : Flow) (element : Element) : Option Color :=
  let color? (name : String) : Option Color := (element.value? name).bind flow.color?
  (color? "background-color").or (color? "background")

/-- Reads a length that has nothing to do with letters. A percentage stays one. -/
private def Flow.length? (flow : Flow) (value : String) : Option Length := do
  let length ← read? length value
  if length.unit == "%" then return length
  let units := length.units flow.style.fontSize 0
  return { value := if ["em", "ex"].contains length.unit then units else units / flow.scale }

private def Flow.units? (flow : Flow) (value : String) : Option Float := (flow.length? value).map (·.units 0 0)

/-- How wide the border of an element is, and its colours. It needs a style to be seen, and has the colour of the text if it doesn't
say another one. -/
private def borderOf (flow : Flow) (element : Element) : Sides (Float × Color) :=
  let width? (word : String) : Option Float := ([("thin", 1), ("medium", 3), ("thick", 5)].lookup word).or (flow.units? word)
  let isSeen (word : String) : Bool :=
    ["solid", "dashed", "dotted", "double", "inset", "outset", "groove", "ridge"].contains word
  let side (name : String) (own? : Option Float) (isSeen? : Option Bool) (color? : Option Color) : Float × Color :=
    let words := ((element.value? s!"border-{name}").or (element.value? "border")).elim [] wordsOf
    (if isSeen?.getD (words.any isSeen) then (own?.or (words.findSome? width?)).getD 3 else 0,
      (color?.or (words.findSome? flow.color?)).getD (faded flow.style flow.style.color))
  let widths := sidesOf element "border" "-width" width?
  let looks := sidesOf element "border" "-style" (some <| isSeen ·)
  let colors := sidesOf element "border" "-color" flow.color?
  ⟨side "top" widths.top looks.top colors.top, side "right" widths.right looks.right colors.right,
    side "bottom" widths.bottom looks.bottom colors.bottom, side "left" widths.left looks.left colors.left⟩

private def frameOf (flow : Flow) (element : Element) : Frame :=
  let size? (name : String) : Option Length := (element.value? name).bind flow.length?
  let border := borderOf flow element
  let isLoose := (sidesOf element "margin" "" (some <| · == "auto")).map (·.getD false)
  { margin := (sidesOf element "margin" "" flow.units?).map (·.getD 0)
    padding := (sidesOf element "padding" "" flow.units?).map (·.getD 0)
    shift := if !isLoose.left then 0 else if isLoose.right then 0.5 else 1
    border := border.map (·.1), colors := border.map (·.2), background? := flow.background? element
    width? := size? "width", leastWidth? := size? "min-width", mostWidth? := size? "max-width"
    height? := size? "height", leastHeight? := size? "min-height", mostHeight? := size? "max-height"
    isBorderBox := element.value "box-sizing" == "border-box"
    isCut := ["hidden", "clip"].contains (element.value "overflow") }

/-! ## Words -/

/-- A letter of a paragraph, or what stands for a box or for the end of a line. -/
private structure Part where
  letter : Letter
  box? : Option (Box × Standing) := none
  reach : Reach := {}
deriving Inhabited

private def Part.isSpace (part : Part) : Bool := part.letter.char == ' '

private def Part.endsLine (part : Part) : Bool := part.letter.char == '\n'

/-- Whether browsers can end a line between two characters. For those of ASCII they don't go by the rules of Unicode. -/
private def isEnd (before? : Option Char) (last next : Char) (isUnicodes : Bool) : Bool :=
  let isAscii (char : Char) : Bool := char.toNat < 127
  if next == ' ' || next == '\n' then false
  else if last == ' ' || last == '\n' then true
  else if isAscii last && isAscii next then
    if last == '-' then !")!,./:;?]}".contains next && !(next.isDigit && !before?.any Char.isAlphanum)
    else if last == '?' then !"\"')!,./:;?]}".contains next
    else !(last.isAlphanum || "$'(/<@[^_`{".contains last) && "(<[{".contains next
  else isUnicodes

/-- Parts a paragraph into words, and finds out how wide they are. -/
private def words (styles : Array Style) (parts : Array Part) : DrawM (Array Word) := do
  let chars := parts.map (·.letter.char)
  let styleOf (part : Part) : Style := styles.getD part.letter.style {}
  let ends := (({} : Font.OpenType.LineRules).lineEnds (chars.map (·.val))).foldl (init := (∅ : Std.HashSet Nat)) (·.insert ·)
  let mut words := #[]
  let mut start := 0
  let mut isTied := false
  for index in [1:parts.size + 1] do
    let last := parts[index - 1]!
    let next? := parts[index]?
    let canEnd := last.endsLine || (styleOf last).wraps && next?.all fun next =>
      isEnd (if index < 2 then none else chars[index - 2]?) last.letter.char next.letter.char (ends.contains index)
    if next?.isSome && !canEnd && last.box?.isNone && next?.all (·.box?.isNone) then continue
    let own := parts.extract start index
    start := index
    let reach := own.foldl (init := {}) fun reach part => reach.union part.reach
    let word : Word ← if let some box := last.box? then pure { box? := some box, isTied } else do
      /- These two only say where a line can end. -/
      let letters := (own.map (·.letter)).filter fun { char, .. } => char != '\n' && char != '\u200b' && char != '\u00ad'
      let hasSpaces : Bool := match (styleOf last).spaces with
        | .joined => false
        | .hanging => next?.all (·.endsLine)
        | .kept => true
      let body := if hasSpaces then letters else letters.popWhile (·.char == ' ')
      let (_, width) ← setRow styles body 0
      let (_, space) ← setRow styles (letters.extract body.size letters.size) 0
      let widths ← if !(styleOf last).partsWords then pure #[] else
        body.mapM fun letter => return (← setRow styles #[letter] 0).2
      pure { letters, width, space, reach, parts := widths, isTied, endsLine := last.endsLine }
    words := words.push word
    isTied := !canEnd
  return words

/-! ## Reading -/

private abbrev ReadM := StateT (Array Style) DrawM

/-- What has been read of the content of a box. -/
private structure Reading where
  flow : Flow
  blocks : Array Block := #[]
  /-- The paragraph that is still open. -/
  parts : Array Part := #[]

/-- Ends the paragraph. -/
private def Reading.closed (reading : Reading) : ReadM Reading := do
  let styles ← get
  let parts := reading.parts.popWhile fun part => part.isSpace && (styles.getD part.letter.style {}).spaces == .joined
  if parts.isEmpty then return { reading with parts }
  let block := .lines (← words styles parts) (← reading.flow.reach) reading.flow.style.align
  return { reading with parts := #[], blocks := reading.blocks.push block }

/-- What elements are in the text around them, if nothing else is said. -/
private def displayOf (element : Element) : String :=
  let blocks := ["div", "p", "ul", "ol", "dl", "dt", "dd", "pre", "blockquote", "figure", "figcaption", "hr", "center", "address",
    "h1", "h2", "h3", "h4", "h5", "h6", "section", "article", "header", "footer", "main", "nav", "aside", "form", "body", "html"]
  let hidden := ["style", "script", "head", "title", "template", "mjx-assistive-mml"]
  let usual := if blocks.contains element.name then "block" else if hidden.contains element.name then "none"
    else match element.name with
      | "li" => "list-item"
      | "table" => "table"
      | "tbody" | "thead" | "tfoot" => "table-row-group"
      | "tr" => "table-row"
      | "td" | "th" => "table-cell"
      | _ => "inline"
  (element.value? "display").getD usual

/-- How much of the free room is before something, as `justify-content` or `align-items` says. -/
private def shareBefore (value : String) : Float :=
  match (wordsOf value).getLast? with
  | some "center" => 0.5
  | some "flex-end" | some "end" | some "right" => 1
  | _ => 0

/-- What is in front of an item of a list. -/
private def markOf (list : Element) (index : Nat) : String :=
  let kind := (list.value? "list-style-type").getD ((list.value? "list-style").getD ((list.value? "type").getD ""))
  let number := (((list.value? "start").bind (·.toNat?)).getD 1) + index
  let letter (first : Char) : String := s!"{Char.ofNat (first.toNat + (number - 1) % 26)}. "
  if kind.startsWith "none" then ""
  else match list.name, kind with
    | "ol", "lower-alpha" | "ol", "a" => letter 'a'
    | "ol", "upper-alpha" | "ol", "A" => letter 'A'
    | "ol", _ => s!"{number}. "
    | _, "circle" => "◦"
    | _, _ => "•"

mutual

/-- Reads what is in an element. If the element puts things beside each other, each thing is a box of its own. -/
private partial def Reading.inside (flow : Flow) (element : Element) (isRow : Bool) (before : Reading) : ReadM Reading := do
  let reach ← flow.reach
  let number ← modifyGet fun styles => (styles.size, styles.push flow.style)
  let add (reading : Reading) (text : String) : Reading :=
    { reading with parts := text.foldl (init := reading.parts) fun parts char =>
        let part (char : Char) : Part := { letter := { char, style := number, rise := flow.rise }, reach }
        if char == '\n' && flow.style.keepsLines then parts.push (part '\n')
        else if char != '\u00a0' && char.isWhitespace then
          let isLoose := flow.style.spaces == .joined && parts.back?.all fun part => part.isSpace || part.endsLine
          if isLoose then parts else parts.push (part ' ')
        else parts.push (part char) }
  let mut reading := add before element.text
  for child in element.children do
    let child := explained (if child.name == "math" then Formula.toHtml child else child) element.name
    let own := flow.within child
    let align := child.value "vertical-align"
    let push (part : Part) (reading : Reading) : Reading := { reading with parts := reading.parts.push part }
    reading ← match child.name, displayOf child with
      | _, "none" => pure reading
      | "br", _ => pure (push { letter := { char := '\n', style := number }, reach } reading)
      | "wbr", _ => pure (add reading "\u200b")
      | name, display =>
        let isBox := display.startsWith "inline-" || ["img", "svg"].contains name
        if display == "inline" && !isRow && !isBox then
          let own := { own with
            style.background? := (own.background? child).or own.style.background?
            rise := own.rise + riseOf flow align own.style.fontSize }
          reading.inside own child false
        else
          let box ← boxOf { own with rise := 0, style.background? := none } child
          if isBox && !isRow then
            let standing : Standing := match align with
              | "top" | "text-top" => .top
              | "bottom" | "text-bottom" => .bottom
              | "middle" => .middle (flow.rise + 0.26 * flow.style.fontSize)
              | _ => .line (flow.rise + riseOf flow align own.style.fontSize)
            pure (push { letter := { char := '\ufffc', style := number }, box? := some (box, standing) } reading)
          else
            let before ← reading.closed
            pure { before with blocks := before.blocks.push (.box box) }
    reading := add reading child.tail
  return reading

private partial def blocksIn (flow : Flow) (element : Element) (isRow : Bool := false) : ReadM (Array Block) := do
  let reading ← ({ flow } : Reading).inside flow element isRow
  return (← reading.closed).blocks

/-- Reads an element as a box. -/
private partial def boxOf (flow : Flow) (element : Element) : ReadM Box := do
  let frame := frameOf flow element
  let display := displayOf element
  let frame := { frame with
    isShrunk := !["block", "list-item", "flex", "grid"].contains display, isClosed := !["block", "list-item"].contains display }
  if element.name == "img" || element.name == "svg" then
    let picture? ← if element.name == "svg" then pure none else picture? (element.value "src") true
    let (across, down) := (picture?.map (·.size)).getD (sizeOf element)
    let size? (name : String) : Option Float := do
      let length ← flow.length? (← element.value? name)
      guard (length.unit != "%")
      return length.value
    let (width, height) := match size? "width", size? "height" with
      | some width, some height => (width, height)
      | some width, none => (width, width * down / max across 1)
      | none, some height => (height * across / max down 1, height)
      | none, none => (across, down)
    let element := { element with attributes := #[("opacity", toString flow.style.fillOpacity)] ++ element.attributes }
    return .mk { margin := frame.margin, isShrunk := true } (.picture element width height)
  if display.endsWith "flex" && !(element.value "flex-direction").startsWith "column" then
    let boxes := (← blocksIn flow element (isRow := true)).map fun
      | .box box => box
      | lines => .mk {} (.blocks #[lines])
    return .mk frame (.row boxes (shareBefore (element.value "justify-content")) (shareBefore (element.value "align-items")))
  /- Without rows or cells, a table is as wide as its content, but nothing else. -/
  if display.endsWith "table" && element.children.any (displayOf · |>.startsWith "table-") then return ← tableOf flow element frame
  if element.name != "ul" && element.name != "ol" then return .mk frame (.blocks (← blocksIn flow element))
  /- The signs of a list stand to the left of its items. -/
  let mut blocks := #[]
  let mut count := 0
  for child in element.children do
    if child.name != "li" then continue
    let child := explained child
    let own := flow.within child
    let .mk frame content ← boxOf own child
    let number ← modifyGet fun styles => (styles.size, styles.push own.style)
    let letters := (markOf element count).toList.toArray.map fun char => ({ char, style := number } : Letter)
    let (_, width) ← setRow (← get) letters 0
    let x := if letters.size == 1 then -1.26 * own.style.fontSize else -width
    blocks := blocks.push (.box (.mk { frame with mark? := some (letters, x) } content))
    count := count + 1
  return .mk frame (.blocks blocks)

private partial def tableOf (flow : Flow) (table : Element) (frame : Frame) : ReadM Box := do
  let among (element : Element) (display : String) : Array Element := element.children.filter (displayOf · == display)
  let rows := table.children.flatMap fun child => match displayOf child with
    | "table-row" => #[child]
    | "table-row-group" | "table-header-group" | "table-footer-group" => among child "table-row"
    | _ => #[]
  /- Cells without a row are in one together. -/
  let loose := among table "table-cell"
  let rows := if loose.isEmpty then rows else rows.push { name := "tr", attributes := #[], children := loose }
  let units? (name : String) : Option Float := (table.value? name).bind flow.units?
  let isJoined := table.value "border-collapse" == "collapse"
  /- A number alone gives a border to each cell, too. -/
  let line : Float := if ((table.value? "border").bind (·.toNat?)).any (0 < ·) then 1 else 0
  let around (width : Float) : Sides Float := ⟨width, width, width, width⟩
  let gray : Color := { red := 0.5, green := 0.5, blue := 0.5 }
  let boxes ← rows.mapM fun row => do
    let row := explained row
    let own := flow.within row
    (among row "table-cell").mapM fun cell => do
      let cell := explained cell
      let .mk frame content ← boxOf (own.within cell) cell
      let padding := (units? "cellpadding").elim frame.padding around
      let above := match (cell.value? "vertical-align").or (row.value? "vertical-align"), cell.name with
        | some "middle", _ | none, "td" | none, "th" => 0.5
        | some "bottom", _ => 1
        | _, _ => 0
      let columns := min 1000 (max 1 (((cell.value? "colspan").bind (·.toNat?)).getD 1))
      let background? := frame.background?.or (own.background? row)
      let frame := { frame with padding, above, columns, isClosed := true, background? }
      return .mk (if line == 0 then frame else { frame with border := around line, colors := ⟨gray, gray, gray, gray⟩ }) content
  let border := boxes.foldl (init := 0) fun most row => row.foldl (init := most) fun most (.mk frame _) => max most frame.border.top
  let gap := if isJoined then -border else (units? "border-spacing").getD 0
  let frame := { frame with isShrunk := true, isClosed := true }
  let frame := if line == 0 || isJoined then frame else { frame with border := around line, colors := ⟨gray, gray, gray, gray⟩ }
  return .mk frame (.table boxes gap)

end

/-- What comes of the HTML in an element. -/
structure Layout where
  laid : Laid
  /-- The styles of its letters. -/
  styles : Array Style
  /-- How much smaller all of it has to be drawn. -/
  scale : Float

/-- Reads the HTML in an element and lays it out. The scope has the style of the element. If nothing else is said, a label is cut to
the size of the element. Its author may have found that size with a font that isn't here. So if there is no room for the letters of
another one, they get a little smaller first. Formulas are never as large as in a browser, and stay whole. -/
def layOut (element : Element) : DrawM Layout := do
  let scope ← read
  let { style, .. } := scope
  let (width, height) := (scope.length element "width" .across, scope.length element "height" .down)
  let families := if style.families.isEmpty then ["Times New Roman"] else style.families
  let drawn (scale : Float) : DrawM Layout := do
    let (blocks, styles) ← (blocksIn { style := lettered 1 { style with families }, scale } element).run #[]
    return { laid := layBlocks blocks (width / scale) (height / scale) (if scale < 1 then 0.5 else 0), styles, scale }
  let fits (layout : Layout) : Bool := layout.laid.fits (width / layout.scale) (height / layout.scale)
  let whole ← drawn 1
  if element.value "overflow" == "visible" || Formula.isIn element || fits whole then return whole
  let cut := { whole with laid := whole.laid.cut { left := 0, low := 0, right := width, high := height } }
  unless ← whole.styles.anyM isReplaced do return cut
  let mut best ← drawn 0.85
  if !fits best then return cut
  let mut most := whole.scale
  for _ in [0:4] do
    let next ← drawn ((best.scale + most) / 2)
    if fits next then best := next else most := next.scale
  return best

end Svg.Html
