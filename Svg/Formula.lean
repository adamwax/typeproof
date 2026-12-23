import Xml

/-!
# Formulas in labels

Mermaid writes formulas in MathML. This says the same in HTML, as far as that goes: with powers, fractions, roots and matrices.
-/

namespace Svg.Formula

open Xml (Element)

private def part (name : String) (children : Array Element) (look : List (String × String) := []) (text : String := "") : Element :=
  { name, attributes := look.toArray, text, children }

private def beside (children : Array Element) : Element := part "span" children

/-- Whether an element has a formula in it. -/
partial def isIn (element : Element) : Bool := element.children.any fun child => child.name == "math" || isIn child

/-- An operator with the space around it. Fences have none, and some signs can't be seen at all. -/
private def operator (text : String) : String :=
  let text := (text.toList.filter fun char => char.toNat < 0x2061 || 0x2064 < char.toNat) |> String.ofList
  if text.isEmpty || "()[]{}|‖/!′^¯~".contains text then text
  else if [",", ";"].contains text then s!"{text} "
  else s!" {text} "

/-- Turns an element of a formula into HTML. -/
partial def toHtml (element : Element) : Element :=
  let text := element.text.trimAscii.toString
  let children := element.children.map toHtml
  let child (index : Nat) : Element := children.getD index (beside #[])
  let below (element : Element) : Element := part "sub" #[element]
  let above (element : Element) : Element := part "sup" #[element]
  let root (inside : Element) : Element := part "span" #[inside] [
    ("display", "inline-block"), ("border-top", "0.05em solid"), ("padding", "0 0.1em"), ("line-height", "1")]
  match element.name with
  | "annotation" | "annotation-xml" | "mphantom" => beside #[]
  | "mi" => part "span" #[] (if text.length == 1 then [("font-style", "italic")] else []) text
  | "mo" => part "span" #[] [] (operator text)
  | "mspace" => part "span" #[] [] "\u00a0"
  | "msup" | "mover" => beside #[child 0, above (child 1)]
  | "msub" | "munder" => beside #[child 0, below (child 1)]
  | "msubsup" | "munderover" => beside #[child 0, below (child 1), above (child 2)]
  | "mfrac" =>
    part "span" #[part "div" #[child 0] [("border-bottom", "0.05em solid"), ("padding", "0 0.1em")], part "div" #[child 1]]
      [("display", "inline-block"), ("vertical-align", "middle"), ("text-align", "center"), ("font-size", "0.8em"),
        ("line-height", "1.2")]
  | "msqrt" => beside #[part "span" #[] [] "√", root (beside children)]
  | "mroot" => beside #[above (child 1), part "span" #[] [] "√", root (child 0)]
  | "mtable" => part "table" children [("display", "inline-table"), ("vertical-align", "middle"), ("text-align", "center")]
  | "mtr" => part "tr" children
  | "mtd" => part "td" children
  | "math" =>
    let look := #[("font-family", "Latin Modern Roman"), ("line-height", "1")]
    { beside children with attributes := element.attributes ++ look, tail := element.tail }
  | _ => { beside children with text }

end Svg.Formula
