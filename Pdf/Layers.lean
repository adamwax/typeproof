import Std.Data.HashSet
import Pdf.File

/-! Layers, which PDF calls optional content: parts of a page that a file may ask to hide. -/

namespace Pdf

structure Layers where
  file : File
  /-- The objects of the layers that are hidden when the file is opened. -/
  hidden : Thunk (Std.HashSet Nat)

namespace Layers

def references (object : Object) : Array Nat :=
  object.toItems.filterMap fun item => match item with | .ref number _ => some number | _ => none

def ofFile (file : File) : Layers where
  file
  hidden := .mk fun _ =>
    let properties := file.getDict file.catalog "OCProperties"
    let settings := file.getDict properties "D"
    let listed (dict : Dict) (key : String) : Array Nat := references (file.get dict key)
    if (file.get settings "BaseState").toName? == some "OFF" then
      (listed settings "ON").foldl (·.erase ·) (.ofArray (listed properties "OCGs"))
    else .ofArray (listed settings "OFF")

/-- Whether what belongs to a layer shows. `condition` is the layer, a set of layers with a rule, or an expression. -/
def shows (layers : Layers) (condition : Object) : (depth : Nat := 16) → Bool
  | 0 => true
  | depth + 1 =>
    let { file, .. } := layers
    match file.resolve condition with
    | .array items =>
      let operands := items.extract 1 items.size
      match (file.resolve (items.getD 0 .null)).toName? with
      | some "And" => operands.all (layers.shows · depth)
      | some "Or" => operands.any (layers.shows · depth)
      | some "Not" => !operands.all (layers.shows · depth)
      | _ => true
    | .dict dict =>
      if (file.get dict "Type").toName? != some "OCMD" then
        match condition with
        | .ref number _ => !layers.hidden.get.contains number
        | _ => true
      else if dict.contains "VE" then layers.shows (dict.get "VE") depth
      else
        let group := dict.get "OCGs"
        let states := match file.resolve group with
          | .array items => items.map (layers.shows · depth)
          | .null => #[]
          | _ => #[layers.shows group depth]
        states.isEmpty || match (file.get dict "P").toName? with
          | some "AllOn" => states.all id
          | some "AnyOff" => !states.all id
          | some "AllOff" => !states.any id
          | _ => states.any id
    | _ => true

end Layers

end Pdf
