import Pdf.Embed

/-!
# Writing paints

What the operators of a content stream only refer to: gradients, groups, and how something lies over what is behind it.
-/

namespace Pdf.Write

/-- A gradient along a line, or from one circle to another, that goes on at both ends. `ends` has the two points, or the circles,
each with its radius after the middle. Each stop has its place between them, from 0 to 1, and its colour in the terms of `space`. -/
def shading (space : String) (ends : Array Float) (stops : Array (Float × Array Float)) : Object :=
  let stops := (stops[0]?.map (0, ·.2)).toArray ++ stops ++ (stops.back?.map (1, ·.2)).toArray
  /- Two stops in the same place only change the colour there. -/
  let pairs := (stops.zip (stops.extract 1 stops.size)).filter fun (one, next) => one.1 + 1e-5 < next.1
  let color (parts : Array Float) : Object := .array (parts.map (Embed.real · 5))
  let steps := pairs.map fun ((_, one), (_, next)) => Object.dict ⟨#[("FunctionType", 2), ("Domain", .array #[0, 1]),
    ("C0", color one), ("C1", color next), ("N", 1)]⟩
  let function : Dict := ⟨#[("FunctionType", 3), ("Domain", .array #[0, 1]), ("Functions", .array steps),
    ("Bounds", .array ((pairs.extract 1 pairs.size).map fun ((offset, _), _) => Embed.real offset 6)),
    ("Encode", .array (steps.flatMap fun _ => #[0, 1]))]⟩
  .dict ⟨#[("ShadingType", if ends.size == 4 then 2 else 3), ("ColorSpace", .name space),
    ("Coords", .array (ends.map (Embed.real · 5))), ("Function", .dict function), ("Extend", .array #[.bool true, .bool true])]⟩

/-- How something lies over what is behind it. -/
structure Overlay where
  opacity : Float := 1
  mode : BlendMode := .normal
  /-- What it shows through: the opacity or the brightness of a group, by the number of its object. -/
  mask? : Option (MaskKind × Nat) := none
deriving BEq, Inhabited

/-- The graphics state for that. -/
def Overlay.state (overlay : Overlay) : Dict :=
  let opacity := Embed.real overlay.opacity 3
  let mode := (BlendMode.names.find? (·.2 == overlay.mode)).elim "Normal" (·.1)
  let state : Dict := ⟨#[("ca", opacity), ("CA", opacity), ("BM", .name mode)]⟩
  overlay.mask?.elim state fun (kind, group) =>
    let kind := match kind with | .alpha => "Alpha" | .luminosity => "Luminosity"
    state.insert "SMask" (.dict ⟨#[("S", .name kind), ("G", .ref group 0)]⟩)

/-- What a stream has whose parts are put together in a colour space before they lie over anything. Only `area` shows. -/
def group (space : String) (area : Rectangle) (resources : Object) : Dict :=
  let box := #[area.left, area.low, area.right, area.high].map (Embed.real · 3)
  ⟨#[("Type", .name "XObject"), ("Subtype", .name "Form"), ("BBox", .array box), ("Resources", resources),
    ("Group", .dict ⟨#[("S", .name "Transparency"), ("CS", .name space), ("I", .bool true)]⟩)]⟩

end Pdf.Write
