import Tests.Web.Check
import Web.Palette

open Web

namespace WebTests

/-- Relative luminance as WCAG 2 defines it. -/
def luminance (ink : Ink) : Float :=
  let channel (value : Nat) : Float :=
    let share := value.toFloat / 255
    if share ≤ 0.04045 then share / 12.92 else ((share + 0.055) / 1.055).pow 2.4
  0.2126 * channel (ink / 65536) + 0.7152 * channel (ink / 256 % 256) + 0.0722 * channel (ink % 256)

def contrast (a b : Ink) : Float :=
  let (a, b) := (luminance a, luminance b)
  (max a b + 0.05) / (min a b + 0.05)

def paletteTests : Check Unit := do
  for (theme, palette) in [("light", Palette.light), ("dark", Palette.dark)] do
    let readable (name : String) (text ground : Ink) (least : Float) : Check Unit :=
      check s!"{theme}: {name} is readable" (contrast text ground ≥ least) fun _ =>
        s!"{contrast text ground} is below {least}"
    for (name, ground) in [("sheet", palette.sheet), ("chrome", palette.chrome), ("touched", palette.touched)] do
      readable s!"ink on {name}" palette.ink ground 7
      readable s!"muted on {name}" palette.muted ground 4.5
      readable s!"brass text on {name}" palette.brassText ground 4.5
      readable s!"error on {name}" palette.error ground 4.5
      readable s!"warning on {name}" palette.warning ground 4.5
      readable s!"success on {name}" palette.success ground 4.5
    readable "the compile button" palette.onBrass palette.brass 4.5
    for (name, ink) in [("command", palette.command), ("keyword", palette.keyword), ("math", palette.math),
        ("reference", palette.reference), ("symbol", palette.symbol), ("verbatim", palette.verbatim)] do
      for (place, ground) in [("sheet", palette.sheet), ("current line", palette.currentLine),
          ("selection", palette.selection), ("match", palette.match_), ("tint", palette.tint), ("gone", palette.gone),
          ("a gone line", palette.goneLine), ("added", palette.added), ("an added line", palette.addedLine)] do
        readable s!"{name} on {place}" ink ground 4.5
    readable "comments" palette.comment palette.sheet 4.5
    readable "the line under words with a comment" palette.tintLine palette.tint 3
  for person in Palette.people.toArray do
    check s!"white on {Palette.hexDigits person 6} is readable" (contrast 0xFFFFFF person ≥ 4.5) fun _ =>
      s!"{contrast 0xFFFFFF person}"
  -- Whoever does not get their first colour gets the next one in this row. The most similar ones are less than 40 apart.
  for (one, next) in Collab.colourRow.zip (Collab.colourRow.drop 1 ++ Collab.colourRow.take 1) do
    let part (colour shift : Nat) : Float := (Palette.people.toArray.getD colour 0 / shift % 256).toFloat
    let apart := ([65536, 256, 1].foldl (fun sum shift => sum + (part one shift - part next shift) ^ 2) 0).sqrt
    check s!"colours {one} and {next} are easy to tell apart" (apart ≥ 150) fun _ => s!"{apart}"
  let crowd := Collab.coloursOf ((List.range 24).map fun index => s!"p{index}")
  for colour in Collab.colourRow do
    expect s!"three of 24 members have colour {colour}" (crowd.countP (·.2 == colour)) 3

end WebTests
