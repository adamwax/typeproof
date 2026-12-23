import Font.OpenType.Identifiers
import Std.Data.HashMap

/-!
# Fonts in the places of others

Documents ask for fonts that come with Windows, macOS or Linux and that TeX Live doesn't have. It has others for their places. The Latin
letters of most have the same widths, so all lines break where they should. Chinese characters, kana and Hangul are as wide as they are
high in nearly every font. For them, these are the fonts that `ctex` takes on Linux, which have the characters of all these languages.
Before 2026, those were the fonts of the package `fandol`. Japanese has its own, because it writes many characters in another way.

Arabic, Persian and Hebrew fonts have widths of their own, and a text in them can take a third more room than in others. These are the
ones that look alike and make lines of nearly the same length. A font for Latin letters that has others besides can need another one for
these: Tinos has all of Times New Roman but its Arabic letters.
-/

namespace Font.OpenType

/-- A font that can take the place of a family that isn't in TeX Live. -/
structure StandIn where
  missing : String
  present : String
  /-- The only script that it does this for, by its name in OpenType. -/
  script? : Option Tag := none
deriving BEq, Repr

/-- What to tell the author about it. -/
def StandIn.notice (standIn : StandIn) : String := s!"{standIn.missing} isn't installed, so {standIn.present} is used instead"

/-- What can take the place of each family, the best font first. A line has the fonts, after `for` the only script that they are for if
there is one, and then all the families that they stand for. Lines for one script come before those for all others. -/
def standIns : Thunk (Array StandIn) := .mk fun _ =>
  ((include_str "stand-ins.txt").splitOn "\n").toArray.flatMap fun line => match line.splitOn ": " with
    | [present, missing] =>
      let (present, script?) := match present.splitOn " for " with
        | [present, script] => (present, some (tag script))
        | _ => (present, none)
      (missing.splitOn ", ").toArray.flatMap fun missing =>
        (present.splitOn ", ").toArray.map ({ missing, present := ·, script? })
    | _ => #[]

/-- What a name can end in for a style, and what the style is after the slash in a name for XeTeX. A family here only has one bold weight. The
short ones are from the names of files. -/
private def styleEndings : List (String × String) := [
  ("semibold", "B"), ("demibold", "B"), ("extrabold", "B"), ("bold", "B"), ("heavy", "B"), ("black", "B"), ("w6", "B"), ("bd", "B"), ("b", "B"),
  ("italic", "I"), ("oblique", "I"), ("iranic", "I"), ("it", "I"), ("i", "I"), ("bi", "BI"), ("z", "BI"), ("extralight", ""),
  ("demilight", ""), ("semilight", ""), ("light", ""), ("thin", ""), ("regular", ""), ("normal", ""), ("medium", ""), ("w3", ""),
  ("mt", ""), ("ps", "")]

/-- A name as it is compared: `Noto Serif CJK SC Bold` is called `NotoSerifCJKsc-Bold`, too. -/
private def plainName (name : String) : String :=
  .ofList (name.toLower.toList.filter (![' ', '-', '_'].contains ·))

private def standInsFor : Thunk (Std.HashMap String (Array StandIn)) := .mk fun _ =>
  standIns.get.foldl (init := {}) fun known standIn => known.alter (plainName standIn.missing) fun others? => (others?.getD #[]).push standIn

/-- The fonts that can take the place of one, and the style that its name has besides that of a family. -/
partial def standInsFor? (name : String) : Option (Array StandIn × String) :=
  go (plainName name) ""
where
  go (name style : String) : Option (Array StandIn × String) :=
    match standInsFor.get[name]? with
    | some standIns => some (standIns, style)
    | none => styleEndings.findSome? fun (ending, more) => do
      let name ← name.dropSuffix? ending
      go name.copy (style ++ more)

end Font.OpenType
