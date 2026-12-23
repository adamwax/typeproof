import Tests.Web.Commenting
import Tests.Web.Versions

/-! Everybody has one colour, wherever the page shows it. -/

open Web Collab

namespace WebTests

/-- Whose colours the page shows, as far as it says that, and which ones these are. -/
private partial def inks (session : Session) (node : NodeId := NodeId.body) (colours : List (String × String) := []) :
    List (String × String) :=
  match session.browser.nodes[node]? with
  | none => []
  | some { settings, children, .. } =>
    let colours := settings.filter (·.1.startsWith "~--of-") ++ colours
    let own := (settings.lookup "~--person").toList.map fun value =>
      let who := ((settings.lookup "title").getD (session.words node)).splitOn " " |>.headD ""
      match ((value.dropPrefix "var(").dropSuffix ")").copy.splitOn ", " with
      | [name, first] => (who, (colours.lookup s!"~{name}").getD first)
      | _ => (who, value)
    own ++ children.toList.flatMap (inks session · colours)

private def shownOnce (session : Session) : List (String × String) :=
  ((inks session).eraseDups.toArray.qsort fun one other => one.1 < other.1).toList

def colourTests : Check Unit := do
  let colour (index : Nat) : String := s!"#{Palette.hexDigits (Palette.people.toArray.getD index 0) 6}"
  let names := ["ada", "maria", "sofiene"]
  expect "the first choice of these three is the same" (names.map firstColour) [7, 7, 7]
  let paper := Letter.post
  let paper := { paper with
    members := names.map ({ user := ·, role := .owner })
    docs := paper.docs.modify "d1" fun document => rewrite document { author := "sofiene", session := "s", time := 1 } "Dear" "Dearest" }
  let place (words : String) : Span := Letter.spanOf (((paper.docs["d1"]?).getD default).text.toString) words
  let at_ (caret : Nat) : Option Presence := some { doc := some "d1", caret := some caret }
  let session := ((openThesis paper).send "maria" (at_ 4)).send "sofiene" (at_ 9)
  let session := (session.comment "maria" "m" "m" (.start "d1" 1 (place "editor") "Who is that?")).comment "ben" "b" "b"
    (.start "d1" 1 (place "lemma") "Which one?")
  let session := (session.remote "sofiene" "d1" [.retain (place "second").start, .insert "very "] (.suggest "s" false [])).settle
  let session := (Letter.say session "first" "Is there another one?").settle
  let everywhere := [("", colour 6), ("ada", colour 7), ("ben", colour 4), ("maria", colour 1), ("sofiene", colour 6)]
  expect "letters, carets, comments and suggestions of somebody have the same colour" (shownOnce session) everywhere
  let versions := (openVersions (session.write "x").settle).settle
  expect "and so do their versions" ((shownOnce versions).filter (·.1.length > 1)) (everywhere.filter fun (name, _) => name ∉ ["", "ben"])
  let members := (session.click "Share").settle
  expect "and they in the list of members" ((shownOnce members).filter (·.1.length == 1))
    [("A", colour 7), ("M", colour 1), ("S", colour 6)]
  let left := (session.announce (.colours (coloursOf ["ada", "sofiene"]))).settle
  expect "whoever has left has the colour that they would choose" (shownOnce left)
    [("", colour 1), ("ada", colour 7), ("ben", colour 4), ("maria", colour 7), ("sofiene", colour 1)]
  for session in [session, versions, members, left] do
    expect "no mistakes with colours" session.browser.mistakes #[]

end WebTests
