import Tests.Web.Check
import Tests.Web.Browser
import Web.Dom

open Web

namespace WebTests

/-- What the browser should show for a description, in the format of `Browser.markup`. -/
partial def expected : Html Unit → String
  | .text content => content
  | .lasting _ _ _ make => expected (make ())
  | .element tag _ attributes children =>
    let settings := attributes.foldl (init := []) fun settings item =>
      match item with
      | .attribute name value => Browser.insertSetting name value settings
      | .property name value =>
        let shown := Browser.showValue value
        if shown == "" || shown == "false" then settings
        else Browser.insertSetting s!".{name}" shown settings
      | .style name value =>
        if value == "" then settings else Browser.insertSetting s!"~{name}" value settings
      | _ => settings
    let listeners := (attributes.toList.filterMap fun
      | .on kind _ => some (EventKind.ctorIdx kind)
      | _ => none).mergeSort
    let listening := if listeners.isEmpty then "" else s!" on={listeners}"
    let shownSettings := String.join (settings.map fun (name, value) => s!" {name}={value}")
    s!"<{tag}{shownSettings}{listening}>{String.join (children.map expected).toList}</{tag}>"

def randomAttributes : Check (Array (Attribute Unit)) := do
  let choices : Array (Attribute Unit) := #[
    .cls (← pick #["a", "b", "c"]),
    .title (← pick #["x", "y"]),
    .value (← pick #["", "one", "two"]),
    .disabled (← pick #[true, false]),
    .style "top" (← pick #["1px", "2px", ""]),
    .onClick (),
    .onInput fun _ => ()]
  let mut chosen := #[]
  for choice in choices do
    if (← random 0 2) == 0 then chosen := chosen.push choice
  return chosen

partial def randomHtml (depth : Nat) : Check (Html Unit) := do
  if depth == 0 || (← random 0 4) == 0 then
    return .text (← pick #["", "one", "two", "three"])
  let count ← random 0 6
  let start ← random 0 4
  let mut children := #[]
  for index in [0:count] do
    let child ← randomHtml (depth - 1)
    children := children.push (if (← random 0 3) == 0 then child else child.keyed s!"{start + index}")
  if (← random 0 2) == 0 then
    children := children.reverse
  let tag ← pick #["div", "span", "svg"]
  let whole : Html Unit := .element tag "" (← randomAttributes) children
  return if count % 3 == 1 then .lasting tag "" (expected whole) fun _ => whole else whole

def domTests : Check Unit := do
  for round in [0:60] do
    let first ← randomHtml 4
    let start : Html Unit := .div #[] #[first]
    let (mounted, patch) := (Dom.mount start).run {}
    let mut browser := Browser.runAll {} patch.commands
    browser := browser.run (.insert NodeId.body mounted.node none)
    expect s!"mounted {round}" (browser.markup mounted.node) (expected start)
    let mut mounted := mounted
    let mut nextNode := patch.nextNode
    for step in [0:20] do
      let next : Html Unit := .div #[] #[← randomHtml 4]
      let (patched, patch) := (Dom.patch mounted next).run { nextNode }
      browser := browser.runAll patch.commands
      mounted := patched
      nextNode := patch.nextNode
      expect s!"patched {round}.{step}" (browser.markup mounted.node) (expected next)
      let again := ((Dom.patch mounted next).run { nextNode }).2.commands
      check s!"nothing left to change {round}.{step}" again.isEmpty
    expect s!"no mistakes {round}" browser.mistakes #[]

  let list (keys : List Nat) : Html Unit :=
    .div #[] (keys.map fun key => (Html.textIn "p" #[] s!"{key}").keyed s!"{key}").toArray
  let changes (before after : List Nat) : Nat :=
    let (mounted, patch) := (Dom.mount (list before)).run {}
    ((Dom.patch mounted (list after)).run { nextNode := patch.nextNode }).2.commands.size
  expect "scrolling by a row adds one node and drops one" (changes [1, 2, 3, 4] [2, 3, 4, 5]) 4
  expect "a row in the middle leaves the others alone" (changes [1, 2, 3, 4] [1, 2, 9, 3, 4]) 3
  expect "moving a row to the front is one move" (changes [1, 2, 3, 4] [4, 1, 2, 3]) 1

  let sheets (pages : List Nat) : Html Unit :=
    .div #[] (pages.map fun page => (Html.div #[] #[.node "canvas" #[.paint { viewer := "viewer", edition := 0, page, width := 1, height := 1 }] #[]]).keyed s!"{page}").toArray
  let (mounted, first) := (Dom.mount (sheets [1, 2, 3])).run {}
  let next := ((Dom.patch mounted (sheets [2, 3, 4])).run { nextNode := first.nextNode }).2
  expect "the canvases are known that come and go" (next.pictures.map (·.2.page), next.gone) (#[4], (first.pictures.extract 0 1).map (·.1))

  let field (version said : String) : Html Unit :=
    .div #[] #[.lastingNode "p" version fun _ => (#[], #[.input #[.known "field", .value said, .onClick ()]])]
  let (mounted, patch) := (Dom.mount (field "1" "one")).run {}
  let patched (mounted : Mounted Unit) (html : Html Unit) : Mounted Unit × Nat :=
    let (mounted, { commands, .. }) := (Dom.patch mounted html).run { nextNode := patch.nextNode }
    (mounted, commands.size)
  let (same, count) := patched mounted (field "1" "two")
  expect "what lasts is not made again" count 0
  expect "until it has another version" (patched same (field "2" "two")).2 1
  let some node := mounted.named "field" | check "what is in it can be found" false
  check "and hears of events" (mounted.message .click node .none).isSome
  let typed := (mounted.withValue? node "two").getD default
  expect "what somebody types into it is known" ((patched typed (field "2" "two")).2, (patched typed (field "2" "one")).2) (0, 1)
  check "but only if it is on the page" (mounted.withValue? patch.nextNode "two").isNone

end WebTests
