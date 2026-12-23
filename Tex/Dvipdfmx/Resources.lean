import Tex.Dvipdfmx.Reader

/-!
# Dictionaries that macros add to
-/

namespace Tex.Dvipdfmx

open Engine (TexM)
open Pdf (Dict)

/-- Adds entries to a dictionary, where new ones replace those with the same key. -/
def addEntries (dict more : Dict) : Dict := more.entries.foldl (init := dict) fun dict (key, value) => dict.insert key value

/-- Adds entries to a dictionary, and also to the dictionaries that both have under the same key. -/
partial def mergeEntries (dict more : Dict) : Dict :=
  more.entries.foldl (init := dict) fun dict (key, value) =>
    match dict.get key, value with
    | .dict known, .dict value => dict.insert key (.dict (mergeEntries known value))
    | _, _ => dict.insert key value

/-- The dictionary that an object with a name is, given its number. -/
private def dictOf? (number : Nat) : TexM (Option (String × Dict)) := do
  return (← specials).objects.fold (init := none) fun found? name object =>
    if object.number != number then found? else match object.meaning with
      | .object (.dict entries) => some (name, entries)
      | _ => found?

/-- Adds to the resources of a page. Where one side has a dictionary itself and the other refers to one, all of it goes into the
latter, to which macros can add even more. -/
def addResources (resources more : Dict) : TexM Dict := do
  let mut resources := resources
  for (category, value) in more.entries do
    let into (number : Nat) (entries : Dict) : TexM Bool := do
      let some (name, known) ← dictOf? number | return false
      changeSpecials fun state => { state with objects := state.objects.modify name fun object =>
        { object with meaning := .object (.dict (addEntries known entries)) } }
      return true
    resources ← match resources.get category, value with
      | .dict known, .dict entries => pure (resources.insert category (.dict (addEntries known entries)))
      | .ref number _, .dict entries => do
        pure (if ← into number entries then resources else resources.insert category value)
      | .dict known, .ref number _ => do
        discard (into number known)
        pure (resources.insert category value)
      | _, _ => pure (resources.insert category value)
  return resources

/-- Adds to the resources of the page or form. -/
def useResources (entries : Dict) : TexM Unit := do
  let resources ← addResources (← specials).resources entries
  changeSpecials ({ · with resources })

end Tex.Dvipdfmx
