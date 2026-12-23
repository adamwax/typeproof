import Biber.Regex

/-!
# Texts without markup

Entries are sorted by texts without macros, and labels are made from them.
-/

namespace Biber.Plain

/-- Turns ties into spaces, except for one at the start and those that are accents. -/
def withoutTies (text : String) : String :=
  .ofList (go text.toList)
where
  go : List Char → List Char
    | '\\' :: rest => '\\' :: go rest
    | c :: '~' :: rest => c :: ' ' :: go rest
    | c :: rest => c :: go rest
    | [] => []

/-- Leaves out macros with names. What they are for stays. -/
def withoutMacros (text : String) : String :=
  let rec go (rest : List Char) (result : String) (fuel : Nat) : String :=
    match fuel, rest with
    | 0, _ | _, [] => result
    | fuel + 1, c :: rest =>
      if c == '\\' && rest.head?.any Char.isAlpha then go (rest.dropWhile Char.isAlpha) result fuel
      else go rest (result.push c) fuel
  go text.toList "" text.length

end Biber.Plain
