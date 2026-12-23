import Collab.Message

/-! Where an address leads. -/

namespace Web

open Collab

/-- What an address can ask for, besides the list of projects. -/
inductive Destination where
  | project (id : ProjectId)
  /-- A project that someone shares with a link, by the secret in it. Browsers do not send this part of an address to
  any server, so the secret does not end up in anyone's log. -/
  | invitation (secret : String)
  /-- The page about the account of whoever is signed in. -/
  | account
deriving BEq, Repr, Inhabited

namespace Destination

/-- The part of the address from the `#` on. -/
def fragment : Destination → String
  | .project id => s!"#{id}"
  | .invitation secret => s!"#join/{secret}"
  | .account => "#account"

def ofFragment (fragment : String) : Option Destination :=
  match (fragment.dropWhile (· == '#')).copy with
  | "" => none
  | "account" => some .account
  | words => some (((words.dropPrefix? "join/").map (.invitation ·.copy)).getD (.project words))

end Destination

end Web
