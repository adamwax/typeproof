import Store.NewPassword

/-! A new password for someone who has forgotten theirs. -/

namespace Setup

open Store
open System (FilePath)

/-- A password with 60 random bits that is easy to pass on. -/
private def makePassword : IO String :=
  return "-".intercalate [← randomLetters 4, ← randomLetters 4, ← randomLetters 4]

/-- Gives someone a new password and returns it, or says why that is not possible. -/
def resetPassword (data : FilePath) (name : String) : ExceptT String IO String := do
  let some accounts ← Accounts.readIn data
    | throw s!"{data} has no accounts of Typeproof. Name another folder with --home or --data."
  unless name ∈ accounts.passwords do throw s!"Nobody has registered with the name {name}."
  let password ← makePassword
  unless ← NewPassword.set data name (← PasswordHash.make password) do
    throw s!"{name} has the old password still, because the server that uses {data} does not react. Stop it and try again."
  return password

end Setup
