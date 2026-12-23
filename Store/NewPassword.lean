import Store.Accounts

/-!
A new password for someone who has forgotten theirs. Only a program on the computer of the server can set one, never a
request over the network. While the server runs, the accounts are its own, so the program leaves the password in a file, and
the server looks for that file every second.
-/

namespace Store.NewPassword

open Collab (UserId encode decode)
open System (FilePath)

private def file (data : FilePath) : FilePath :=
  data / "new-password"

/-- What waits for the server that keeps everything in the folder `data`. -/
def waiting? (data : FilePath) : IO (Option (UserId × PasswordHash)) := do
  unless ← (file data).pathExists do return none
  return decode (← IO.FS.readBinFile (file data))

/-- Tells the program that the server has done what it could. -/
def remove (data : FilePath) : IO Unit :=
  Disk.remove (file data)

/-- How long a server may take, in seconds. -/
private def patience : Nat := 10

/-- Sets a new password, through the server if there is one that uses the folder. Returns whether it is set. -/
def set (data : FilePath) (user : UserId) (password : PasswordHash) : IO Bool := do
  match ← Disk.lock? data with
  | some lock =>
    let accounts ← Accounts.openIn data
    discard <| accounts.change (.setPassword user password)
    accounts.close
    lock.unlock
  | none =>
    Disk.replace (file data) (encode (user, password))
    for _ in [0:20 * patience] do
      unless ← (file data).pathExists do break
      IO.sleep 50
    remove data
  return (← Accounts.readIn data).any (·.passwords[user]? == some password)

end Store.NewPassword
