import Net.Peer
import Tests.Server.Check

/-! Tests that the watchdog lets go of connections that have ended. -/

namespace Tests.Server

def watching : Checks Unit := do
  let dog ← Net.Watchdog.start
  let ended ← IO.mkRef 0
  let open_ ← IO.mkRef 0
  let forget ← dog.add fun _ => ended.modify (· + 1)
  discard <| dog.add fun _ => open_.modify (· + 1)
  forget
  checkSoon "the watchdog checks an open connection" (return (← open_.get) > 0)
  checkEq "the watchdog forgets a connection that has ended" (← ended.get) 0

end Tests.Server
