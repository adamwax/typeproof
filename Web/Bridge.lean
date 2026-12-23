import Web.Host

/-! What the browser calls: once to start, and then for every event. -/

namespace Web

initialize host : IO.Ref Host ← IO.mkRef {}

@[export typeproof_start]
def start : IO ByteArray := do
  let (client, commands) := Host.start
  host.set client
  return Command.encode commands

@[export typeproof_dispatch]
def dispatch (event : ByteArray) : IO ByteArray := do
  let some event := Event.decode event | return .empty
  let commands ← host.modifyGet fun client =>
    let (client, commands) := client.step event
    (commands, client)
  return Command.encode commands

end Web
