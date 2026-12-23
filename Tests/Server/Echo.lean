import Net.Http

namespace Tests.Server

open Net Net.Http
open Std.Async

/-- The largest message and body the echo server accepts, small enough to test going over it. -/
private def echoLimit : Nat := 1024 * 1024

private def echoHandler : Http.Handler := fun head => do
  match head.uri.path.toDecodedSegments with
  | #["socket"] =>
    return .openSocket echoLimit
      (fun connection => return fun
        | .text content => connection.sendText content
        | .binary content => connection.send content)
      (fun _ => pure ())
  | #["echo"] => return .readBody echoLimit fun body => return .ofBytes "application/octet-stream" body
  | #["broken"] => throw <| .userError "broken on purpose"
  | #["large"] => return .respond (.ofBytes "application/octet-stream" ⟨Array.replicate 5000000 7⟩)
  | _ => return .respond (.text "hello\n")

/-- Echoes messages and bodies on a free port, which it prints, until the process is killed. -/
def echo : IO Unit := do
  let server ← Http.listen (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  let stdout ← IO.getStdout
  stdout.putStrLn s!"{(← server.getSockName).port}"
  stdout.flush
  (Http.serve server echoHandler (← IO.mkRef false)).block

end Tests.Server
