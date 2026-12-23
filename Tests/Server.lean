import Tests.Server.Bibliographies
import Tests.Server.Compile
import Tests.Server.Echo
import Tests.Server.Editions
import Tests.Server.Hashes
import Tests.Server.Labels
import Tests.Server.Names
import Tests.Server.Previews
import Tests.Server.Staying
import Tests.Server.Storage
import Tests.Server.Watching

open Tests.Server

private def suites : List (String × Checks Unit) := [
  ("hashes", hashes), ("names", names), ("storage", storage), ("watching", watching), ("bibliographies", bibliographies),
  ("editions", editions), ("previews", previews), ("compiling", compiling), ("referring", referring), ("staying", staying)]

/-- Runs all checks, or those that are named, or with `echo` the server that `Tests/Server/protocol.mjs` talks to. -/
def main (args : List String) : IO UInt32 := do
  if args == ["echo"] then
    echo
    return 0
  let chosen := if args.isEmpty then suites else suites.filter (args.contains ·.1)
  let (_, failed) ← (chosen.forM (·.2)).run 0
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
