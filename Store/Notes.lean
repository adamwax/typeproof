/-!
# What the server says in the terminal

People close the terminal, or end the program that reads what the server says. It goes on all the same, so nothing here can fail.
-/

namespace Store

private def write (stream : IO.FS.Stream) (text : String) : BaseIO Unit :=
  discard (do stream.putStr text; stream.flush : IO Unit).toBaseIO

/-- Says something to whoever has started the server. -/
def say (text : String) : BaseIO Unit := do write (← IO.getStdout) text

/-- Adds a line about what has happened, or what went wrong, for whoever looks after the server. -/
def note (what : String) : BaseIO Unit := do write (← IO.getStderr) s!"typeproof: {what}\n"

end Store
