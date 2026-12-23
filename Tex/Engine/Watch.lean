import Tex.Engine.Layout

/-!
# Letting others have a word

A job runs for seconds, and meanwhile the process can have something else to do. So the job calls `Env.watch?` every now and then,
at places that it always comes by again, even in a loop without end.
-/

namespace Tex.Engine

private def callWatch (isBetweenCommands : Bool) : Proc Unit := proc do
  untilWatch.set 100
  let some watch := (← env).watch? | return
  if !(← (← watch.get) isBetweenCommands) then
    history.set stopped
    jumpOut

/-- Calls `Env.watch?` if it is time for that. -/
@[inline] def letWatch (isBetweenCommands : Bool) : TexM Unit := do
  let left ← untilWatch.get
  if left != 0 then if left == 1 then callWatch isBetweenCommands else untilWatch.set (left - 1)

end Tex.Engine
