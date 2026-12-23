import Lean.Elab.Command
import Collab
import Collab.Document.Suggestions
import Collab.Network.Ends
import Git.ReadBack
import Pdf
import Store

/-!
Everything in `Collab`, `Git`, `Pdf` and `Store` rests on Lean's own three axioms. The build fails on a `sorry`, a new axiom, or a
proof that trusts compiled code.
-/

open Lean Elab Command

run_cmd
  let header := (← getEnv).header
  for module in header.moduleNames, data in header.moduleData do
    unless [`Collab, `Git, `Pdf, `Store].any (·.isPrefixOf module) do continue
    for name in data.constNames do
      let axioms ← liftCoreM (collectAxioms name)
      let extra := axioms.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless extra.isEmpty do logError m!"{name} depends on {extra}"
