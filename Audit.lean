import LeanOCO
import Lean.Util.CollectAxioms

/-! Reject incomplete proofs and undeclared assumptions in the public theorem API. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`LeanOCO).isPrefixOf name && info.isTheorem && !name.isInternal then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun a => !allowed.contains a
      unless extra.isEmpty do
        throwError "{name} depends on unexpected axioms {extra}"
      count := count + 1
  if count == 0 then throwError "No LeanOCO theorems found"
  logInfo m!"Audited {count} public LeanOCO theorems."
