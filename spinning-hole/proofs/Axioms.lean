import BlackHole

/-! What the proofs rest on. Each has to rest on nothing but what all of Lean's mathematics does. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut many : Nat := 0
  for (name, info) in env.constants.toList do
    if (`BlackHole).isPrefixOf name && !name.isInternal then
      if let .thmInfo _ := info then
        many := many + 1
        for a in ← liftCoreM (collectAxioms name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{name} rests on {a}"
  if many < 15 then throwError "only {many} proofs were found"
  logInfo m!"{many} proofs rest on nothing of their own."
