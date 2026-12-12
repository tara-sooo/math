import CurvedDudeney.Direct.Skeleton
import Lean.Util.CollectAxioms

/-! Audit the geometric bridge separately from the abstract direct reduction. -/

open Lean Elab Command CurvedDudeney.Direct in
run_cmd do
  let roots := #[``Carrier.incidence, ``Carrier.exterior_returns, ``Carrier.stop_triple,
    ``Carrier.straight_boundary, ``Carrier.straight_angle, ``Carrier.stop_injective,
    ``Carrier.cuts_le_triples, ``Carrier.cuts_le_three, ``Carrier.local_cuts]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency of {name} on {dep}"
    logInfo m!"{name} depends on {deps}"
