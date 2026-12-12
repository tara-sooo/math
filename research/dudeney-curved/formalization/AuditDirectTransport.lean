import CurvedDudeney.Direct.FlagTransport
import Lean.Util.CollectAxioms

/-! Check limiting endpoint transport independently of the older polygon results. -/

open Lean Elab Command CurvedDudeney.Direct.Carrier in
run_cmd do
  let roots := #[``kept_other, ``kept_switch, ``Assignment.same_fiber,
    ``Assignment.track_limit, ``Assignment.gap_kept, ``Assignment.leg_end]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency of {name} on {dep}"
    logInfo m!"{name} depends on {deps}"
