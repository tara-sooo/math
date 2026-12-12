import CurvedDudeney.Direct
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of every imported theorem in
the direct route, including private helper theorems. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`CurvedDudeney.Direct.Physical.exterior_returns,
    `CurvedDudeney.Direct.Lines.Compatible.finite_returns,
    `CurvedDudeney.Direct.Lines.Compatible.six_or_seven,
    `CurvedDudeney.Direct.Straight.Pairing.ends,
    `CurvedDudeney.Direct.Matching.cuts_le_branches,
    `CurvedDudeney.Direct.DiskCount.alternatives,
    `CurvedDudeney.Direct.ShortEndpoint.extraFB,
    `CurvedDudeney.Direct.SmallNorm.lowerBound]
  let mut checked : NameSet := {}
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    unless (`CurvedDudeney.Direct).isPrefixOf modName do continue
    for decl in modData.constants do
      unless decl.isTheorem do continue
      let deps ← collectAxioms decl.name
      for dep in deps do
        unless allowed.contains dep do
          throwError "Unexpected dependency of {decl.name} on {dep}"
      checked := checked.insert decl.name
      if roots.contains decl.name then logInfo m!"{decl.name} depends on {deps}"
  for name in roots do
    unless checked.contains name do throwError "Missing audit root {name}"
  logInfo m!"Checked {checked.size} theorem declarations including generated helpers"
