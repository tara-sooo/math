import CurvedDudeney

open CurvedDudeney

#check (Beta.certifiedSkeleton : CertifiedSkeletonConstruction)
#check (Beta.certifiedWholeArcPartition : CertifiedWholeArcPartition)
#check (Gamma.certifiedSevenRigidity : EnumerationFree.CertifiedSevenRigidity)

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`CurvedDudeney.Beta.certifiedSkeleton, `CurvedDudeney.Beta.finiteClosureGaps,
    `CurvedDudeney.Beta.closureDecomposition, `CurvedDudeney.Beta.residualPorts_count,
    `CurvedDudeney.Beta.residualAdded_pos_of_infinite, `CurvedDudeney.Beta.certifiedWholeArcPartition,
    `CurvedDudeney.Gamma.certifiedSevenRigidity]
  for name in roots do
    unless (← getEnv).contains name do
      throwError "Missing axiom audit root: {name}"
    let dependencies ← Lean.collectAxioms name
    for axiomName in dependencies do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom dependency: {name} -> {axiomName}"
    logInfo m!"{name} depends on axioms: {dependencies}"
