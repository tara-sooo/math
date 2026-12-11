import CurvedDudeney

open CurvedDudeney

#check (Beta.certifiedSkeleton : CertifiedSkeletonConstruction)
#check (Beta.certifiedWholeArcPartition : CertifiedWholeArcPartition)
#check (Gamma.certifiedSevenRigidity : EnumerationFree.CertifiedSevenRigidity)

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`Beta.certifiedSkeleton, `Beta.finiteClosureGaps,
    `Beta.closureDecomposition, `Beta.residualPorts_count,
    `Beta.residualAdded_pos_of_infinite, `Beta.certifiedWholeArcPartition,
    `Gamma.certifiedSevenRigidity]
  for name in roots do
    let dependencies ← Lean.collectAxioms name
    for axiomName in dependencies do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom dependency: {name} -> {axiomName}"
    logInfo m!"{name} depends on axioms: {dependencies}"
