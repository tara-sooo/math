import CurvedDudeney

#print axioms CurvedDudeney.Alpha.straighten_arc
#print axioms CurvedDudeney.Alpha.jordanPiece_image
#print axioms CurvedDudeney.Alpha.smallExclusion
#print axioms CurvedDudeney.Alpha.jordanPieceTopology
#print axioms CurvedDudeney.Beta.exclude_three_certified
#print axioms CurvedDudeney.Gamma.actual_word_transport
#print axioms CurvedDudeney.Delta.generatedModels_complete
#print axioms CurvedDudeney.Delta.rank_visible_of_projection
#print axioms CurvedDudeney.Epsilon.checkerSound
#print axioms CurvedDudeney.Epsilon.sample273_finiteClaim
#print axioms CurvedDudeney.Zeta.pathRay_step
#print axioms CurvedDudeney.Zeta.physicalPhase_direction
#print axioms CurvedDudeney.Zeta.exterior_direction
#print axioms CurvedDudeney.Zeta.same_group_pathHand
#print axioms CurvedDudeney.Zeta.physicalPhase_motion
#print axioms CurvedDudeney.Zeta.motion_mem_of_rational
#print axioms CurvedDudeney.Zeta.groupOffset_exists
#print axioms CurvedDudeney.Zeta.certifiedPhaseData
#print axioms CurvedDudeney.Zeta.certifiedProjectionData
#print axioms CurvedDudeney.Zeta.certifiedEvent
#print axioms CurvedDudeney.Zeta.certifiedEvent_of_incidence
#print axioms CurvedDudeney.Zeta.passCarrier_retainedEdge
#print axioms CurvedDudeney.Zeta.passLeafLink_of_fixedPass
#print axioms CurvedDudeney.Zeta.physicalPhase_motion_iff
#print axioms CurvedDudeney.Zeta.pathPhase_rational
#print axioms CurvedDudeney.Zeta.certifiedPhaseData_of_orientation
#print axioms CurvedDudeney.Zeta.ChartLeafData.control_of_passPaths
#print axioms CurvedDudeney.Zeta.certifiedEvent_of_passPaths
#print axioms CurvedDudeney.Zeta.realCyclotomic_obstruction
#print axioms CurvedDudeney.Zeta.projection_contradiction_diagram
#print axioms CurvedDudeney.Zeta.projection_contradiction_of_directionControl
#print axioms CurvedDudeney.Eta.upper
#print axioms CurvedDudeney.sharedCheckerSound
#print axioms CurvedDudeney.mem_actualOwners
#print axioms CurvedDudeney.GeneratorPlan.mem
#print axioms CurvedDudeney.TaggedRewrite.erase
#print axioms CurvedDudeney.ProjectionProvenance.toActual
#print axioms CurvedDudeney.projection_contradiction_certified
#print axioms CurvedDudeney.Gamma.circular_of_ordered_root_fixed
#print axioms CurvedDudeney.certifiedEvent_of_bridges
#print axioms CurvedDudeney.certifiedRay_from_incidence
#print axioms CurvedDudeney.assemble_v2
#print axioms CurvedDudeney.dissection_iff
#print axioms CurvedDudeney.exclude_three
#print axioms CurvedDudeney.assemble
#print axioms CurvedDudeney.assemble_arbitrary
#print axioms Schoenflies.jordan_curve_theorem
#print axioms Schoenflies.jordan_schoenflies_of_homeomorph

#print axioms CurvedDudeney.Gamma.infinite
#print axioms CurvedDudeney.Zeta.finite
#print axioms CurvedDudeney.FiniteWitness.metric
#print axioms CurvedDudeney.rawPairing_smoke
#print axioms CurvedDudeney.rawPairing_rejectFixed
#print axioms CurvedDudeney.rawDual_smoke

/- Audit every declaration belonging to an imported first-party module.
The module index also selects generated declaration names. The API is
pinned to Lean 4.32.2 (Lean.Util.CollectAxioms). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let names := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := mods[idx.toNat]!
      if modName.toString.startsWith "CurvedDudeney" then name :: acc else acc
    | none => acc) ([] : List Name)
  if names.isEmpty then
    throwError "No first-party declarations found"
  let allow := ["propext", "Classical.choice", "Quot.sound"]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless allow.contains ax.toString do
        throwError "Unexpected dependency: {name} -> {ax}"
  logInfo m!"FIRST_PARTY_AXIOM_AUDIT_OK: {names.length} declarations"
