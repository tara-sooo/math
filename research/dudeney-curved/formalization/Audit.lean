import CurvedDudeney

#print axioms CurvedDudeney.Delta.actual_owner_cutpoints
#print axioms CurvedDudeney.Delta.finite_intrinsic_boundary_all
#print axioms CurvedDudeney.Delta.whole_match_orderIso
#print axioms CurvedDudeney.Delta.firstExit_whole_match
#print axioms CurvedDudeney.Delta.firstExit_whole_match_reversed

#print axioms CurvedDudeney.Delta.finite_jordan_partition
#print axioms CurvedDudeney.Delta.finite_intrinsic_boundary
#print axioms CurvedDudeney.Delta.ordinary_match_off_saturation

#print axioms CurvedDudeney.Delta.taggedSites
#print axioms CurvedDudeney.Delta.taggedSites_real_iff
#print axioms CurvedDudeney.Delta.taggedSites_virtual_iff
#print axioms CurvedDudeney.Delta.taggedSites_link

#print axioms CurvedDudeney.Delta.finite_arc_partition
#print axioms CurvedDudeney.Delta.firstExit_sync

#print axioms CurvedDudeney.Delta.common_four_paths
#print axioms CurvedDudeney.Delta.finiteCutpoints_finite
#print axioms CurvedDudeney.Delta.locked_bundle_survives

#print axioms CurvedDudeney.Delta.nameAt_coverActual
#print axioms CurvedDudeney.Delta.siteWeight_of_sector_sum
#print axioms CurvedDudeney.Delta.componentWeight_balance

#print axioms CurvedDudeney.Delta.cancel_involution
#print axioms CurvedDudeney.Delta.rawTokenMate_allowed
#print axioms CurvedDudeney.Delta.cancel_actual_raw

#print axioms CurvedDudeney.Delta.firstExit_exists
#print axioms CurvedDudeney.Delta.endpoint_exchange_fixed
#print axioms CurvedDudeney.Delta.formalFourPath_exists

#print axioms CurvedDudeney.Delta.residual_contact_closed
#print axioms CurvedDudeney.Delta.genuinePass_total_le_three
#print axioms CurvedDudeney.Delta.pass_bound_of_scores
#print axioms CurvedDudeney.Delta.coverFromComponents_correct
#print axioms CurvedDudeney.Delta.congruent_slot_component
#print axioms CurvedDudeney.Delta.actualMetric_from_rows
#print axioms CurvedDudeney.Delta.witnessFromActualRows
#print axioms CurvedDudeney.Delta.raw_rewrite_from_local
#print axioms CurvedDudeney.Delta.rank_visible_from_actual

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
