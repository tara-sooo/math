import CurvedDudeney

#print axioms CurvedDudeney.Alpha.straighten_arc
#print axioms CurvedDudeney.Alpha.jordanPiece_image
#print axioms CurvedDudeney.Alpha.smallExclusion
#print axioms CurvedDudeney.Alpha.jordanPieceTopology
#print axioms CurvedDudeney.Beta.exclude_three_certified
#print axioms CurvedDudeney.Beta.skeletonFromList
#print axioms CurvedDudeney.Beta.skeleton_of_finite_straightKeys
#print axioms CurvedDudeney.Beta.actual_phaseCore_nonempty
#print axioms CurvedDudeney.Beta.orderedAttachment_of_material
#print axioms CurvedDudeney.Beta.material_order_fields
#print axioms CurvedDudeney.Beta.gapAdjacent_actual
#print axioms CurvedDudeney.Beta.localCharge_conflict
#print axioms CurvedDudeney.Beta.maximal_segment_in_compact
#print axioms CurvedDudeney.Beta.maximalStraight_extension
#print axioms CurvedDudeney.Beta.marked_straight_reachable
#print axioms CurvedDudeney.Beta.ordinary_local_frontier
#print axioms CurvedDudeney.Beta.ordinary_straightGerm
#print axioms CurvedDudeney.Beta.ordinary_straightReach_iff
#print axioms CurvedDudeney.Beta.skeleton_of_finite_keys_outer
#print axioms CurvedDudeney.Beta.finite_large_interval_images
#print axioms CurvedDudeney.Beta.finite_exceptional_intervals
#print axioms CurvedDudeney.Beta.ray_eventually_avoids_points
#print axioms CurvedDudeney.Beta.actualMatchMate_involution
#print axioms CurvedDudeney.Beta.actualMatchMate_transport
#print axioms CurvedDudeney.Beta.flag_periodic_holonomy
#print axioms CurvedDudeney.Beta.active_triple_count
#print axioms CurvedDudeney.Beta.rank_from_active_triples
#print axioms CurvedDudeney.Beta.parameter_range_interval
#print axioms CurvedDudeney.Beta.attachment_interval_from_graph
#print axioms CurvedDudeney.Beta.endpointMatch_from_graph
#print axioms CurvedDudeney.Beta.maximalStraight_same_of_overlap
#print axioms CurvedDudeney.Beta.finite_long_maximal_in_chart
#print axioms CurvedDudeney.Beta.phaseCore_ordinary_iff
#print axioms CurvedDudeney.Beta.intrinsicInterval
#print axioms CurvedDudeney.Beta.intervalGap_exists
#print axioms CurvedDudeney.Beta.intervalGap_unique
#print axioms CurvedDudeney.Beta.intervalGap_size_finite
#print axioms CurvedDudeney.Beta.intervalGap_finite_of_transport
#print axioms CurvedDudeney.Beta.MaterialIntervalInput.toMaterialGraph
#print axioms CurvedDudeney.Beta.MaterialIntervalInput.twoPartitions_of_cover
#print axioms CurvedDudeney.Beta.MaterialIntervalInput.partitionDisjoint_of_order
#print axioms CurvedDudeney.Beta.departure_of_involutions
#print axioms CurvedDudeney.Beta.endpointCircuitsOfUniqueGaps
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
