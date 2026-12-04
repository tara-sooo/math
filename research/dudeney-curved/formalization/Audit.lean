import CurvedDudeney
import CurvedDudeney.Gamma.RoundTwoImpl
import CurvedDudeney.Gamma.ExchangeR2
import CurvedDudeney.Gamma.TerminalR2
import CurvedDudeney.Gamma.RootTimesR2

#print axioms CurvedDudeney.Gamma.hitTimes_complete
#print axioms CurvedDudeney.Gamma.rootVisitTimes_of_phaseDense
#print axioms CurvedDudeney.Gamma.actual_first_return_words
#print axioms CurvedDudeney.Gamma.branchParameterOfExchange_order
#print axioms CurvedDudeney.Gamma.branchParameterOfExchange_actual

#print axioms CurvedDudeney.Gamma.arc_no_three_arms
#print axioms CurvedDudeney.Gamma.arc_two_arms_not_endpoint
#print axioms CurvedDudeney.Gamma.normal_segment_point_open
#print axioms CurvedDudeney.Gamma.actual_cut_normals_impossible

#print axioms CurvedDudeney.Gamma.suppression_path_image
#print axioms CurvedDudeney.Gamma.circular_of_branch_vertices
#print axioms CurvedDudeney.Gamma.motionDet_trans
#print axioms CurvedDudeney.Gamma.word_det
#print axioms CurvedDudeney.Gamma.ordered_return_det_word
#print axioms CurvedDudeney.Gamma.isometry_rotation_form
#print axioms CurvedDudeney.Gamma.reflection_square_of_fixed
#print axioms CurvedDudeney.Gamma.ordered_return_not_two_translations
#print axioms CurvedDudeney.Gamma.ordered_swapped_endpoints
#print axioms CurvedDudeney.Gamma.circular_of_increasing_ordered_return

#print axioms CurvedDudeney.Gamma.degree_excess
#print axioms CurvedDudeney.Gamma.degree_two_whole
#print axioms CurvedDudeney.Gamma.actual_word_exists
#print axioms CurvedDudeney.Gamma.ordered_return_words_even
#print axioms CurvedDudeney.Gamma.arc_self_isometry_square
#print axioms CurvedDudeney.Gamma.ordered_return_swapped
#print axioms CurvedDudeney.Gamma.internal_gap_two_distinct_charges
#print axioms CurvedDudeney.Gamma.actual_normal_crossing
#print axioms CurvedDudeney.Gamma.actual_distinct_cut_normals_impossible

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
