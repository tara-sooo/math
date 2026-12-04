import CurvedDudeney
import CurvedDudeney.Alpha.Incidence
import CurvedDudeney.Alpha.GermMatch

#print axioms CurvedDudeney.Alpha.arcPrefix_extend_closed
#print axioms CurvedDudeney.Alpha.actualGerm_neighbor
#print axioms CurvedDudeney.Alpha.actualGerm_partner
#print axioms CurvedDudeney.Alpha.allOwners_localSectors
#print axioms CurvedDudeney.Alpha.sameGerm_of_local_subset
#print axioms CurvedDudeney.Alpha.sameGerm_of_local_boundary
#print axioms CurvedDudeney.Alpha.interior_boundary_other_owner
#print axioms CurvedDudeney.Alpha.actualMarks_isolated

#print axioms CurvedDudeney.Alpha.exitAngle_exists
#print axioms CurvedDudeney.Alpha.localSector_of_exits
#print axioms CurvedDudeney.Alpha.motionDet_sign
#print axioms CurvedDudeney.Alpha.motion_exitDet
#print axioms CurvedDudeney.Alpha.motion_reversed_exitDet
#print axioms CurvedDudeney.Alpha.firstExit_sameGerm

#print axioms CurvedDudeney.Alpha.sourceTriples_le_one
#print axioms CurvedDudeney.Alpha.actualIncidence_cutExtraction
#print axioms CurvedDudeney.Alpha.actualIncidenceGeometry_of_sectors
#print axioms CurvedDudeney.Alpha.outer_owner_count
#print axioms CurvedDudeney.Alpha.actualIncidence_budget
#print axioms CurvedDudeney.Alpha.interiorTriple_iff_secondEndpoint
#print axioms CurvedDudeney.Alpha.boundaryGerms_exists
#print axioms CurvedDudeney.Alpha.boundaryGerms_firstExits
#print axioms CurvedDudeney.Alpha.actualTwoCuts
#print axioms CurvedDudeney.Alpha.actualMarkFinset_exact
#print axioms CurvedDudeney.Alpha.actualTripleFinset_card_le_two
#print axioms CurvedDudeney.Alpha.ordinary_boundary_agreement
#print axioms CurvedDudeney.Alpha.finite_exteriorJunctions
#print axioms CurvedDudeney.Alpha.finite_interiorTriples
#print axioms CurvedDudeney.Alpha.firstExit_exists
#print axioms CurvedDudeney.Alpha.motionFirstExit
#print axioms CurvedDudeney.Alpha.localUnique_of_markExact
#print axioms CurvedDudeney.Alpha.twoCuts_of_partition
#print axioms CurvedDudeney.Alpha.firstSplit_of_partition
#print axioms CurvedDudeney.Alpha.diskEquivalence
#print axioms CurvedDudeney.Alpha.ball_subset_range_of_boundary_fixed
#print axioms CurvedDudeney.Alpha.arbitrary_crosscut_regions
#print axioms CurvedDudeney.Alpha.split_of_crosscut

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
