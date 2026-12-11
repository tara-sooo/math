import CurvedDudeney.Alpha.PositiveSector

#print axioms CurvedDudeney.Alpha.finite_closed_cover_local_owner
#print axioms CurvedDudeney.Alpha.exterior_sole_owner_near
#print axioms CurvedDudeney.Alpha.sameGermAt_trans
#print axioms CurvedDudeney.Alpha.locallyStraightGerm_congr
#print axioms CurvedDudeney.Alpha.frontier_segment_of_faces
#print axioms CurvedDudeney.Alpha.triangle_frontier_segment
#print axioms CurvedDudeney.Alpha.square_frontier_segment
#print axioms CurvedDudeney.Alpha.exteriorStraight_of_physical_segment
#print axioms CurvedDudeney.Alpha.exteriorIntervals

#print axioms CurvedDudeney.Alpha.relative_arc_chart
#print axioms CurvedDudeney.Alpha.local_frontier_sides
#print axioms CurvedDudeney.Alpha.crosscut_actual_side
#print axioms CurvedDudeney.Alpha.crosscut_other_exit
#print axioms CurvedDudeney.Alpha.firstExit_actual_side

#print axioms CurvedDudeney.Alpha.firstExit_actual_side_no_other
#print axioms CurvedDudeney.Alpha.actualSideAt_motion
#print axioms CurvedDudeney.Alpha.actual_cut_pair_motion
#print axioms CurvedDudeney.Alpha.motionFirstExit_prefix
#print axioms CurvedDudeney.Alpha.ray_angle_radius_invariant
#print axioms CurvedDudeney.Alpha.straightSegment_firstExit_vector
#print axioms CurvedDudeney.Alpha.nonflat_exit_angle

#print axioms CurvedDudeney.Alpha.outerGerm_owner
#print axioms CurvedDudeney.Alpha.faceGerm_partner
#print axioms CurvedDudeney.Alpha.local_face_germ_at_most_two

#print axioms CurvedDudeney.Alpha.flag_partner_existsUnique
#print axioms CurvedDudeney.Alpha.actualFlagLink_exists
#print axioms CurvedDudeney.Alpha.actual_link_contact_flags
#print axioms CurvedDudeney.Alpha.actualFlagLink_connected

#print axioms CurvedDudeney.Alpha.actualSideAt_unique
#print axioms CurvedDudeney.Alpha.exitCCWArc_motion_positive
#print axioms CurvedDudeney.Alpha.exitCCWArc_motion_negative
#print axioms CurvedDudeney.Alpha.PositiveExitSector.motionPositive
#print axioms CurvedDudeney.Alpha.PositiveExitSector.motionNegative

set_option maxHeartbeats 0 in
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
  logInfo m!"ALPHA_V6_TRANSITIVE_AXIOM_AUDIT_OK: {names.length} declarations"
