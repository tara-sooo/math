import CurvedDudeney.Alpha.EnumerationFree

#print axioms CurvedDudeney.Alpha.finite_closed_cover_local_owner
#print axioms CurvedDudeney.Alpha.exterior_sole_owner_near
#print axioms CurvedDudeney.Alpha.sameGermAt_trans
#print axioms CurvedDudeney.Alpha.locallyStraightGerm_congr
#print axioms CurvedDudeney.Alpha.frontier_segment_of_faces
#print axioms CurvedDudeney.Alpha.triangle_frontier_segment
#print axioms CurvedDudeney.Alpha.square_frontier_segment
#print axioms CurvedDudeney.Alpha.exteriorStraight_of_physical_segment
#print axioms CurvedDudeney.Alpha.exteriorIntervals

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
  logInfo m!"ALPHA_V5_TRANSITIVE_AXIOM_AUDIT_OK: {names.length} declarations"
