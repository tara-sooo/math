import CurvedDudeney.Eta.EnumerationFree.MaximalSegments

set_option autoImplicit false
set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let names := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := mods[idx.toNat]!
      if modName.toString.startsWith "CurvedDudeney.Eta.EnumerationFree" then name :: acc else acc
    | none => acc) ([] : List Name)
  if names.isEmpty then
    throwError "No eta declarations found"
  let allow := ["propext", "Classical.choice", "Quot.sound"]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless allow.contains ax.toString do
        throwError "Unexpected dependency: {name} -> {ax}"
  logInfo m!"ETA_V6_AXIOM_AUDIT_OK: {names.length} declarations"

#check (CurvedDudeney.Eta.asymmetricNormalCrossing : CurvedDudeney.AsymmetricNormalCrossing)
#print axioms CurvedDudeney.Eta.asymmetricNormalCrossing
#print axioms CurvedDudeney.Eta.actual_asymmetric_cut_normals_impossible
#print axioms CurvedDudeney.Eta.square_diameter_cone_impossible
#print axioms CurvedDudeney.Eta.coincident_apex_barycentric_impossible

#check (CurvedDudeney.Eta.noOppositeSquareCorners : CurvedDudeney.NoOppositeSquareCorners)
#print axioms CurvedDudeney.Eta.noOppositeSquareCorners

#check (CurvedDudeney.Eta.squareTwoJunctionsOpposite : CurvedDudeney.SquareTwoJunctionsOpposite)
#print axioms CurvedDudeney.Eta.squareTwoJunctionsOpposite

#print axioms CurvedDudeney.Eta.three_tip_tree_of_component_counts

#print axioms CurvedDudeney.Eta.straightCorner_intrinsic_rays
#print axioms CurvedDudeney.Eta.straightCorner_twoStraightGerms
#print axioms CurvedDudeney.Eta.ordinary_twoStraightGerms
#print axioms CurvedDudeney.Eta.straightAt_badTriple_empty

#print axioms CurvedDudeney.Eta.straightCorner_nonflat_sector
#print axioms CurvedDudeney.Eta.twoBad_branch_forces_junction_counts
#print axioms CurvedDudeney.Eta.maximalStraight_extension
#print axioms CurvedDudeney.Eta.marked_segment_has_selected_extension
