import CurvedDudeney.Gamma.EnumerationFree.SevenRigidity
import CurvedDudeney.Gamma.EnumerationFree.PassPaths
import Lean.Util.CollectAxioms

#print axioms CurvedDudeney.Gamma.congruent_vertex_transport
#print axioms CurvedDudeney.Gamma.pathMotion_vertex
#print axioms CurvedDudeney.Gamma.path_bit_complement
#print axioms CurvedDudeney.Gamma.path_chord_length
#print axioms CurvedDudeney.Gamma.corner_tip_congruence
#print axioms CurvedDudeney.Gamma.corner_leaf_nat
#print axioms CurvedDudeney.Gamma.seven_count_balance
#print axioms CurvedDudeney.Gamma.three_tip_capacity
#print axioms CurvedDudeney.Gamma.seven_split_impossible
#print axioms CurvedDudeney.Gamma.three_tip_tree_exhausts
#print axioms CurvedDudeney.Gamma.cycle_tip_exhausts

#print axioms CurvedDudeney.Gamma.seven_component_distribution
#print axioms CurvedDudeney.Gamma.added_le_exteriorCuts
#print axioms CurvedDudeney.Gamma.added_le_passes
#print axioms CurvedDudeney.Gamma.two_added_unsplit
#print axioms CurvedDudeney.Gamma.full_square_bound_of_no_consecutive
#print axioms CurvedDudeney.Gamma.sum_fiber_card
#print axioms CurvedDudeney.Gamma.corner_extCount_total
#print axioms CurvedDudeney.Gamma.exterior_source_side
#print axioms CurvedDudeney.Gamma.exterior_tip_card
#print axioms CurvedDudeney.Gamma.corner_source_tip_total
#print axioms CurvedDudeney.Gamma.corner_square_tip_total
#print axioms CurvedDudeney.Gamma.corner_source_tip_exact
#print axioms CurvedDudeney.Gamma.corner_split_total
#print axioms CurvedDudeney.Gamma.corner_split_le_tips
#print axioms CurvedDudeney.Gamma.corner_added_total
#print axioms CurvedDudeney.Gamma.corner_added_branch
#print axioms CurvedDudeney.Gamma.seven_rigidity_of_branch_bound

#print axioms CurvedDudeney.Gamma.firstStop_noRepeat
#print axioms CurvedDudeney.Gamma.firstStop_congruent_closed
#print axioms CurvedDudeney.Gamma.firstStop_overlap_closed
#print axioms CurvedDudeney.Gamma.mem_passPathUnion
#print axioms CurvedDudeney.Gamma.passPathUnion_closed
#print axioms CurvedDudeney.Gamma.carrierC_involutive
#print axioms CurvedDudeney.Gamma.carrierC_ne
#print axioms CurvedDudeney.Gamma.carrierC_exact
#print axioms CurvedDudeney.Gamma.carrierOverlap_symm
#print axioms CurvedDudeney.Gamma.openItinerary_of_firstStop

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
  logInfo m!"GAMMA_V5_AXIOM_AUDIT_OK: {names.length} declarations"
