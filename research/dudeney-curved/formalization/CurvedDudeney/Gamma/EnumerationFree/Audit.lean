import CurvedDudeney.Gamma.EnumerationFree.FiniteStage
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
