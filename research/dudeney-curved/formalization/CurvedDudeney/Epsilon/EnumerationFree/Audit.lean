import CurvedDudeney.Epsilon.EnumerationFree.LengthBudget

#print axioms CurvedDudeney.Epsilon.sum_two_occurrences
#print axioms CurvedDudeney.Epsilon.sidePair_actual
#print axioms CurvedDudeney.Epsilon.sidePair_separation
#print axioms CurvedDudeney.Epsilon.sidePair_decode_row

#print axioms CurvedDudeney.Epsilon.rotation_fixed_zero
#print axioms CurvedDudeney.Epsilon.rotation_difference_surjective
#print axioms CurvedDudeney.Epsilon.vector_zeroComposite
#print axioms CurvedDudeney.Epsilon.vector_d0_injective

#print axioms CurvedDudeney.Epsilon.source_pair_exists
#print axioms CurvedDudeney.Epsilon.weighted_side_sum

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let names := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := mods[idx.toNat]!
      if modName.toString.startsWith "CurvedDudeney.Epsilon.EnumerationFree" then name :: acc else acc
    | none => acc) ([] : List Name)
  if names.isEmpty then
    throwError "No epsilon declarations found"
  let allow := ["propext", "Classical.choice", "Quot.sound"]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless allow.contains ax.toString do
        throwError "Unexpected dependency: {name} -> {ax}"
  logInfo m!"EPSILON_V5_AXIOM_AUDIT_OK: {names.length} declarations"
