import CurvedDudeney.Epsilon.EnumerationFree.PairLengths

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
  logInfo m!"EPSILON_V5_PAIR_AXIOM_AUDIT_OK: {names.length} declarations"
