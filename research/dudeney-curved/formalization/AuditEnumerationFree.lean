import CurvedDudeney.RoundFive

open Lean Elab Command

private def efReferences (e : Expr) (acc : Array Name) : Array Name :=
  match e with
  | .const n _ => acc.push n
  | .app f a => efReferences a (efReferences f acc)
  | .lam _ t b _ => efReferences b (efReferences t acc)
  | .forallE _ t b _ => efReferences b (efReferences t acc)
  | .letE _ t v b _ => efReferences b (efReferences v (efReferences t acc))
  | .mdata _ b => efReferences b acc
  | .proj n _ b => efReferences b (acc.push n)
  | _ => acc

/-- Audit the type AND proof dependency closure of the new assembly,
rather than banning imports needed to preserve old verified assets. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let bannedModules := ["CurvedDudeney.ModelUniverse", "CurvedDudeney.SharedChecker",
    "CurvedDudeney.Epsilon", "CurvedDudeney.Delta.GenerationProof",
    "CurvedDudeney.Zeta.Phase", "CurvedDudeney.Zeta.ArcPhase",
    "CurvedDudeney.TaggedProjection", "CurvedDudeney.ArcProjection"]
  let bannedNames := ["CurvedDudeney.Model", "CurvedDudeney.FiniteClaim",
    "CurvedDudeney.Admissible", "CurvedDudeney.Events", "CurvedDudeney.sharedModels",
    "CurvedDudeney.FiniteWitness", "CurvedDudeney.GeneratorPlan",
    "CurvedDudeney.CertifiedCoverage", "CurvedDudeney.CertifiedEvent",
    "CurvedDudeney.ProjectionProvenance", "CurvedDudeney.Zeta.exists_projection",
    "CurvedDudeney.Zeta.projection_contradiction", "CurvedDudeney.EdgeRewrite"]
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[`CurvedDudeney.EnumerationFree.assemble_enumerationFree_with_rigidity,
    `CurvedDudeney.EnumerationFree.exclude_three_enumerationFree]
  let mut count : Nat := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if bannedNames.any (fun p => s.startsWith p) then
      throwError "Forbidden legacy proof dependency: {n}"
    let some idx := env.getModuleIdxFor? n | continue
    let modName := mods[idx.toNat]!.toString
    if bannedModules.any (fun p => modName.startsWith p) then
      throwError "Forbidden module dependency: {n} ({modName})"
    if !modName.startsWith "CurvedDudeney" then continue
    count := count + 1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    todo := efReferences ci.type todo
    if let some v := ci.value? then
      todo := efReferences v todo
  if count == 0 then throwError "Empty dependency closure"
  logInfo m!"ENUMERATION_FREE_DEPENDENCY_AUDIT_OK: {count} first-party declarations"
