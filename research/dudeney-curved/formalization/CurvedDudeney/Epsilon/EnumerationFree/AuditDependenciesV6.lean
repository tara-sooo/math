import CurvedDudeney.Epsilon.EnumerationFree.Providers
import CurvedDudeney.Epsilon.EnumerationFree.Surjectivity
import CurvedDudeney.Epsilon.EnumerationFree.CoordinateRows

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

/- Audit the type AND proof dependency closure of the new assembly,
rather than banning imports needed to preserve old verified assets. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.allImportedModuleNames
  let bannedModules := ["CurvedDudeney.ModelUniverse", "CurvedDudeney.SharedChecker",
    "CurvedDudeney.Delta.GenerationProof",
    "CurvedDudeney.Zeta.Phase", "CurvedDudeney.Zeta.ArcPhase",
    "CurvedDudeney.TaggedProjection", "CurvedDudeney.ArcProjection"]
  let bannedNames := ["CurvedDudeney.Model", "CurvedDudeney.FiniteClaim",
    "CurvedDudeney.Admissible", "CurvedDudeney.Events", "CurvedDudeney.sharedModels",
    "CurvedDudeney.FiniteWitness", "CurvedDudeney.GeneratorPlan",
    "CurvedDudeney.CertifiedCoverage", "CurvedDudeney.CertifiedEvent",
    "CurvedDudeney.ProjectionProvenance", "CurvedDudeney.Zeta.exists_projection",
    "CurvedDudeney.Zeta.projection_contradiction", "CurvedDudeney.EdgeRewrite"]
  let mut seen : Std.HashSet Name := {}
  let roots := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx =>
      if mods[idx.toNat]!.toString.startsWith "CurvedDudeney.Epsilon.EnumerationFree"
      then acc.push n else acc
    | none => acc) (#[] : Array Name)
  if roots.isEmpty then throwError "No epsilon proof roots"
  let mut todo := roots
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
    if (modName.startsWith "CurvedDudeney.Epsilon" &&
        !modName.startsWith "CurvedDudeney.Epsilon.EnumerationFree") ||
        bannedModules.any (fun p => modName.startsWith p) then
      throwError "Forbidden module dependency: {n} ({modName})"
    if !modName.startsWith "CurvedDudeney" then continue
    count := count + 1
    let some ci := env.find? n | throwError "Missing declaration {n}"
    todo := efReferences ci.type todo
    -- The default value? excludes theorem bodies; explicitly include them.
    if let some v := ci.value? (allowOpaque := true) then
      todo := efReferences v todo
    -- Structures and other inductives also carry dependencies in their constructors.
    if let .inductInfo info := ci then
      for ctor in info.ctors do
        todo := todo.push ctor
  -- These are witnesses of actual proof traversal, not additional roots.
  -- The audit must fail if it sees only the statement types.
  let required := #[`CurvedDudeney.EnumerationFree.separate_finite_system,
    `CurvedDudeney.EnumerationFree.vector_exactness,
    `CurvedDudeney.EnumerationFree.finite_vector_completeness,
    `CurvedDudeney.EnumerationFree.first_area_from_actual_system,
    `CurvedDudeney.EnumerationFree.second_area_from_system,
    `CurvedDudeney.EnumerationFree.first_area_impossible,
    `CurvedDudeney.EnumerationFree.second_area_impossible]
  for n in required do
    unless seen.contains n do
      throwError "Incomplete proof dependency closure: {n} was not reached"
  if count == 0 then throwError "Empty dependency closure"
  logInfo m!"EPSILON_V6_DEPENDENCY_AUDIT_OK: {count} first-party declarations"
