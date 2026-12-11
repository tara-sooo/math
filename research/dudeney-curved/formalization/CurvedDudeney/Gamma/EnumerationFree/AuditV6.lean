import CurvedDudeney.Gamma.EnumerationFree.ActualRigidity
import CurvedDudeney.Gamma.EnumerationFree.TerminalPairing
import Lean.Util.CollectAxioms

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
  let mut todo := #[`CurvedDudeney.Gamma.certifiedSevenRigidity,
    `CurvedDudeney.Gamma.synchronized_degree_eq_owners,
    `CurvedDudeney.Gamma.exterior_endpoints_mem,
    `CurvedDudeney.Gamma.firstStop_noRepeat,
    `CurvedDudeney.Gamma.passPathUnion_closed,
    `CurvedDudeney.Gamma.openItinerary_of_firstStop,
    `CurvedDudeney.Gamma.carrierOverlap_unique,
    `CurvedDudeney.Gamma.carrierIOf_involutive,
    `CurvedDudeney.Gamma.carrierIOf_exact,
    `CurvedDudeney.Gamma.terminal_count,
    `CurvedDudeney.Gamma.passCuts_of_firstStops]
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
    -- The default value? excludes theorem bodies; explicitly include them.
    if let some v := ci.value? (allowOpaque := true) then
      todo := efReferences v todo
    -- Structures and other inductives also carry dependencies in their constructors.
    if let .inductInfo info := ci then
      for ctor in info.ctors do
        todo := todo.push ctor
  -- These are witnesses of actual proof traversal, not additional roots.
  -- The audit must fail if it sees only the statement types.
  let required := #[`CurvedDudeney.Gamma.seven_rigidity_of_branch_bound,
    `CurvedDudeney.Gamma.actual_corner_branch_budget,
    `CurvedDudeney.Eta.junction_triple_budget,
    `CurvedDudeney.Eta.noOppositeSquareCorners,
    `CurvedDudeney.Gamma.unsplit_no_consecutive_full_square]
  for n in required do
    unless seen.contains n do
      throwError "Incomplete proof dependency closure: {n} was not reached"
  if count == 0 then throwError "Empty dependency closure"
  logInfo m!"GAMMA_V6_DEPENDENCY_AUDIT_OK: {count} first-party declarations"

#check (CurvedDudeney.Gamma.certifiedSevenRigidity : CurvedDudeney.EnumerationFree.CertifiedSevenRigidity)
#print axioms CurvedDudeney.Gamma.certifiedSevenRigidity
#print axioms CurvedDudeney.Gamma.actual_corner_branch_budget
#print axioms CurvedDudeney.Gamma.unsplit_no_consecutive_full_square
#print axioms CurvedDudeney.Gamma.synchronized_degree_eq_owners
#print axioms CurvedDudeney.Gamma.exterior_endpoints_mem
#print axioms CurvedDudeney.Gamma.exterior_single_side
#print axioms CurvedDudeney.Gamma.carrierOverlap_unique
#print axioms CurvedDudeney.Gamma.carrierIOf_involutive
#print axioms CurvedDudeney.Gamma.carrierIOf_exact
#print axioms CurvedDudeney.Gamma.terminal_count
#print axioms CurvedDudeney.Gamma.passCuts_of_firstStops

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.allImportedModuleNames
  let names := env.constants.fold (fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if mods[idx.toNat]!.toString.startsWith "CurvedDudeney" then name :: acc else acc
    | none => acc) ([] : List Name)
  if names.isEmpty then throwError "No first-party declarations found"
  let allow := ["propext", "Classical.choice", "Quot.sound"]
  for name in names do
    for ax in (← Lean.collectAxioms name) do
      unless allow.contains ax.toString do
        throwError "Unexpected dependency: {name} -> {ax}"
  logInfo m!"GAMMA_V6_AXIOM_AUDIT_OK: {names.length} declarations"
