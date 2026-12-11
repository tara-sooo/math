import CurvedDudeney.Zeta.EnumerationFree.LengthBudget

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
  let mut todo := #[`CurvedDudeney.Zeta.endpointPerm_apply,
    `CurvedDudeney.Zeta.class_step,
    `CurvedDudeney.Zeta.endpointRelation_sameCycle,
    `CurvedDudeney.Zeta.class_iff_sameCycle,
    `CurvedDudeney.Zeta.singleton_iff_adjacent,
    `CurvedDudeney.Zeta.singleton_pairs_disjoint,
    `CurvedDudeney.Zeta.unique_endpoint_type_impossible,
    `CurvedDudeney.Zeta.subset_side_length_le,
    `CurvedDudeney.Zeta.interval_length_le,
    `CurvedDudeney.Zeta.full_side_length,
    `CurvedDudeney.Zeta.full_side_mate_not_proper,
    `CurvedDudeney.Zeta.abelianCharacter_wordAb,
    `CurvedDudeney.Zeta.wordAb_conjugation,
    `CurvedDudeney.Zeta.cancel_double,
    `CurvedDudeney.Zeta.character_trivial_of_generators,
    `CurvedDudeney.Zeta.mixed_not_disks,
    `CurvedDudeney.Zeta.mixed_not_one_mobius,
    `CurvedDudeney.Zeta.mixed_count_lower,
    `CurvedDudeney.Zeta.mixed_count_exact,
    `CurvedDudeney.Zeta.singleton_class_unique,
    `CurvedDudeney.Zeta.singleton_class_count,
    `CurvedDudeney.Zeta.singleton_flat_exceptional,
    `CurvedDudeney.Zeta.exceptional_component_two_vertices,
    `CurvedDudeney.Zeta.exceptional_component_count,
    `CurvedDudeney.Zeta.original_singletons_same_placement_impossible,
    `CurvedDudeney.Zeta.terminalData_of_singleton_and_tip_bound,
    `CurvedDudeney.Zeta.sideIntervals_length,
    `CurvedDudeney.Zeta.mate_image_sideIntervals,
    `CurvedDudeney.Zeta.side_bipartite_balance,
    `CurvedDudeney.Zeta.sideDemand_sum,
    `CurvedDudeney.Zeta.side_bipartite_type_balance,
    `CurvedDudeney.Zeta.scale_gt_one,
    `CurvedDudeney.Zeta.scale_lt_two,
    `CurvedDudeney.Zeta.two_full_squares_not_same_source,
    `CurvedDudeney.Zeta.positive_triangle_demand,
    `CurvedDudeney.Zeta.residual_triangle_impossible,
    `CurvedDudeney.Zeta.classCount_total,
    `CurvedDudeney.Zeta.classCount_split,
    `CurvedDudeney.Zeta.classSize_inventory,
    `CurvedDudeney.Zeta.classSize_positive,
    `CurvedDudeney.Zeta.classSize_total,
    `CurvedDudeney.Zeta.classT_total,
    `CurvedDudeney.Zeta.classS_total,
    `CurvedDudeney.Zeta.classCount_tree,
    `CurvedDudeney.Zeta.classCount_le_corner,
    `CurvedDudeney.Zeta.classT_tree_or_zero,
    `CurvedDudeney.Zeta.identity_class_deficit,
    `CurvedDudeney.Zeta.identity_count_upper,
    `CurvedDudeney.Zeta.mixed_exact_of_angle_residue,
    `CurvedDudeney.Zeta.seven_exceptional_tip_free,
    `CurvedDudeney.Zeta.seven_YH_tip_bound,
    `CurvedDudeney.Zeta.seven_classS_zero_or_two,
    `CurvedDudeney.Zeta.seven_class_flat_positive,
    `CurvedDudeney.Zeta.seven_flat_total,
    `CurvedDudeney.Zeta.seven_singleton,
    `CurvedDudeney.Zeta.seven_terminalData,
    `CurvedDudeney.Zeta.exterior_vertex_frontier,
    `CurvedDudeney.Zeta.exterior_signed_angle,
    `CurvedDudeney.Zeta.classCount_real_indicator,
    `CurvedDudeney.Zeta.endpoint_angle_sum,
    `CurvedDudeney.Zeta.identity_angle_residue,
    `CurvedDudeney.Zeta.mixed_exact_actual,
    `CurvedDudeney.Zeta.pair_le_total,
    `CurvedDudeney.Zeta.unique_triple_of_odd_total,
    `CurvedDudeney.Zeta.YH_tip_bound_of_branch_budget,
    `CurvedDudeney.Zeta.seven_tree_support,
    `CurvedDudeney.Zeta.seven_class_flat_odd,
    `CurvedDudeney.Zeta.seven_unique_triple_flat,
    `CurvedDudeney.Zeta.seven_two_large_flat_classes_impossible,
    `CurvedDudeney.Zeta.endpointDifference_mate,
    `CurvedDudeney.Zeta.source_difference_zero,
    `CurvedDudeney.Zeta.source_internal_difference_zero,
    `CurvedDudeney.Zeta.source_cross_difference_zero,
    `CurvedDudeney.Zeta.sole_cross_same_class,
    `CurvedDudeney.Zeta.scale_lt_three_halves,
    `CurvedDudeney.Zeta.triangle_side_count,
    `CurvedDudeney.Zeta.square_side_count,
    `CurvedDudeney.Zeta.source_row_length,
    `CurvedDudeney.Zeta.target_row_length,
    `CurvedDudeney.Zeta.exists_source_source_pair]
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
  let required := #[`CurvedDudeney.Zeta.class_iff_sameCycle,
    `CurvedDudeney.Zeta.mixed_not_one_mobius,
    `CurvedDudeney.EnumerationFree.endpoint_type_even,
    `CurvedDudeney.EnumerationFree.wordAb_mul,
    `CurvedDudeney.EnumerationFree.strip_relation]
  for n in required do
    unless seen.contains n do
      throwError "Incomplete proof dependency closure: {n} was not reached"
  if count == 0 then throwError "Empty dependency closure"
  logInfo m!"ZETA_V6_DEPENDENCY_AUDIT_OK: {count} first-party declarations"

#print axioms CurvedDudeney.Zeta.endpointPerm_apply
#print axioms CurvedDudeney.Zeta.class_step
#print axioms CurvedDudeney.Zeta.endpointRelation_sameCycle
#print axioms CurvedDudeney.Zeta.class_iff_sameCycle
#print axioms CurvedDudeney.Zeta.singleton_iff_adjacent
#print axioms CurvedDudeney.Zeta.singleton_pairs_disjoint
#print axioms CurvedDudeney.Zeta.unique_endpoint_type_impossible
#print axioms CurvedDudeney.Zeta.subset_side_length_le
#print axioms CurvedDudeney.Zeta.interval_length_le
#print axioms CurvedDudeney.Zeta.full_side_length
#print axioms CurvedDudeney.Zeta.full_side_mate_not_proper
#print axioms CurvedDudeney.Zeta.abelianCharacter_wordAb
#print axioms CurvedDudeney.Zeta.wordAb_conjugation
#print axioms CurvedDudeney.Zeta.cancel_double
#print axioms CurvedDudeney.Zeta.character_trivial_of_generators
#print axioms CurvedDudeney.Zeta.mixed_not_disks
#print axioms CurvedDudeney.Zeta.mixed_not_one_mobius
#print axioms CurvedDudeney.Zeta.mixed_count_lower
#print axioms CurvedDudeney.Zeta.mixed_count_exact

#print axioms CurvedDudeney.Zeta.singleton_class_unique
#print axioms CurvedDudeney.Zeta.singleton_class_count
#print axioms CurvedDudeney.Zeta.singleton_flat_exceptional
#print axioms CurvedDudeney.Zeta.exceptional_component_two_vertices
#print axioms CurvedDudeney.Zeta.exceptional_component_count
#print axioms CurvedDudeney.Zeta.original_singletons_same_placement_impossible
#print axioms CurvedDudeney.Zeta.terminalData_of_singleton_and_tip_bound
#print axioms CurvedDudeney.Zeta.sideIntervals_length
#print axioms CurvedDudeney.Zeta.mate_image_sideIntervals
#print axioms CurvedDudeney.Zeta.side_bipartite_balance
#print axioms CurvedDudeney.Zeta.sideDemand_sum
#print axioms CurvedDudeney.Zeta.side_bipartite_type_balance
#print axioms CurvedDudeney.Zeta.scale_gt_one
#print axioms CurvedDudeney.Zeta.scale_lt_two
#print axioms CurvedDudeney.Zeta.two_full_squares_not_same_source
#print axioms CurvedDudeney.Zeta.positive_triangle_demand
#print axioms CurvedDudeney.Zeta.residual_triangle_impossible

#print axioms CurvedDudeney.Zeta.classCount_total
#print axioms CurvedDudeney.Zeta.classCount_split
#print axioms CurvedDudeney.Zeta.classSize_inventory
#print axioms CurvedDudeney.Zeta.classSize_positive
#print axioms CurvedDudeney.Zeta.classSize_total
#print axioms CurvedDudeney.Zeta.classT_total
#print axioms CurvedDudeney.Zeta.classS_total
#print axioms CurvedDudeney.Zeta.classCount_tree
#print axioms CurvedDudeney.Zeta.classCount_le_corner
#print axioms CurvedDudeney.Zeta.classT_tree_or_zero
#print axioms CurvedDudeney.Zeta.identity_class_deficit
#print axioms CurvedDudeney.Zeta.identity_count_upper
#print axioms CurvedDudeney.Zeta.mixed_exact_of_angle_residue
#print axioms CurvedDudeney.Zeta.seven_exceptional_tip_free
#print axioms CurvedDudeney.Zeta.seven_YH_tip_bound
#print axioms CurvedDudeney.Zeta.seven_classS_zero_or_two
#print axioms CurvedDudeney.Zeta.seven_class_flat_positive
#print axioms CurvedDudeney.Zeta.seven_flat_total
#print axioms CurvedDudeney.Zeta.seven_singleton
#print axioms CurvedDudeney.Zeta.seven_terminalData

#print axioms CurvedDudeney.Zeta.exterior_vertex_frontier
#print axioms CurvedDudeney.Zeta.exterior_signed_angle
#print axioms CurvedDudeney.Zeta.classCount_real_indicator
#print axioms CurvedDudeney.Zeta.endpoint_angle_sum
#print axioms CurvedDudeney.Zeta.identity_angle_residue
#print axioms CurvedDudeney.Zeta.mixed_exact_actual
#print axioms CurvedDudeney.Zeta.pair_le_total
#print axioms CurvedDudeney.Zeta.unique_triple_of_odd_total
#print axioms CurvedDudeney.Zeta.YH_tip_bound_of_branch_budget
#print axioms CurvedDudeney.Zeta.seven_tree_support
#print axioms CurvedDudeney.Zeta.seven_class_flat_odd
#print axioms CurvedDudeney.Zeta.seven_unique_triple_flat
#print axioms CurvedDudeney.Zeta.seven_two_large_flat_classes_impossible
#print axioms CurvedDudeney.Zeta.endpointDifference_mate
#print axioms CurvedDudeney.Zeta.source_difference_zero
#print axioms CurvedDudeney.Zeta.source_internal_difference_zero
#print axioms CurvedDudeney.Zeta.source_cross_difference_zero
#print axioms CurvedDudeney.Zeta.sole_cross_same_class
#print axioms CurvedDudeney.Zeta.scale_lt_three_halves
#print axioms CurvedDudeney.Zeta.triangle_side_count
#print axioms CurvedDudeney.Zeta.square_side_count
#print axioms CurvedDudeney.Zeta.source_row_length
#print axioms CurvedDudeney.Zeta.target_row_length
#print axioms CurvedDudeney.Zeta.exists_source_source_pair
