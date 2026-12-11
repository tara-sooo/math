import CurvedDudeney.Zeta.EnumerationFree.Inventory

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree Set
open scoped Classical BigOperators

section ActualAngles
variable (A : ActualFiniteInstance)

/-- Every exterior starting vertex really is on the polygon boundary.
This follows from the fixed overlap occurrence and its actual arc. -/
theorem exterior_vertex_frontier (i : Fin (2*A.exterior.m)) :
    A.exterior.vertex i ∈ frontier (outerRegion (A.exterior.leaf i).val.1) := by
  let e := (A.exterior.leaf i).val.2
  let b := globalStartBit A.sync (A.exterior.leaf i).val
  have hx (c : Placement) : A.sync.diagram.placedVertex c e b ∈
      Beta.arcPhysical c (A.sync.arc e) := by
    have hm := Beta.arcEnd_mem (A.sync.arc e).arc b
    cases c with
    | source =>
      rw [(A.sync.diagram.coordinates e b).1,A.sync.endpoints]
      exact hm
    | target =>
      rw [(A.sync.diagram.coordinates e b).2,A.sync.ownerExact,A.sync.endpoints]
      exact ⟨_,hm,rfl⟩
  have he := (A.sync.exterior (A.exterior.leaf i).val.1 e).mp (A.exterior.leaf i).property
  rw [A.exterior.vertexStart]
  exact he (hx _)

/-- The actual signed outer angle is its integral unit of pi/6. -/
theorem exterior_signed_angle (i : Fin (2*A.exterior.m)) :
    (if A.exterior.onSource i then outerSectorAngle .source (A.exterior.vertex i)
      else -outerSectorAngle .target (A.exterior.vertex i)) =
      (Real.pi/6)*(if A.exterior.onSource i then
        if A.exterior.tip i then (2 : ℝ) else 6
      else if A.exterior.tip i then -3 else -6) := by
  have hf := exterior_vertex_frontier A i
  have hn : A.exterior.vertex i ∉ interior (outerRegion (A.exterior.leaf i).val.1) :=
    (show A.exterior.vertex i ∈ closure (outerRegion (A.exterior.leaf i).val.1) \
      interior (outerRegion (A.exterior.leaf i).val.1) from hf).2
  cases hc : (A.exterior.leaf i).val.1 with
  | source =>
    have hn' : A.exterior.vertex i ∉ interior (outerRegion .source) := by simpa only [hc] using hn
    have hs : A.exterior.onSource i := hc
    have ht : A.exterior.tip i ↔ OuterCorner .source (A.exterior.vertex i) := by
      unfold ExteriorData.tip
      rw [hc]
    by_cases hp : A.exterior.tip i
    · rw [if_pos hs,if_pos hs,if_pos hp]
      simp [outerSectorAngle,hn',ht.mp hp]
      ring
    · have hnp : ¬ OuterCorner .source (A.exterior.vertex i) := fun h => hp (ht.mpr h)
      rw [if_pos hs,if_pos hs,if_neg hp]
      simp [outerSectorAngle,hn',hnp]
  | target =>
    have hn' : A.exterior.vertex i ∉ interior (outerRegion .target) := by simpa only [hc] using hn
    have hs : ¬ A.exterior.onSource i := by
      unfold ExteriorData.onSource
      rw [hc]
      decide
    have ht : A.exterior.tip i ↔ OuterCorner .target (A.exterior.vertex i) := by
      unfold ExteriorData.tip
      rw [hc]
    by_cases hp : A.exterior.tip i
    · rw [if_neg hs,if_neg hs,if_pos hp]
      simp [outerSectorAngle,hn',ht.mp hp]
      ring
    · have hnp : ¬ OuterCorner .target (A.exterior.vertex i) := fun h => hp (ht.mpr h)
      rw [if_neg hs,if_neg hs,if_neg hp]
      simp [outerSectorAngle,hn',hnp]

private def classIndicator (q : Fin A.classes.c) (P : Fin (2*A.exterior.m) → Prop)
    (i : Fin (2*A.exterior.m)) : ℝ :=
  if A.classes.classOf i = q ∧ P i then 1 else 0

private theorem classIndicator_sum (q : Fin A.classes.c)
    (P : Fin (2*A.exterior.m) → Prop) :
    (∑ i : Fin (2*A.exterior.m), classIndicator A q P i) =
      (classCount A.classes q P : ℝ) := by
  classical
  unfold classIndicator classCount
  rw [← Finset.sum_filter]
  simp

theorem classCount_real_indicator (q : Fin A.classes.c)
    (P : Fin (2*A.exterior.m) → Prop) :
    (∑ i : Fin (2*A.exterior.m), if A.classes.classOf i=q ∧ P i then (1 : ℝ) else 0) =
      (classCount A.classes q P : ℝ) := by
  simpa only [classIndicator] using classIndicator_sum A q P

/-- Relate the holonomy's actual signed angle bracket to the already
defined class inventory. This is an equality of real angle sums. -/
theorem endpoint_angle_sum (q : Fin A.classes.c) :
    (∑ i : Fin (2*A.exterior.m), if A.classes.classOf i=q then
      if A.exterior.onSource i then outerSectorAngle .source (A.exterior.vertex i)
        else -outerSectorAngle .target (A.exterior.vertex i)
      else 0) = (Real.pi/6)*(angleUnits A.classes q : ℝ) := by
  classical
  calc
    _ = ∑ i : Fin (2*A.exterior.m), (Real.pi/6)*
        (2 * classIndicator A q (fun j => A.exterior.onSource j ∧ A.exterior.tip j) i -
         3 * classIndicator A q (fun j => ¬ A.exterior.onSource j ∧ A.exterior.tip j) i +
         6 * (classIndicator A q (fun j => A.exterior.onSource j ∧ ¬ A.exterior.tip j) i -
           classIndicator A q (fun j => ¬ A.exterior.onSource j ∧ ¬ A.exterior.tip j) i)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hq : A.classes.classOf i=q
      · rw [if_pos hq, exterior_signed_angle A i]
        by_cases hs : A.exterior.onSource i <;> by_cases ht : A.exterior.tip i <;>
          simp [classIndicator, hq, hs, ht]
      · simp [classIndicator, hq]
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        classIndicator_sum]
      unfold angleUnits classT classS classFT classFS
      push_cast
      rfl

/-- The identity holonomy makes the actual integral bracket zero
modulo 12, without assuming the arithmetic inventory as a premise. -/
theorem identity_angle_residue (M : IdentityHolonomy A.holonomy) (q : Fin A.classes.c) :
    angleUnits A.classes q % 12=0 := by
  obtain ⟨sign,hsign,hcos,_⟩ := A.holonomy.angleBracket q
  have hc : Real.cos ((sign : ℝ)*((Real.pi/6)*(angleUnits A.classes q : ℝ)))=1 := by
    rw [← endpoint_angle_sum A q]
    simpa [M q] using hcos.symm
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc
  have he : (sign : ℝ)*(angleUnits A.classes q : ℝ)=12*(n : ℝ) := by
    apply mul_left_cancel₀ (show Real.pi/6≠0 by positivity)
    calc
      _ = (sign : ℝ)*((Real.pi/6)*(angleUnits A.classes q : ℝ)) := by ring
      _ = (n : ℝ)*(2*Real.pi) := hn.symm
      _ = _ := by ring
  have hi : sign*angleUnits A.classes q=12*n := by exact_mod_cast he
  rcases hsign with h | h <;> rw [h] at hi <;> omega

theorem mixed_exact_actual (M : MixedInfiniteData A.holonomy) :
    A.classes.c+2=A.exterior.m :=
  mixed_exact_of_angle_residue A M (identity_angle_residue A M.identity)

end ActualAngles
end CurvedDudeney.Zeta
