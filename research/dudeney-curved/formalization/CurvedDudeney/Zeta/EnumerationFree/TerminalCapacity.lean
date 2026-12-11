import CurvedDudeney.Zeta.EnumerationFree.AngleResidue

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section Capacity
variable {X : Type} [Fintype X]

theorem pair_le_total (f : X → ℕ) {x y : X} (hne : x≠y) :
    f x+f y ≤ ∑ q, f q := by
  classical
  have h : (∑ q ∈ ({x,y} : Finset X), f q) ≤ ∑ q, f q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [hne] using h

/-- A positive odd inventory with only two units of excess has a
single triple entry, without enumerating distributions. -/
theorem unique_triple_of_odd_total (f : X → ℕ)
    (hodd : ∀ q, f q % 2=1)
    (htotal : (∑ q, f q)=Fintype.card X+2) :
    ∃ q, f q=3 ∧ ∀ r, r≠q → f r=1 := by
  classical
  let g : X → ℕ := fun q => f q/2
  have he (q : X) : f q=1+2*g q := by
    dsimp [g]
    have := hodd q
    omega
  have hsum : (∑ q, g q)=1 := by
    have h : Fintype.card X + 2 * (∑ q, g q) = Fintype.card X + 2 := by
      calc
        _ = ∑ q, (1 + 2 * g q) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ = ∑ q, f q := Finset.sum_congr rfl (fun q _ => (he q).symm)
        _ = _ := htotal
    omega
  have hex : ∃ q, 0<g q := by
    by_contra hn
    have hz (q : X) : g q=0 := by
      by_contra h
      exact hn ⟨q,by omega⟩
    simp [hz] at hsum
  obtain ⟨q,hq⟩ := hex
  have hle : g q≤1 := by
    have h := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  refine ⟨q,by have := he q; omega,?_⟩
  intro r hr
  have h := pair_le_total g hr
  have := he r
  omega

end Capacity

section Actual
variable (A : ActualFiniteInstance)

/-- A single capacity argument proves the Y/H tip bound for both
m=6 and m=7, given the actual global degree-three-site bound from
gamma. No split-tip junction profile is needed. -/
theorem YH_tip_bound_of_branch_budget (H : HalfTurnData A.holonomy)
    (hb : (∑ q : Fin A.corners.count,
      (A.corners.branches q .source+A.corners.branches q .target)) ≤
        8-(A.exterior.jT+A.exterior.jS)) :
    A.corners.s A.corners.Y+A.corners.s (A.classes.classCorner H.H1)<4 := by
  let Y := A.corners.Y
  let Q := A.classes.classCorner H.H1
  have hne : Y≠Q := by
    intro he
    have hr : A.corners.rank Q = 1 := H.rankOne
    rw [← he] at hr
    have hy : A.corners.rank Y=0 := A.corners.Ytree
    omega
  have hty : A.corners.t Y=3 := by
    rw [Gamma.corner_source_tip_exact]
    exact if_pos rfl
  have htq : A.corners.t Q=0 := by
    rw [Gamma.corner_source_tip_exact]
    exact if_neg (Ne.symm hne)
  have hby := pair_le_total
    (fun q => A.corners.branches q .source+A.corners.branches q .target) hne
  have hsy := pair_le_total A.corners.sigma hne
  rw [Gamma.corner_split_total] at hsy
  have hy := Gamma.corner_leaf_nat A.balance Y
  have hq := Gamma.corner_leaf_nat A.balance Q
  rw [hty,A.corners.Ytree] at hy
  rw [htq,H.rankOne] at hq
  have hm := exterior_six_or_seven A.budget
  have hc := A.budget.count
  have hcount := A.budget.countEquation
  have hbudget := A.budget.branchBudget
  have hsplit : 8-(A.exterior.jT+A.exterior.jS)+A.exterior.splitS≤4 := by
    by_cases hs : A.exterior.splitS=0
    · omega
    · have hk : A.exterior.added.card<2 := by
        by_contra hn
        exact hs (Gamma.two_added_unsplit A.budget (by omega))
      omega
  change A.corners.s Y+A.corners.s Q<4
  omega

/-- The three trees in a seven-pair diagram are precisely Y, U and V. -/
theorem seven_tree_support (V : SevenRigidity A.classes) (hm : A.exterior.m=7)
    (q : Fin A.corners.count) (hq : A.corners.rank q=0) :
    q=A.corners.Y ∨ q=V.U ∨ q=V.V := by
  classical
  let T := Finset.univ.filter (fun r : Fin A.corners.count => A.corners.rank r=0)
  let L : Finset (Fin A.corners.count) := {A.corners.Y,V.U,V.V}
  have ht : T.card=3 := by
    have h := A.corners.treeCount
    change T.card+4=A.exterior.m at h
    omega
  have hl : L.card=3 := by
    simp [L,Ne.symm V.distinct.2.1,Ne.symm V.distinct.2.2,V.distinct.1]
  have hsub : L⊆T := by
    intro r hr
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hr
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hr with h | h | h
    · rw [h,A.corners.Ytree]
    · rw [h,V.trees.1]
    · rw [h,V.trees.2]
  have he : L=T := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : q∈L := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  simpa [L] using hmem

/-- All five actual exterior classes have odd flat counts in the
seven-pair half-turn regime. -/
theorem seven_class_flat_odd (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (hm : A.exterior.m=7) (q : Fin A.classes.c) :
    (classFT A.classes q+classFS A.classes q)%2=1 := by
  have ha := H.residue q
  unfold angleUnits at ha
  by_cases he : q=H.H1 ∨ q=H.H2
  · rw [if_pos he] at ha
    obtain ⟨ht,hs⟩ := seven_exceptional_tip_free A H V q he
    omega
  · rw [if_neg he] at ha
    have hr := H.singleClassTrees q (fun h => he (Or.inl h)) (fun h => he (Or.inr h))
    have ht := classT_tree_or_zero A q
    have hs : classS A.classes q=A.corners.s (A.classes.classCorner q) :=
      classCount_tree A q hr _
    rcases seven_tree_support A V hm _ hr with hY | hU | hV
    · rw [if_pos hY] at ht
      rw [hY,V.otherTips A.corners.Y (Ne.symm V.distinct.2.1)
        (Ne.symm V.distinct.2.2)] at hs
      omega
    · rw [if_neg (fun h => V.distinct.2.1 (hU.symm.trans h))] at ht
      rw [hU,V.squareTips.1] at hs
      omega
    · rw [if_neg (fun h => V.distinct.2.2 (hV.symm.trans h))] at ht
      rw [hV,V.squareTips.2] at hs
      omega

theorem seven_unique_triple_flat (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (hm : A.exterior.m=7) :
    ∃ q : Fin A.classes.c, classFT A.classes q+classFS A.classes q=3 ∧
      ∀ r, r≠q → classFT A.classes r+classFS A.classes r=1 := by
  apply unique_triple_of_odd_total
  · exact seven_class_flat_odd A H V hm
  · rw [seven_flat_total A hm,Fintype.card_fin]
    have := H.cExact
    omega

/-- Two distinct classes cannot each contain two distinct flats in
the seven-pair case. This is the capacity used in the two-full-cross
branch and also in local three-interval side arguments. -/
theorem seven_two_large_flat_classes_impossible (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (hm : A.exterior.m=7)
    {q r : Fin A.classes.c} (hne : q≠r)
    (hq : 2≤classFT A.classes q+classFS A.classes q)
    (hr : 2≤classFT A.classes r+classFS A.classes r) : False := by
  obtain ⟨p,_,hp⟩ := seven_unique_triple_flat A H V hm
  have hqp : q=p := by by_contra h; have := hp q h; omega
  have hrp : r=p := by by_contra h; have := hp r h; omega
  exact hne (hqp.trans hrp.symm)

end Actual
end CurvedDudeney.Zeta
