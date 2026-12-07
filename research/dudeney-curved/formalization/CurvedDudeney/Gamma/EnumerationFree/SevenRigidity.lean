import CurvedDudeney.Gamma.EnumerationFree.SevenCapacity

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree
open scoped BigOperators Classical

/-- Counting actual fibres of a map, including empty fibres. -/
theorem sum_fiber_card {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (P : X → Prop) :
    (∑ q : Y, (Finset.univ.filter (fun i => f i=q ∧ P i)).card) =
      (Finset.univ.filter P).card := by
  classical
  calc
    _ = ∑ q : Y, ∑ i : X, if f i=q ∧ P i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ i : X, ∑ q : Y, if f i=q ∧ P i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : X, if P i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : P i
      · simp only [hp,and_true,if_true]
        rw [Finset.sum_eq_single (f i)]
        · simp
        · intro q _ hq
          simp [Ne.symm hq]
        · simp
      · simp [hp]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Cardinality respects extensional membership independently of the
decidability instances used to construct the two finite sets. -/
private theorem card_eq_of_mem {X : Type} {A B : Finset X}
    (h : ∀ i, i ∈ A ↔ i ∈ B) : A.card = B.card :=
  congrArg Finset.card (Finset.ext h)

section Actual

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E}

theorem corner_extCount_total (C : CornerComponents E) (P : Fin (2*E.m) → Prop) :
    (∑ q, C.extCount q P)=(Finset.univ.filter P).card := by
  classical
  have h := sum_fiber_card (fun i => C.component (E.siteOf i)) P
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro q _
  unfold CornerComponents.extCount
  apply card_eq_of_mem
  intro i
  simp only [Finset.mem_filter]

theorem exterior_source_side (E : ExteriorData S) (i : Fin (2*E.m)) :
    E.onSource i ↔ (E.side i).val<3 := by
  unfold ExteriorData.onSource
  rw [E.placementExact]
  by_cases h : (E.side i).val<3 <;> simp [sidePlacement,h]

private theorem side_tip_exists (E : ExteriorData S) (r : Fin 7) :
    ∃ i, E.side i=r ∧ E.tip i := by
  cases h : E.sideOrder r with
  | nil => exact False.elim (E.sideNonempty r h)
  | cons i l =>
    exact ⟨i,(E.tipAtSideStart r i).mp (by simp [h])⟩

private theorem tip_side_injective (E : ExteriorData S) (i j : Fin (2*E.m))
    (hi : E.tip i) (hj : E.tip j) (h : E.side i=E.side j) : i=j := by
  have h1 := (E.tipAtSideStart (E.side i) i).mpr ⟨rfl,hi⟩
  have h2 := (E.tipAtSideStart (E.side i) j).mpr ⟨h.symm,hj⟩
  exact Option.some.inj (h1.symm.trans h2)

/-- Exactly one actual tip per side, with its own physical occurrence. -/
theorem exterior_tip_card (E : ExteriorData S) (P : Fin 7 → Prop) :
    (Finset.univ.filter (fun i : Fin (2*E.m) => E.tip i ∧ P (E.side i))).card =
      (Finset.univ.filter P).card := by
  classical
  let A := Finset.univ.filter (fun i : Fin (2*E.m) => E.tip i ∧ P (E.side i))
  let B := Finset.univ.filter P
  let f : A → B := fun i => ⟨E.side i.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2.2⟩⟩
  have hi : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact tip_side_injective E i.val j.val
      (Finset.mem_filter.mp i.property).2.1
      (Finset.mem_filter.mp j.property).2.1 (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨i,hi,ht⟩ := side_tip_exists E r.val
    have hp : P (E.side i) := hi.symm ▸ (Finset.mem_filter.mp r.property).2
    refine ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hp⟩⟩,?_⟩
    exact Subtype.ext hi
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  simpa only [Fintype.card_coe,A,B] using hc

private theorem card_triangle_sides :
    (Finset.univ.filter (fun r : Fin 7 => r.val<3)).card=3 := by
  classical
  let A := Finset.univ.filter (fun r : Fin 7 => r.val<3)
  let e : A ≃ Fin 3 :=
    { toFun := fun r => ⟨r.val.val,(Finset.mem_filter.mp r.property).2⟩
      invFun := fun j => ⟨⟨j.val,by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
      left_inv := by intro r; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro j; apply Fin.ext; rfl }
  simpa only [Fintype.card_coe,Fintype.card_fin,A] using Fintype.card_congr e

private theorem card_square_sides :
    (Finset.univ.filter (fun r : Fin 7 => ¬ r.val<3)).card=4 := by
  classical
  let A := Finset.univ.filter (fun r : Fin 7 => ¬ r.val<3)
  let e : A ≃ Fin 4 :=
    { toFun := fun r => ⟨r.val.val-3,by have := r.val.isLt; omega⟩
      invFun := fun j => ⟨⟨j.val+3,by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          change ¬ j.val+3<3
          omega⟩⟩
      left_inv := by
        intro r
        have hr := (Finset.mem_filter.mp r.property).2
        apply Subtype.ext
        apply Fin.ext
        change r.val.val-3+3=r.val.val
        omega
      right_inv := by
        intro j
        apply Fin.ext
        change j.val+3-3=j.val
        omega }
  simpa only [Fintype.card_coe,Fintype.card_fin,A] using Fintype.card_congr e

theorem corner_source_tip_total (C : CornerComponents E) : (∑ q, C.t q)=3 := by
  classical
  simp only [CornerComponents.t]
  have h := corner_extCount_total C (fun i => E.onSource i ∧ E.tip i)
  refine h.trans ?_
  have ht := exterior_tip_card E (fun r => r.val<3)
  refine Eq.trans ?_ (ht.trans ?_)
  · apply card_eq_of_mem
    intro i
    simp [exterior_source_side,and_comm]
  · refine Eq.trans ?_ card_triangle_sides
    apply card_eq_of_mem
    intro i
    simp only [Finset.mem_filter]

theorem corner_square_tip_total (C : CornerComponents E) : (∑ q, C.s q)=4 := by
  classical
  simp only [CornerComponents.s]
  have h := corner_extCount_total C (fun i => ¬ E.onSource i ∧ E.tip i)
  refine h.trans ?_
  have ht := exterior_tip_card E (fun r => ¬ r.val<3)
  refine Eq.trans ?_ (ht.trans ?_)
  · apply card_eq_of_mem
    intro i
    simp [exterior_source_side,and_comm]
  · refine Eq.trans ?_ card_square_sides
    apply card_eq_of_mem
    intro i
    simp only [Finset.mem_filter]

theorem corner_source_tip_exact (C : CornerComponents E) (q : Fin C.count) :
    C.t q=if q=C.Y then 3 else 0 := by
  classical
  have hzero (p : Fin C.count) (hp : p ≠ C.Y) : C.t p=0 := by
    unfold CornerComponents.t CornerComponents.extCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
    exact hp (hi.1.symm.trans (C.sourceTips i hi.2.1 hi.2.2))
  by_cases hq : q=C.Y
  · subst q
    rw [if_pos rfl]
    calc
      C.t C.Y = ∑ p, C.t p := by
        symm
        apply Finset.sum_eq_single C.Y
        · intro p _ hp
          exact hzero p hp
        · simp
      _ = 3 := corner_source_tip_total C
  · rw [if_neg hq]
    exact hzero q hq

theorem corner_split_total (C : CornerComponents E) :
    (∑ q, C.sigma q)=E.splitS := by
  classical
  simp only [CornerComponents.sigma]
  refine (corner_extCount_total C (fun i => ¬ E.onSource i ∧ E.tip i ∧ E.junction i)).trans ?_
  unfold ExteriorData.splitS
  apply card_eq_of_mem
  intro i
  simp only [Finset.mem_filter]

theorem corner_split_le_tips (C : CornerComponents E) (q : Fin C.count) :
    C.sigma q ≤ C.s q := by
  classical
  unfold CornerComponents.sigma CornerComponents.s CornerComponents.extCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact ⟨hi.1,hi.2.1,hi.2.2.1⟩

theorem corner_added_total (C : CornerComponents E) :
    (∑ q, (C.KT q+C.KS q))=E.added.card := by
  classical
  rw [Finset.sum_add_distrib]
  have ht : (∑ q, C.KT q)=(E.added.filter E.onSource).card := by
    simp only [CornerComponents.KT]
    refine (corner_extCount_total C (fun i => E.onSource i ∧ i∈E.added)).trans ?_
    apply card_eq_of_mem
    intro i
    simp [and_comm]
  have hs : (∑ q, C.KS q)=(E.added.filter (fun i => ¬ E.onSource i)).card := by
    simp only [CornerComponents.KS]
    refine (corner_extCount_total C (fun i => ¬ E.onSource i ∧ i∈E.added)).trans ?_
    apply card_eq_of_mem
    intro i
    simp [and_comm]
  rw [ht,hs]
  have hd : Disjoint (E.added.filter E.onSource)
      (E.added.filter (fun i => ¬ E.onSource i)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hu : E.added.filter E.onSource ∪
      E.added.filter (fun i => ¬ E.onSource i) = E.added := by
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hd,hu]

theorem corner_added_branch (C : CornerComponents E) (q : Fin C.count)
    (h : 0<C.KT q+C.KS q) :
    0<C.branches q .source+C.branches q .target := by
  classical
  have hex : ∃ i ∈ E.added, C.component (E.siteOf i)=q := by
    by_cases ht : 0<C.KT q
    · unfold CornerComponents.KT CornerComponents.extCount at ht
      obtain ⟨i,hi⟩ := Finset.card_pos.mp ht
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact ⟨i,hi.2.2,hi.1⟩
    · have hs : 0<C.KS q := by omega
      unfold CornerComponents.KS CornerComponents.extCount at hs
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      exact ⟨i,hi.2.2,hi.1⟩
  obtain ⟨i,hi,hq⟩ := hex
  obtain ⟨c,s,he,hd⟩ := C.addedBranch i hi
  have heq := he.trans hq
  have hd3 : arcDegree S.diagram c s=3 := by have := (C.degreeRange c s).2; omega
  have hp : 0<C.branches q c := by
    unfold CornerComponents.branches
    exact Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq,hd3⟩⟩
  cases c <;> omega

/-- Complete the seven-pair rigidity record once the geometric bound
on actual degree-three sites and the unsplit-adjacent-side exclusion
are supplied. Neither endpoint classes nor holonomy require a
construction here. The two geometric obligations are explicit. -/
theorem seven_rigidity_of_branch_bound (B : ExteriorBudget E) (K : CornerBalances C)
    (Q : EndpointClasses C) (hm : E.m=7)
    (hbranch : (∑ q, (C.branches q .source+C.branches q .target)) ≤
      8-(E.jT+E.jS))
    (hfull : E.splitS=0 → ∀ a b : Fin 7, 3 ≤ a.val → b.val=a.val+1 →
      E.sideDegree a=1 → E.sideDegree b=1 → False) :
    Nonempty (SevenRigidity Q) := by
  have hcount := (seven_count_balance B hm).2
  obtain ⟨hs,hk,U,V,hUV,hUY,hVY,hUr,hVr,hUs,hVs,hOther⟩ :=
    seven_component_distribution C.Y
      (fun q => C.branches q .source+C.branches q .target)
      C.t C.s C.sigma (fun q => C.KT q+C.KS q) C.rank
      (8-(E.jT+E.jS)) E.added.card E.splitS
      B.branchBudget hbranch (corner_added_total C) (corner_square_tip_total C)
      (corner_split_total C)
      (by intro q; by_cases hq : q=C.Y <;> simpa [hq] using corner_source_tip_exact C q)
      C.Ytree C.rankLeOne
      (fun q => (corner_tip_congruence K q).2) (corner_split_le_tips C)
      (fun q => by simpa only [Nat.add_assoc] using corner_leaf_nat K q)
      B.cutBudget hcount (two_added_unsplit B)
      (corner_added_branch C)
  exact ⟨⟨hs,hk,U,V,⟨hUV,hUY,hVY⟩,⟨hUr,hVr⟩,
    ⟨hUs,hVs⟩,hOther,full_square_bound_of_no_consecutive (hfull hs)⟩⟩

end Actual
end CurvedDudeney.Gamma
