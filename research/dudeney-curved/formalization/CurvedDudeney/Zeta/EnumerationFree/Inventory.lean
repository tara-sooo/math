import CurvedDudeney.Zeta.EnumerationFree.SideBalance
import CurvedDudeney.Gamma.EnumerationFree.SevenRigidity

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section ActualInventory
variable (A : ActualFiniteInstance)

theorem classCount_total (P : Fin (2*A.exterior.m) → Prop) :
    (∑ q : Fin A.classes.c, classCount A.classes q P) =
      (Finset.univ.filter P).card := by
  classical
  have h := Gamma.sum_fiber_card A.classes.classOf P
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro q _
  unfold classCount
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem classCount_split (q : Fin A.classes.c)
    (P R : Fin (2*A.exterior.m) → Prop) :
    classCount A.classes q P =
      classCount A.classes q (fun i => P i ∧ R i) +
      classCount A.classes q (fun i => P i ∧ ¬ R i) := by
  classical
  let U := Finset.univ.filter (fun i => A.classes.classOf i=q ∧ P i)
  have he := Finset.card_filter_add_card_filter_not (s := U) R
  calc
    classCount A.classes q P = U.card := by
      unfold classCount
      apply congrArg Finset.card
      ext i
      simp only [U,Finset.mem_filter]
    _ = (U.filter R).card+(U.filter (fun i => ¬ R i)).card := he.symm
    _ = _ := by
      congr 1
      · unfold classCount
        apply congrArg Finset.card
        ext i
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        tauto
      · unfold classCount
        apply congrArg Finset.card
        ext i
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        tauto

theorem classSize_inventory (q : Fin A.classes.c) :
    classSize A.classes q =
      classT A.classes q+classS A.classes q+
        classFT A.classes q+classFS A.classes q := by
  classical
  have h := classCount_split A q (fun _ => True) A.exterior.onSource
  have ht := classCount_split A q A.exterior.onSource A.exterior.tip
  have hs := classCount_split A q (fun i => ¬ A.exterior.onSource i) A.exterior.tip
  have h' : classSize A.classes q =
      classCount A.classes q A.exterior.onSource +
        classCount A.classes q (fun i => ¬ A.exterior.onSource i) := by
    simpa only [classSize,true_and] using h
  unfold classT classS classFT classFS
  omega

theorem classSize_positive (q : Fin A.classes.c) : 0<classSize A.classes q := by
  classical
  obtain ⟨i,hi⟩ := A.classes.onto q
  unfold classSize classCount
  apply Finset.card_pos.mpr
  refine ⟨i,?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_true]
  exact hi

theorem classSize_total :
    (∑ q : Fin A.classes.c, classSize A.classes q)=2*A.exterior.m := by
  classical
  simpa [classSize] using classCount_total A (fun _ => True)

theorem classT_total : (∑ q : Fin A.classes.c, classT A.classes q)=3 := by
  classical
  unfold classT
  rw [classCount_total]
  exact (Gamma.corner_extCount_total A.corners
    (fun i => A.exterior.onSource i ∧ A.exterior.tip i)).symm.trans
    (Gamma.corner_source_tip_total A.corners)

theorem classS_total : (∑ q : Fin A.classes.c, classS A.classes q)=4 := by
  classical
  unfold classS
  rw [classCount_total]
  exact (Gamma.corner_extCount_total A.corners
    (fun i => ¬ A.exterior.onSource i ∧ A.exterior.tip i)).symm.trans
    (Gamma.corner_square_tip_total A.corners)

/-- The unique boundary of a tree contains every actual exterior
vertex in that component. No converse is assumed for rank-one blocks. -/
theorem classCount_tree (q : Fin A.classes.c)
    (h : A.corners.rank (A.classes.classCorner q)=0)
    (P : Fin (2*A.exterior.m) → Prop) :
    classCount A.classes q P =
      A.corners.extCount (A.classes.classCorner q) P := by
  classical
  obtain ⟨r,hr,huniq⟩ := A.classes.treeBoundary (A.classes.classCorner q) h
  unfold classCount CornerComponents.extCount
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hi,hp⟩
    exact ⟨(A.classes.cornerExact i).symm.trans (congrArg A.classes.classCorner hi),hp⟩
  · rintro ⟨hi,hp⟩
    exact ⟨(huniq _ ((A.classes.cornerExact i).trans hi)).trans
      (huniq q rfl).symm,hp⟩

theorem classCount_le_corner (q : Fin A.classes.c)
    (P : Fin (2*A.exterior.m) → Prop) :
    classCount A.classes q P ≤
      A.corners.extCount (A.classes.classCorner q) P := by
  classical
  unfold classCount CornerComponents.extCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact ⟨(A.classes.cornerExact i).symm.trans
    (congrArg A.classes.classCorner hi.1),hi.2⟩

theorem classT_tree_or_zero (q : Fin A.classes.c) :
    classT A.classes q = if A.classes.classCorner q=A.corners.Y then 3 else 0 := by
  classical
  by_cases hq : A.classes.classCorner q=A.corners.Y
  · have hr : A.corners.rank (A.classes.classCorner q)=0 := by rw [hq,A.corners.Ytree]
    rw [if_pos hq]
    calc
      classT A.classes q = A.corners.t (A.classes.classCorner q) :=
        classCount_tree A q hr _
      _ = 3 := by rw [Gamma.corner_source_tip_exact,hq,if_pos rfl]
  · rw [if_neg hq]
    have h := classCount_le_corner A q (fun i => A.exterior.onSource i ∧ A.exterior.tip i)
    change classT A.classes q ≤ A.corners.t (A.classes.classCorner q) at h
    rw [Gamma.corner_source_tip_exact,if_neg hq] at h
    omega

/-- A local integer deficit estimate. Its proof is linear arithmetic
with the modular angle identity, not a list of endpoint models. -/
theorem identity_class_deficit (t s f g : ℕ)
    (_ht : t=0 ∨ t=3) (hs : s≤4) (hn : 0<t+s+f+g)
    (ha : (2*(t : ℤ)-3*(s : ℤ)+6*((f : ℤ)-(g : ℤ)))%12=0) :
    12+4*t+3*s ≤ 6*(t+s+f+g) := by
  omega

/-- Geometric upper bound in the mixed identity-holonomy regime,
once the actual angle bracket has been reduced modulo 12. -/
theorem identity_count_upper (hangle : ∀ q : Fin A.classes.c,
    angleUnits A.classes q % 12=0) : A.classes.c+2≤A.exterior.m := by
  classical
  have hs := classS_total A
  have ht := classT_total A
  have hn := classSize_total A
  have hlocal (q : Fin A.classes.c) :
      12+4*classT A.classes q+3*classS A.classes q ≤
        6*classSize A.classes q := by
    have hS : classS A.classes q ≤ 4 := by
      have h := Finset.single_le_sum
        (f := fun r => classS A.classes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
    have hT : classT A.classes q=0 ∨ classT A.classes q=3 := by
      rw [classT_tree_or_zero A q]
      split <;> simp
    have hpos := classSize_positive A q
    rw [classSize_inventory A q] at hpos ⊢
    exact identity_class_deficit _ _ _ _ hT hS hpos (hangle q)
  have hsum := Finset.sum_le_sum (fun q (_ : q∈(Finset.univ : Finset (Fin A.classes.c))) =>
    hlocal q)
  have hconst : (∑ _q : Fin A.classes.c, (12 : ℕ)) = 12*A.classes.c := by
    simp [Nat.mul_comm]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [hconst,hs,ht,hn] at hsum
  omega

theorem mixed_exact_of_angle_residue (M : MixedInfiniteData A.holonomy)
    (hangle : ∀ q : Fin A.classes.c, angleUnits A.classes q % 12=0) :
    A.classes.c+2=A.exterior.m :=
  mixed_count_exact A M (identity_count_upper A hangle)

/-- Seven rigidity identifies the two exceptional classes as tip-free.
This uses the completed component inventory, with the actual tree and
half-turn component identities retained. -/
theorem seven_exceptional_tip_free (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (q : Fin A.classes.c)
    (he : q=H.H1 ∨ q=H.H2) :
    classT A.classes q=0 ∧ classS A.classes q=0 := by
  have hr : A.corners.rank (A.classes.classCorner q)=1 := by
    rcases he with h | h
    · rw [h,H.rankOne]
    · rw [h,← H.sameCorner,H.rankOne]
  have hY : A.classes.classCorner q≠A.corners.Y := by
    intro h
    rw [h,A.corners.Ytree] at hr
    omega
  have hU : A.classes.classCorner q≠V.U := by
    intro h
    rw [h,V.trees.1] at hr
    omega
  have hV : A.classes.classCorner q≠V.V := by
    intro h
    rw [h,V.trees.2] at hr
    omega
  have ht := classT_tree_or_zero A q
  rw [if_neg hY] at ht
  have hs := classCount_le_corner A q (fun i => ¬ A.exterior.onSource i ∧ A.exterior.tip i)
  change classS A.classes q ≤ A.corners.s (A.classes.classCorner q) at hs
  rw [V.otherTips _ hU hV] at hs
  exact ⟨ht,by omega⟩

theorem seven_YH_tip_bound (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) :
    A.corners.s A.corners.Y+A.corners.s (A.classes.classCorner H.H1)<4 := by
  have hY := V.otherTips A.corners.Y (Ne.symm V.distinct.2.1) (Ne.symm V.distinct.2.2)
  have hU : A.classes.classCorner H.H1≠V.U := by
    intro h
    have hh := H.rankOne
    rw [h,V.trees.1] at hh
    omega
  have hV : A.classes.classCorner H.H1≠V.V := by
    intro h
    have hh := H.rankOne
    rw [h,V.trees.2] at hh
    omega
  rw [hY,V.otherTips _ hU hV]
  norm_num

/-- Both seven-pair square-tip trees have exactly two tips per
endpoint class, independently of the number of invisible components. -/
theorem seven_classS_zero_or_two (V : SevenRigidity A.classes) (q : Fin A.classes.c) :
    classS A.classes q=0 ∨ classS A.classes q=2 := by
  by_cases hU : A.classes.classCorner q=V.U
  · right
    have hr : A.corners.rank (A.classes.classCorner q)=0 := by rw [hU,V.trees.1]
    change classCount A.classes q _ = 2
    rw [classCount_tree A q hr,hU]
    exact V.squareTips.1
  · by_cases hV : A.classes.classCorner q=V.V
    · right
      have hr : A.corners.rank (A.classes.classCorner q)=0 := by rw [hV,V.trees.2]
      change classCount A.classes q _ = 2
      rw [classCount_tree A q hr,hV]
      exact V.squareTips.2
    · left
      have hs := classCount_le_corner A q (fun i => ¬ A.exterior.onSource i ∧ A.exterior.tip i)
      change classS A.classes q ≤ A.corners.s (A.classes.classCorner q) at hs
      rw [V.otherTips _ hU hV] at hs
      omega

/-- Every exterior class in the seven-pair half-turn inventory
contains a flat vertex. The two exceptional classes have an odd
positive number of flats. -/
theorem seven_class_flat_positive (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (q : Fin A.classes.c) :
    0<classFT A.classes q+classFS A.classes q := by
  have hpos := classSize_positive A q
  rw [classSize_inventory A q] at hpos
  have ht := classT_tree_or_zero A q
  have hs := seven_classS_zero_or_two A V q
  have ha := H.residue q
  unfold angleUnits at ha
  by_cases he : q=H.H1 ∨ q=H.H2
  · rw [if_pos he] at ha
    obtain ⟨ht0,hs0⟩ := seven_exceptional_tip_free A H V q he
    omega
  · rw [if_neg he] at ha
    by_cases hY : A.classes.classCorner q=A.corners.Y
    · rw [if_pos hY] at ht
      have hsy := V.otherTips A.corners.Y (Ne.symm V.distinct.2.1) (Ne.symm V.distinct.2.2)
      have hle := classCount_le_corner A q (fun i => ¬ A.exterior.onSource i ∧ A.exterior.tip i)
      change classS A.classes q ≤ A.corners.s (A.classes.classCorner q) at hle
      rw [hY,hsy] at hle
      omega
    · rw [if_neg hY] at ht
      omega

theorem seven_flat_total (hm : A.exterior.m=7) :
    (∑ q : Fin A.classes.c, (classFT A.classes q+classFS A.classes q))=7 := by
  have h := classSize_total A
  simp_rw [classSize_inventory A] at h
  simp only [Finset.sum_add_distrib] at h ⊢
  rw [classT_total A,classS_total A,hm] at h
  omega

/-- Singleton existence in the seven-pair case by a five-class
capacity inequality, using the actual seven rigidity record. -/
theorem seven_singleton (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (hm : A.exterior.m=7) :
    classSize A.classes H.H1=1 ∨ classSize A.classes H.H2=1 := by
  classical
  by_contra hn
  have htotal := seven_flat_total A hm
  have hc : A.classes.c=5 := by have := H.cExact; omega
  have he (q : Fin A.classes.c) (hq : q=H.H1 ∨ q=H.H2) :
      3≤classFT A.classes q+classFS A.classes q := by
    obtain ⟨ht,hs⟩ := seven_exceptional_tip_free A H V q hq
    have hpos := seven_class_flat_positive A H V q
    have ha := H.residue q
    rw [if_pos hq] at ha
    unfold angleUnits at ha
    have hsize := classSize_inventory A q
    have hnsize : classSize A.classes q≠1 := by
      intro hh
      rcases hq with h | h
      · exact hn (Or.inl (h ▸ hh))
      · exact hn (Or.inr (h ▸ hh))
    omega
  have hl (q : Fin A.classes.c) :
      1+(if q=H.H1 then 2 else 0)+(if q=H.H2 then 2 else 0) ≤
        classFT A.classes q+classFS A.classes q := by
    by_cases h1 : q=H.H1
    · have h2 : q≠H.H2 := fun h => H.distinct (h1.symm.trans h)
      rw [if_pos h1,if_neg h2]
      have := he q (Or.inl h1)
      omega
    · by_cases h2 : q=H.H2
      · rw [if_neg h1,if_pos h2]
        have := he q (Or.inr h2)
        omega
      · rw [if_neg h1,if_neg h2]
        have := seven_class_flat_positive A H V q
        omega
  have hsum := Finset.sum_le_sum (fun q (_ : q∈(Finset.univ : Finset (Fin A.classes.c))) =>
    hl q)
  have hleft : (∑ q : Fin A.classes.c,
      (1+(if q=H.H1 then 2 else 0)+(if q=H.H2 then 2 else 0) : ℕ)) =
      A.classes.c+4 := by
    simp [Finset.sum_add_distrib] <;> omega
  rw [hleft,htotal,hc] at hsum
  omega

theorem seven_terminalData (H : HalfTurnData A.holonomy)
    (V : SevenRigidity A.classes) (hm : A.exterior.m=7) :
    TerminalData H :=
  terminalData_of_singleton_and_tip_bound A H
    (seven_singleton A H V hm) (seven_YH_tip_bound A H V)

end ActualInventory
end CurvedDudeney.Zeta
