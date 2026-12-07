import CurvedDudeney.Zeta.EnumerationFree.Mixed

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section Singleton

variable (A : ActualFiniteInstance)

theorem singleton_class_unique (i : Fin (2*A.exterior.m))
    (h : classSize A.classes (A.classes.classOf i)=1) :
    ∀ j, A.classes.classOf j=A.classes.classOf i → j=i := by
  classical
  let U := Finset.univ.filter (fun j => A.classes.classOf j=A.classes.classOf i)
  have hu : U.card=1 := by simpa [U,classSize,classCount] using h
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hu
  have hi : i∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  intro j hj
  have hj' : j∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  rw [hk,Finset.mem_singleton] at hi hj'
  exact hj'.trans hi.symm

theorem singleton_class_count (i : Fin (2*A.exterior.m))
    (h : classSize A.classes (A.classes.classOf i)=1)
    (P : Fin (2*A.exterior.m) → Prop) :
    classCount A.classes (A.classes.classOf i) P=if P i then 1 else 0 := by
  classical
  have he : (Finset.univ.filter (fun j =>
      A.classes.classOf j=A.classes.classOf i ∧ P j)) =
      ({i} : Finset (Fin (2*A.exterior.m))).filter P := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hj
      exact ⟨singleton_class_unique A i h j hj.1,hj.2⟩
    · rintro ⟨rfl,hj⟩
      exact ⟨rfl,hj⟩
  unfold classCount
  rw [he]
  by_cases hp : P i
  · have hf : ({i} : Finset _).filter P = {i} := by
      apply Finset.filter_true_of_mem
      intro k hk
      have hk' := Finset.mem_singleton.mp hk
      rw [hk']
      exact hp
    rw [hf,Finset.card_singleton,if_pos hp]
  · simp [hp]

/-- A singleton is a flat vertex in one of the two half-turn classes.
This also excludes a singleton at an original polygon tip. -/
theorem singleton_flat_exceptional (H : HalfTurnData A.holonomy)
    (i : Fin (2*A.exterior.m))
    (h : classSize A.classes (A.classes.classOf i)=1) :
    ¬ A.exterior.tip i ∧
      (A.classes.classOf i=H.H1 ∨ A.classes.classOf i=H.H2) := by
  have hr := H.residue (A.classes.classOf i)
  unfold angleUnits classT classS classFT classFS at hr
  simp only [singleton_class_count A i h] at hr
  by_cases hs : A.exterior.onSource i <;>
    by_cases ht : A.exterior.tip i <;>
    by_cases he : A.classes.classOf i=H.H1 ∨ A.classes.classOf i=H.H2 <;>
    simp_all

/-- If two distinct singleton classes exhaust the exceptional classes,
their corner component has precisely those two exterior vertices. -/
theorem exceptional_component_two_vertices (H : HalfTurnData A.holonomy)
    {i j : Fin (2*A.exterior.m)} (hne : i≠j)
    (hi : classSize A.classes (A.classes.classOf i)=1)
    (hj : classSize A.classes (A.classes.classOf j)=1) :
    ∀ k, A.corners.component (A.exterior.siteOf k)=A.classes.classCorner H.H1 ↔
      k=i ∨ k=j := by
  have hi' := (singleton_flat_exceptional A H i hi).2
  have hj' := (singleton_flat_exceptional A H j hj).2
  have hneq : A.classes.classOf i≠A.classes.classOf j := by
    intro he
    exact hne (singleton_class_unique A j hj i he)
  have hcover : ∀ q, q=H.H1 ∨ q=H.H2 →
      q=A.classes.classOf i ∨ q=A.classes.classOf j := by
    intro q hq
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;>
      rcases hq with hq | hq <;> simp_all
  have hiC : A.classes.classCorner (A.classes.classOf i)=A.classes.classCorner H.H1 := by
    rcases hi' with h | h
    · rw [h]
    · rw [h,← H.sameCorner]
  have hjC : A.classes.classCorner (A.classes.classOf j)=A.classes.classCorner H.H1 := by
    rcases hj' with h | h
    · rw [h]
    · rw [h,← H.sameCorner]
  intro k
  constructor
  · intro hk
    have hck : A.classes.classCorner (A.classes.classOf k)=A.classes.classCorner H.H1 :=
      (A.classes.cornerExact k).trans hk
    have he : A.classes.classOf k=H.H1 ∨ A.classes.classOf k=H.H2 := by
      by_contra hn
      have h0 := H.singleClassTrees (A.classes.classOf k)
        (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
      rw [hck,H.rankOne] at h0
      omega
    rcases hcover _ he with hk' | hk'
    · exact Or.inl (singleton_class_unique A i hi k hk')
    · exact Or.inr (singleton_class_unique A j hj k hk')
  · intro hk
    rcases hk with hk | hk
    · rw [hk]
      exact (A.classes.cornerExact i).symm.trans hiC
    · rw [hk]
      exact (A.classes.cornerExact j).symm.trans hjC

theorem exceptional_component_count (H : HalfTurnData A.holonomy)
    {i j : Fin (2*A.exterior.m)} (hne : i≠j)
    (hi : classSize A.classes (A.classes.classOf i)=1)
    (hj : classSize A.classes (A.classes.classOf j)=1)
    (P : Fin (2*A.exterior.m) → Prop) :
    A.corners.extCount (A.classes.classCorner H.H1) P=
      (if P i then 1 else 0)+(if P j then 1 else 0) := by
  classical
  have he : (Finset.univ.filter (fun k =>
      A.corners.component (A.exterior.siteOf k)=A.classes.classCorner H.H1 ∧ P k)) =
      ({i,j} : Finset (Fin (2*A.exterior.m))).filter P := by
    ext k
    simp [exceptional_component_two_vertices A H hne hi hj k]
  unfold CornerComponents.extCount
  rw [he]
  by_cases hp : P i <;> by_cases hq : P j
  · have hf : ({i,j} : Finset _).filter P = {i,j} := by
      apply Finset.filter_true_of_mem
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with hk | hk
      · rw [hk]; exact hp
      · rw [hk]; exact hq
    rw [hf,if_pos hp,if_pos hq,Finset.card_insert_of_notMem
      (by simpa only [Finset.mem_singleton] using hne),Finset.card_singleton]
  · have hf : ({i,j} : Finset _).filter P = {i} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [hf,Finset.card_singleton,if_pos hp,if_neg hq]
  · have hf : ({i,j} : Finset _).filter P = {j} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      grind
    rw [hf,Finset.card_singleton,if_neg hp,if_pos hq]
  · simp [hp,hq]

/-- Two original singleton flats cannot be on the same polygon:
their rank-one component has no leaves, hence no branches, whereas
its boundary charge would be nonzero. This is an actual consequence
of the shared corner balances, not an assumed terminal certificate. -/
theorem original_singletons_same_placement_impossible (H : HalfTurnData A.holonomy)
    {i j : Fin (2*A.exterior.m)} (hne : i≠j)
    (hmi : i∉A.exterior.added) (hmj : j∉A.exterior.added)
    (hi : classSize A.classes (A.classes.classOf i)=1)
    (hj : classSize A.classes (A.classes.classOf j)=1)
    (hside : A.exterior.onSource i ↔ A.exterior.onSource j) : False := by
  have hti := (singleton_flat_exceptional A H i hi).1
  have htj := (singleton_flat_exceptional A H j hj).1
  let q := A.classes.classCorner H.H1
  have hc (P : Fin (2*A.exterior.m) → Prop) :
      A.corners.extCount q P=(if P i then 1 else 0)+(if P j then 1 else 0) :=
    exceptional_component_count A H hne hi hj P
  have ht : A.corners.t q=0 := by
    unfold CornerComponents.t
    rw [hc]
    simp [hti,htj]
  have hs : A.corners.s q=0 := by
    unfold CornerComponents.s
    rw [hc]
    simp [hti,htj]
  have hKT : A.corners.KT q=0 := by
    unfold CornerComponents.KT
    rw [hc]
    simp [hmi,hmj]
  have hKS : A.corners.KS q=0 := by
    unfold CornerComponents.KS
    rw [hc]
    simp [hmi,hmj]
  have hSigma : A.corners.sigma q=0 := by
    unfold CornerComponents.sigma
    rw [hc]
    simp [hti,htj]
  have hr : A.corners.rank q=1 := H.rankOne
  have hl := A.balance.leaf q
  rw [ht,hs,hKT,hKS,hSigma,hr] at hl
  norm_num at hl
  have hnT : 0≤(A.corners.branches q .source : ℝ) := by positivity
  have hnS : 0≤(A.corners.branches q .target : ℝ) := by positivity
  have hcharge := A.balance.charge q
  rw [ht,hs,hKT,hKS,hSigma] at hcharge
  by_cases hsource : A.exterior.onSource i
  · have hs' := hside.mp hsource
    have hFT : A.corners.FT q=2 := by
      unfold CornerComponents.FT
      rw [hc]
      simp [hsource,hs',hti,htj]
    have hFS : A.corners.FS q=0 := by
      unfold CornerComponents.FS
      rw [hc]
      simp [hsource,hs']
    rw [hFT,hFS] at hcharge
    norm_num at hcharge
    linarith
  · have hs' : ¬ A.exterior.onSource j := fun h => hsource (hside.mpr h)
    have hFT : A.corners.FT q=0 := by
      unfold CornerComponents.FT
      rw [hc]
      simp [hsource,hs']
    have hFS : A.corners.FS q=2 := by
      unfold CornerComponents.FS
      rw [hc]
      simp [hsource,hs',hti,htj]
    rw [hFT,hFS] at hcharge
    norm_num at hcharge
    linarith

/-- Two of the four TerminalData fields are supplied by the preceding
theorem. The singleton existence and branch/tip bound remain explicit. -/
theorem terminalData_of_singleton_and_tip_bound (H : HalfTurnData A.holonomy)
    (hSingleton : classSize A.classes H.H1=1 ∨ classSize A.classes H.H2=1)
    (hTips : A.corners.s A.corners.Y+A.corners.s (A.classes.classCorner H.H1)<4) :
    TerminalData H := by
  refine ⟨hSingleton,hTips,?_,?_⟩
  · intro i j hne hi hj hmi hmj _ _ hsi hsj
    exact original_singletons_same_placement_impossible A H hne hmi hmj hsi hsj
      ⟨fun _ => hj,fun _ => hi⟩
  · intro i j hne hi hj hmi hmj _ _ hsi hsj
    exact original_singletons_same_placement_impossible A H hne hmi hmj hsi hsj
      ⟨fun h => (hi h).elim,fun h => (hj h).elim⟩

end Singleton

end CurvedDudeney.Zeta
