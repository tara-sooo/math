import Mathlib

/-! E10: geometric halfspace clipping and closed owner-cell recovery.
No triangulation generic-position hypothesis. The conforming boundary
edge lists and finite support-line extraction are separate. -/
namespace DudeneyReflections.E.Round10
open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def upperCell (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ) : Set Plane :=
  C ∩ L ⁻¹' Ici a

def lowerCell (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ) : Set Plane :=
  C ∩ L ⁻¹' Iic a

theorem upperCell_interior (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hL : Function.Surjective L) :
    interior (upperCell C L a)=interior C ∩ L ⁻¹' Ioi a := by
  rw [upperCell,interior_inter,L.interior_preimage hL,interior_Ici]

theorem lowerCell_interior (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hL : Function.Surjective L) :
    interior (lowerCell C L a)=interior C ∩ L ⁻¹' Iio a := by
  rw [lowerCell,interior_inter,L.interior_preimage hL,interior_Iic]

theorem clip_cover (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ) :
    upperCell C L a ∪ lowerCell C L a=C := by
  ext x
  simp only [upperCell,lowerCell,mem_union,mem_inter_iff,mem_preimage,mem_Ici,mem_Iic]
  exact ⟨fun h => h.elim And.left And.left,fun h => (le_total a (L x)).elim
    (fun hp => Or.inl ⟨h,hp⟩) (fun hm => Or.inr ⟨h,hm⟩)⟩

theorem clip_disjoint_interiors (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hL : Function.Surjective L) :
    Disjoint (interior (upperCell C L a)) (interior (lowerCell C L a)) := by
  rw [upperCell_interior C L a hL,lowerCell_interior C L a hL,Set.disjoint_left]
  intro x hx hy
  exact (not_lt_of_ge (le_of_lt (show a < L x from hx.2))) (show L x < a from hy.2)

theorem upperCell_convex (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hC : Convex ℝ C) : Convex ℝ (upperCell C L a) := by
  apply hC.inter
  exact (convex_Ici a).linear_preimage L.toLinearMap

theorem lowerCell_convex (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hC : Convex ℝ C) : Convex ℝ (lowerCell C L a) := by
  apply hC.inter
  exact (convex_Iic a).linear_preimage L.toLinearMap

/-- A proper line cut produces two full-dimensional closed convex cells.
The proof uses openness of the linear form on the interior, so tangency
and coincident boundary lines are not treated as proper cuts. -/
theorem proper_clip (C : Set Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (hC : Convex ℝ C) (hc : IsCompact C) (hL : Function.Surjective L)
    (x : Plane) (hx : x∈interior C) (hxa : L x=a) :
    IsCompact (upperCell C L a) ∧ IsCompact (lowerCell C L a) ∧
    (interior (upperCell C L a)).Nonempty ∧
    (interior (lowerCell C L a)).Nonempty ∧
    closure (interior (upperCell C L a))=upperCell C L a ∧
    closure (interior (lowerCell C L a))=lowerCell C L a := by
  have ho := L.isOpenMap hL (interior C) isOpen_interior
  have ha : a∈L '' interior C := ⟨x,hx,hxa⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho a ha
  have hplus : a+r/2∈L '' interior C := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show a+r/2-a=r/2 by ring,abs_of_pos (by positivity)]
    linarith)
  have hminus : a-r/2∈L '' interior C := hball (by
    rw [Metric.mem_ball,Real.dist_eq,show a-r/2-a= -(r/2) by ring,abs_neg,abs_of_pos (by positivity)]
    linarith)
  obtain ⟨p,hp,hpa⟩ := hplus
  obtain ⟨q,hq,hqa⟩ := hminus
  have hU : IsCompact (upperCell C L a) :=
    hc.inter_right (isClosed_Ici.preimage L.continuous)
  have hD : IsCompact (lowerCell C L a) :=
    hc.inter_right (isClosed_Iic.preimage L.continuous)
  have hnU : (interior (upperCell C L a)).Nonempty := by
    rw [upperCell_interior C L a hL]
    exact ⟨p,hp,show a<L p by linarith⟩
  have hnD : (interior (lowerCell C L a)).Nonempty := by
    rw [lowerCell_interior C L a hL]
    exact ⟨q,hq,show L q<a by linarith⟩
  refine ⟨hU,hD,hnU,hnD,?_,?_⟩
  · rw [(upperCell_convex C L a hC).closure_interior_eq_closure_of_nonempty_interior hnU,
      hU.isClosed.closure_eq]
  · rw [(lowerCell_convex C L a hC).closure_interior_eq_closure_of_nonempty_interior hnD,
      hD.isClosed.closure_eq]

/-- Connected chambers disjoint from the frontier of a closed piece
are either wholly in its interior or wholly outside. -/
theorem chamber_owner_constant {X : Type*} [TopologicalSpace X]
    (U P : Set X) (hU : IsPreconnected U) (_hP : IsClosed P)
    (havoid : Disjoint U (frontier P)) (hx : (U ∩ P).Nonempty) :
    U⊆interior P := by
  apply hU.subset_of_closure_inter_subset isOpen_interior
  · obtain ⟨x,hxU,hxP⟩ := hx
    refine ⟨x,hxU,?_⟩
    by_contra hn
    exact Set.disjoint_left.mp havoid hxU ⟨subset_closure hxP,hn⟩
  · intro x hx
    by_contra hn
    exact Set.disjoint_left.mp havoid hx.2 ⟨closure_mono interior_subset hx.1,hn⟩

/-- Every connected nonempty open cell avoiding piece frontiers has a
unique interior owner, from the actual cover and disjoint interiors. -/
theorem chamber_unique_owner {X I : Type*} [TopologicalSpace X]
    (U : Set X) (P : I → Set X) (hne : U.Nonempty)
    (hU : IsPreconnected U) (hP : ∀ i,IsClosed (P i))
    (hcover : U⊆⋃ i,P i)
    (havoid : ∀ i,Disjoint U (frontier (P i)))
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃! i, U⊆interior (P i) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  have h := chamber_owner_constant U (P i) hU (hP i) (havoid i) ⟨x,hx,hi⟩
  refine ⟨i,h,?_⟩
  intro j hj
  by_contra hn
  exact Set.disjoint_left.mp (hdis hn) (hj hx) (h hx)

/-- A finite union of closed owned cells recovers the whole regular
closed piece, once the interiors of those cells cover a dense subset
of its interior. No discarded line or vertex can become a missing piece. -/
theorem owned_cells_exact {X I : Type*} [TopologicalSpace X] [Fintype I]
    (P : Set X) (C : I → Set X) (hP : closure (interior P)=P)
    (hc : ∀ i,IsClosed (C i)) (hsub : ∀ i,C i⊆P)
    (hdense : interior P⊆closure (⋃ i,interior (C i))) :
    (⋃ i,C i)=P := by
  apply Subset.antisymm
  · exact iUnion_subset hsub
  · rw [← hP]
    apply closure_minimal _ (isClosed_iUnion_of_finite hc)
    exact hdense.trans (closure_minimal (iUnion_mono fun _ => interior_subset)
      (isClosed_iUnion_of_finite hc))

#print axioms upperCell_interior
#print axioms lowerCell_interior
#print axioms clip_cover
#print axioms clip_disjoint_interiors
#print axioms upperCell_convex
#print axioms lowerCell_convex
#print axioms proper_clip
#print axioms chamber_owner_constant
#print axioms chamber_unique_owner
#print axioms owned_cells_exact
/-- Recover closed owner pieces without a separate density assumption.
Regular closure and disjoint interiors exclude even boundary contacts
of another owner inside the given owner's open interior. -/
theorem interior_disjoint_other_closed {X : Type*} [TopologicalSpace X]
    (P Q : Set X) (hq : closure (interior Q)=Q)
    (hd : Disjoint (interior P) (interior Q)) :
    Disjoint (interior P) Q := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [← hq] at hy
  obtain ⟨z,hzP,hzQ⟩ := mem_closure_iff.1 hy (interior P) isOpen_interior hx
  exact Set.disjoint_left.mp hd hzP hzQ

theorem labelled_cells_exact {X I J : Type*} [TopologicalSpace X] [Fintype J]
    (P : I → Set X) (C : J → Set X) (label : J → I)
    (hP : ∀ i,closure (interior (P i))=P i)
    (hC : ∀ j,IsClosed (C j)) (hsub : ∀ j,C j⊆P (label j))
    (hcover : (⋃ j,C j)=(⋃ i,P i))
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∀ i,(⋃ j : {j // label j=i},C j.1)=P i := by
  classical
  intro i
  apply Subset.antisymm
  · apply iUnion_subset
    intro j
    simpa only [j.2] using hsub j.1
  · rw [← hP i]
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun j : {j // label j=i} => hC j.1))
    intro x hx
    have hu : x∈⋃ j,C j := by rw [hcover]; exact mem_iUnion.mpr ⟨i,interior_subset hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    have hji : label j=i := by
      by_contra hn
      exact Set.disjoint_left.mp (interior_disjoint_other_closed (P i) (P (label j))
        (hP (label j)) (hdis (Ne.symm hn))) hx (hsub j hj)
    exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩

/-- Exact crossing parameter, including uniqueness, for an affine line
on an elementary straight segment. Strict opposite signs only. -/
theorem segment_crossing_parameter (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (u v : Plane) (hu : L u < a) (hv : a < L v) :
    ∃! t : ℝ, 0<t ∧ t<1 ∧ L ((1-t) • u+t • v)=a := by
  have hd : 0 < L v-L u := by linarith
  let t := (a-L u)/(L v-L u)
  have ht0 : 0<t := div_pos (by linarith) hd
  have ht1 : t<1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hte : t*(L v-L u)=a-L u := (div_mul_cancel₀ _ hd.ne')
  refine ⟨t,⟨ht0,ht1,?_⟩,?_⟩
  · simp only [map_add,map_smul,smul_eq_mul]
    nlinarith
  · intro s hs
    obtain ⟨_,_,he⟩ := hs
    simp only [map_add,map_smul,smul_eq_mul] at he
    apply (mul_right_cancel₀ hd.ne')
    nlinarith

#print axioms interior_disjoint_other_closed
#print axioms labelled_cells_exact
#print axioms segment_crossing_parameter

/-! Finite sign arrangement. Construct all closed cells at once; the
positive-dimensional ones cover the regular closed target. No cell
edge list is assumed for the ownership part of the extraction. -/
def signHalf (L : Plane →L[ℝ] ℝ) (a : ℝ) (b : Bool) : Set Plane :=
  if b then L ⁻¹' Ici a else L ⁻¹' Iic a

def signCell {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) (s : I → Bool) : Set Plane :=
  K ∩ ⋂ i,signHalf (L i) (a i) (s i)

theorem signCell_cover {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) : (⋃ s : I → Bool,signCell K L a s)=K := by
  classical
  apply Subset.antisymm
  · exact iUnion_subset (fun _ => inter_subset_left)
  · intro x hx
    let s : I → Bool := fun i => decide (a i≤L i x)
    refine mem_iUnion.mpr ⟨s,hx,mem_iInter.mpr ?_⟩
    intro i
    by_cases h : a i≤L i x
    · simpa [s,signHalf,h] using h
    · have h' : L i x≤a i := le_of_not_ge h
      simpa [s,signHalf,h] using h'

theorem signCell_convex {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) (s : I → Bool) (hK : Convex ℝ K) :
    Convex ℝ (signCell K L a s) := by
  apply hK.inter
  apply convex_iInter
  intro i
  cases h : s i with
  | false => simpa [signHalf,h] using (convex_Iic (a i)).linear_preimage (L i).toLinearMap
  | true => simpa [signHalf,h] using (convex_Ici (a i)).linear_preimage (L i).toLinearMap

theorem signCell_compact {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) (s : I → Bool) (hK : IsCompact K) :
    IsCompact (signCell K L a s) := by
  apply hK.inter_right
  apply isClosed_iInter
  intro i
  cases h : s i with
  | false => simpa [signHalf,h] using isClosed_Iic.preimage (L i).continuous
  | true => simpa [signHalf,h] using isClosed_Ici.preimage (L i).continuous

theorem signCell_strict {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) (s : I → Bool) (hL : ∀ i,Function.Surjective (L i))
    {x : Plane} (hx : x∈interior (signCell K L a s)) (i : I) :
    (s i=true → a i<L i x) ∧ (s i=false → L i x<a i) := by
  have hsub : signCell K L a s⊆signHalf (L i) (a i) (s i) :=
    inter_subset_right.trans (iInter_subset _ i)
  have h := interior_mono hsub hx
  constructor
  · intro hs
    rw [signHalf,if_pos (by simpa using hs),(L i).interior_preimage (hL i),interior_Ici] at h
    exact h
  · intro hs
    rw [signHalf,if_neg (by simp [hs]),(L i).interior_preimage (hL i),interior_Iic] at h
    exact h

theorem signCell_pairwise {I : Type*} (K : Set Plane) (L : I → Plane →L[ℝ] ℝ)
    (a : I → ℝ) (hL : ∀ i,Function.Surjective (L i)) :
    Pairwise (fun s t : I → Bool => Disjoint (interior (signCell K L a s))
      (interior (signCell K L a t))) := by
  intro s t hst
  rw [Set.disjoint_left]
  intro x hx hy
  apply hst
  funext i
  have h1 := signCell_strict K L a s hL hx i
  have h2 := signCell_strict K L a t hL hy i
  cases hs : s i <;> cases ht : t i
  · rfl
  · exact False.elim ((not_lt_of_ge (le_of_lt (h2.1 ht))) (h1.2 hs))
  · exact False.elim ((not_lt_of_ge (le_of_lt (h1.1 hs))) (h2.2 ht))
  · rfl

theorem finite_closed_empty_interiors {X I : Type*} [TopologicalSpace X] [Fintype I]
    (C : I → Set X) (hc : ∀ i,IsClosed (C i)) (he : ∀ i,interior (C i)=∅) :
    interior (⋃ i,C i)=∅ := by
  classical
  have h : ∀ T : Finset I, interior (⋃ i∈T,C i)=∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [show (⋃ j∈insert i T,C j)=C i ∪ ⋃ j∈T,C j by
        ext x
        simp [Finset.mem_insert,or_and_right]
        aesop,interior_union_isClosed_of_interior_empty (hc i) ih,he i]
  simpa using h Finset.univ

theorem prune_closed_empty_cells {X I : Type*} [TopologicalSpace X] [Fintype I]
    (K : Set X) (C : I → Set X) (hK : closure (interior K)=K)
    (hc : ∀ i,IsClosed (C i)) (hcover : (⋃ i,C i)=K) :
    (⋃ i : {i // (interior (C i)).Nonempty}, C i.1)=K := by
  classical
  let U := ⋃ i : {i // (interior (C i)).Nonempty},C i.1
  let D := ⋃ i : {i // ¬(interior (C i)).Nonempty},C i.1
  have hu : IsClosed U := isClosed_iUnion_of_finite (fun i => hc i.1)
  have hd : interior D=∅ := finite_closed_empty_interiors
    (fun i : {i // ¬(interior (C i)).Nonempty} => C i.1)
    (fun i => hc i.1) (fun i => Set.not_nonempty_iff_eq_empty.mp i.2)
  have hUD : K=U∪D := by
    rw [← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases h : (interior (C i)).Nonempty
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · rintro (hx|hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.1,hi⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.1,hi⟩
  have hint : interior K=interior U := by rw [hUD,interior_union_isClosed_of_interior_empty hu hd]
  change U=K
  apply Subset.antisymm
  · rw [hUD]; exact subset_union_left
  · rw [← hK,hint]
    exact closure_minimal interior_subset hu

/-- All nondegenerate chambers of a finite support-line arrangement
are actual compact convex cells, and they recover each regular closed
piece exactly. The finite boundary-line cover is the sole remaining
triangle-to-line premise of this theorem. -/
theorem sign_arrangement_owner_cover {I J : Type*} [Fintype I]
    (K : Set Plane) (P : J → Set Plane) (L : I → Plane →L[ℝ] ℝ) (a : I → ℝ)
    (hc : IsCompact K) (hK : Convex ℝ K) (hreg : closure (interior K)=K)
    (hL : ∀ i,Function.Surjective (L i)) (hP : ∀ j,closure (interior (P j))=P j)
    (hcover : (⋃ j,P j)=K)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j))))
    (hline : ∀ j,frontier (P j)⊆⋃ i,{x | L i x=a i}) :
    ∃ label : {s : I → Bool // (interior (signCell K L a s)).Nonempty} → J,
      ∀ j, (⋃ s : {s : {s : I → Bool // (interior (signCell K L a s)).Nonempty} // label s=j},
        signCell K L a s.1.1)=P j := by
  classical
  let T := {s : I → Bool // (interior (signCell K L a s)).Nonempty}
  let C : T → Set Plane := fun s => signCell K L a s.1
  have hPc : ∀ j,IsClosed (P j) := fun j => by rw [← hP j]; exact isClosed_closure
  have hCc : ∀ s,IsClosed (C s) := fun s => (signCell_compact K L a s.1 hc).isClosed
  have hex : ∀ s : T,∃ j,interior (C s)⊆interior (P j) := by
    intro s
    apply ExistsUnique.exists
    apply chamber_unique_owner (interior (C s)) P s.2
      ((signCell_convex K L a s.1 hK).interior.isPreconnected) hPc
    · rw [hcover]
      exact interior_subset.trans inter_subset_left
    · intro j
      rw [Set.disjoint_left]
      intro x hx hj
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hline j hj)
      have h := signCell_strict K L a s.1 hL hx i
      cases hs : s.1 i with
      | false => exact (ne_of_lt (h.2 hs)) hi
      | true => exact (ne_of_gt (h.1 hs)) hi
    · exact hdis
  choose label hl using hex
  have hsub : ∀ s,C s⊆P (label s) := by
    intro s
    have he : closure (interior (C s))=C s :=
      ((signCell_convex K L a s.1 hK).closure_interior_eq_closure_of_nonempty_interior s.2).trans (hCc s).closure_eq
    rw [← he]
    exact closure_minimal ((hl s).trans interior_subset) (hPc _)
  have hcov : (⋃ s,C s)=⋃ j,P j := by
    rw [hcover]
    exact prune_closed_empty_cells K (signCell K L a) hreg
      (fun s => (signCell_compact K L a s hc).isClosed) (signCell_cover K L a)
  exact ⟨label,labelled_cells_exact P C label hP hCc hsub hcov hdis⟩

#print axioms signCell_cover
#print axioms signCell_convex
#print axioms signCell_compact
#print axioms signCell_strict
#print axioms signCell_pairwise
#print axioms finite_closed_empty_interiors
#print axioms prune_closed_empty_cells
#print axioms sign_arrangement_owner_cover

end DudeneyReflections.E.Round10
