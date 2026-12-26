import CurvedDudeney.Delta.RoundTwoBoundary

/-!
# Marked Jordan subdivisions with no auxiliary endpoints

Strengthens the two subdivision lemmas of CurvedDudeney.Delta
(RoundTwoPartition, RoundTwoBoundary, tara-sooo/math at 1861add9).
The endpoints of the two initial charts are themselves marked, so the
parameter cuts give precisely the marked locations.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set

/-- A finite interval partition of one actual arc, with disjoint open
interiors and no marks inside a subarc. The two-arc decomposition of
each Jordan frontier is the next topological construction. -/
theorem marked_arc_partition (a : Arc) (marks : Set Plane) (h : marks.Finite)
    (hl : a.start ∈ marks) (hr : a.finish ∈ marks) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ i, (arcs i).carrier ⊆ a.carrier) ∧
      (∀ x ∈ a.carrier, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) ∧
      ∀ i, (arcs i).start ∈ marks ∧ (arcs i).finish ∈ marks := by
  classical
  let s := (arcCutParameters_finite a marks h).toFinset
  have hs : ∀ t ∈ s, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    arcCutParameters_range a marks ((Set.Finite.mem_toFinset _).1 ht)
  have h0 : 0 ∈ s := (Set.Finite.mem_toFinset _).2 (Or.inl (by simp))
  have h1 : 1 ∈ s := (Set.Finite.mem_toFinset _).2 (Or.inl (by simp))
  let T := cutIntervals s
  let E := (Fintype.equivFin {p : ℝ × ℝ // p ∈ T}).symm
  let gap (i : Fin (Fintype.card {p : ℝ × ℝ // p ∈ T})) := (E i).val
  have hg (i : Fin (Fintype.card {p : ℝ × ℝ // p ∈ T})) :
      ConsecutiveCut s (gap i).1 (gap i).2 := mem_cutIntervals.mp (E i).property
  let u := fun i => (⟨(gap i).1,hs _ (hg i).1⟩ : ArcParameter)
  let v := fun i => (⟨(gap i).2,hs _ (hg i).2.1⟩ : ArcParameter)
  let arcs := fun i => subArc a (u i) (v i) (show u i < v i from (hg i).2.2.1)
  refine ⟨_,arcs,?_,?_,?_,?_,?_⟩
  · intro i x hx
    obtain ⟨t,_,_,ht⟩ := (subArc_carrier_iff a (u i) (v i) _ x).1 hx
    exact ⟨t,ht⟩
  · rintro x ⟨t,rfl⟩
    obtain ⟨l,r,hg',ht⟩ := consecutiveCut_cover s h0 h1 t.val t.property
    let j : {p : ℝ × ℝ // p ∈ T} := ⟨(l,r),mem_cutIntervals.mpr hg'⟩
    let i := E.symm j
    have he : gap i = (l,r) := congrArg Subtype.val (E.apply_symm_apply j)
    refine ⟨i,(subArc_carrier_iff a (u i) (v i) _ _).2 ⟨t,?_,?_,rfl⟩⟩
    · change (gap i).1 ≤ t.val
      rw [he]
      exact ht.1
    · change t.val ≤ (gap i).2
      rw [he]
      exact ht.2
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨t,ht₁,ht₂,ht⟩ := (subArc_open_iff a (u i) (v i) _ x).1 hx
    obtain ⟨z,hz₁,hz₂,hz⟩ := (subArc_carrier_iff a (u j) (v j) _ x).1 hy
    have he := a.injective (ht.trans hz.symm)
    subst z
    have hne : gap i ≠ gap j := fun he => hij (E.injective (Subtype.ext he))
    exact Set.disjoint_left.mp (consecutiveCut_interior_disjoint (hg i) (hg j) hne)
      (show t.val ∈ Ioo (gap i).1 (gap i).2 from ⟨ht₁,ht₂⟩)
      (show t.val ∈ Icc (gap j).1 (gap j).2 from ⟨hz₁,hz₂⟩)
  · intro i
    rw [Set.disjoint_left]
    intro x hx hm
    obtain ⟨t,ht₁,ht₂,ht⟩ := (subArc_open_iff a (u i) (v i) _ x).1 hx
    have hmem : t.val ∈ s := (Set.Finite.mem_toFinset _).2
      (Or.inr ⟨t,rfl,by rw [ht]; exact hm⟩)
    exact (hg i).2.2.2 t.val hmem ⟨ht₁,ht₂⟩
  · have marked (t : ArcParameter) (ht : t.val ∈ s) : a.point t ∈ marks := by
      have hm : t.val ∈ arcCutParameters a marks := (Set.Finite.mem_toFinset _).mp ht
      rcases hm with pair | ⟨p,hp,hpm⟩
      · rcases Set.mem_insert_iff.mp pair with hz | ho
        · have et : t = paramZero := Subtype.ext hz
          rw [et]
          exact hl
        · have et : t = paramOne := Subtype.ext (Set.mem_singleton_iff.mp ho)
          rw [et]
          exact hr
      · rw [← show p = t from Subtype.ext hp]
        exact hpm
    intro i
    unfold arcs
    rw [subArc_start,subArc_finish]
    exact ⟨marked (u i) (hg i).1,marked (v i) (hg i).2.1⟩

end CurvedDudeney.Delta

namespace CurvedJ3.PolyReplace
open Set CurvedDudeney CurvedDudeney.Delta

/-- Finite subdivision of an actual Jordan curve at given finite marks.
The two marked anchor points are not additional cutpoints. -/
theorem jordan_partition_with_ends {C : Set Plane} (hC : IsJordanCurve C)
    (marks : Set Plane) (hf : marks.Finite) (p q : Plane)
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hpM : p ∈ marks) (hqM : q ∈ marks) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ i, (arcs i).carrier ⊆ C) ∧
      (∀ x ∈ C, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) ∧
      ∀ i, (arcs i).start ∈ marks ∧ (arcs i).finish ∈ marks := by
  obtain ⟨A,B,hA,hB,hcov,hmeet⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs hp hq hpq
  obtain ⟨a,ha,ha0,ha1⟩ := arc_from_upstream hA
  obtain ⟨b,hb,hb0,hb1⟩ := arc_from_upstream hB
  obtain ⟨n,as,hsa,hca,hda,hma,enda⟩ := marked_arc_partition a marks hf
    (ha0 ▸ hpM) (ha1 ▸ hqM)
  obtain ⟨m,bs,hsb,hcb,hdb,hmb,endb⟩ := marked_arc_partition b marks hf
    (hb0 ▸ hpM) (hb1 ▸ hqM)
  have hsuba (i : Fin n) : (as i).carrier ⊆ A := by rw [← ha]; exact hsa i
  have hsubb (j : Fin m) : (bs j).carrier ⊆ B := by rw [← hb]; exact hsb j
  have hcrossa (i : Fin n) (j : Fin m) :
      Disjoint (Beta.arcOpen (as i)) (bs j).carrier := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ A ∩ B := ⟨hsuba i hx.1,hsubb j hy⟩
    rw [hmeet] at h
    have hm : x ∈ marks := by
      rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact hpM
      · rw [Set.mem_singleton_iff] at h'
        rwa [h']
    exact Set.disjoint_left.mp (hma i) hx hm
  have hcrossb (i : Fin m) (j : Fin n) :
      Disjoint (Beta.arcOpen (bs i)) (as j).carrier := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ A ∩ B := ⟨hsuba j hy,hsubb i hx.1⟩
    rw [hmeet] at h
    have hm : x ∈ marks := by
      rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact hpM
      · rw [Set.mem_singleton_iff] at h'
        rwa [h']
    exact Set.disjoint_left.mp (hmb i) hx hm
  let E := Fintype.equivFin (Fin n ⊕ Fin m)
  let family : Fin n ⊕ Fin m → Arc := Sum.elim as bs
  have hc (i : Fin n ⊕ Fin m) : (family i).carrier ⊆ C := by
    cases i with
    | inl i => exact (hsuba i).trans (hcov ▸ subset_union_left)
    | inr i => exact (hsubb i).trans (hcov ▸ subset_union_right)
  have hd (i j : Fin n ⊕ Fin m) (hne : i ≠ j) :
      Disjoint (Beta.arcOpen (family i)) (family j).carrier := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hda i j (fun h => hne (congrArg Sum.inl h))
      | inr j => exact hcrossa i j
    | inr i =>
      cases j with
      | inl j => exact hcrossb i j
      | inr j => exact hdb i j (fun h => hne (congrArg Sum.inr h))
  have hm (i : Fin n ⊕ Fin m) : Disjoint (Beta.arcOpen (family i)) marks := by
    cases i with
    | inl i => exact hma i
    | inr j => exact hmb j
  refine ⟨_,fun i => family (E.symm i),fun i => hc _,?_,?_,fun i => hm _,?_⟩
  · intro x hx
    rw [← hcov] at hx
    rcases hx with hx | hx
    · rw [← ha] at hx
      obtain ⟨i,hi⟩ := hca x hx
      refine ⟨E (.inl i), ?_⟩
      change x ∈ (family (E.symm (E (.inl i)))).carrier
      rw [Equiv.symm_apply_apply]
      exact hi
    · rw [← hb] at hx
      obtain ⟨j,hj⟩ := hcb x hx
      refine ⟨E (.inr j), ?_⟩
      change x ∈ (family (E.symm (E (.inr j)))).carrier
      rw [Equiv.symm_apply_apply]
      exact hj
  · intro i j hij
    exact hd _ _ (fun h => hij (E.symm.injective h))
  · have ends (i : Fin n ⊕ Fin m) :
        (family i).start ∈ marks ∧ (family i).finish ∈ marks := by
      cases i with
      | inl i => exact enda i
      | inr j => exact endb j
    exact fun i => ends (E.symm i)

#print axioms jordan_partition_with_ends
end CurvedJ3.PolyReplace
