import CurvedJ3.PhysicalSkeleton

/-! # The two edges at a marked point of a subdivided Jordan curve

Take the two arms to another marked point. Each incident edge lies on
just one arm. Two edges there would have nested initial intervals in
the arm chart. Finiteness supplies at least one edge on each arm by
closure. No order on the input edge indices is needed.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedJ3.RealStar
open Set CurvedDudeney RegularPolygonJordan.Straight

private theorem initial {a b : Arc} (hs : b.carrier ⊆ a.carrier)
    (hx : a.start ∈ b.carrier) :
    ∃ r : ArcParameter, b.carrier = a.point '' Icc Beta.parameterZero r := by
  obtain ⟨l,r,_,he⟩ := Beta.arc_interval_of_containment a b hs
  obtain ⟨z,hz,h⟩ := he.le hx
  have ez : z = Beta.parameterZero := a.injective h
  rw [ez] at hz
  have el : l = Beta.parameterZero := le_antisymm hz.1 (Beta.parameterZero_le _)
  exact ⟨r,el ▸ he⟩

variable {E : Type*} [Finite E] {C M : Set Plane} {p q : Plane}

theorem two_at_jordan (curve : IsJordanCurve C) (e : E → Arc)
    (sub : ∀ i, (e i).carrier ⊆ C)
    (cov : ∀ x ∈ C, ∃ i, x ∈ (e i).carrier)
    (sep : ∀ i j, i ≠ j → Disjoint (Beta.arcOpen (e i)) (e j).carrier)
    (trim : ∀ i, Disjoint (Beta.arcOpen (e i)) M)
    (hp : p ∈ C) (hq : q ∈ C) (hne : p ≠ q) (pm : p ∈ M) (qm : q ∈ M) :
    ∃ i j, i ≠ j ∧ ∀ k, p ∈ (e k).carrier ↔ k = i ∨ k = j := by
  obtain ⟨A,B,ha,hb,hu,hd⟩ := (Alpha.jordanCurve_iff_upstream.mp curve).two_arcs hp hq hne
  have miss (i : E) : Disjoint (Beta.arcOpen (e i)) (A ∩ B) := by
    rw [hd]
    exact (trim i).mono_right (insert_subset pm (singleton_subset_iff.mpr qm))
  have side (i : E) : (e i).carrier ⊆ A ∨ (e i).carrier ⊆ B := by
    rcases side_of_closed ha.isArc.isClosed hb.isArc.isClosed (Alpha.arc_upstream (e i)).isConnected_diff
        (sdiff_subset.trans ((sub i).trans hu.ge)) (miss i) with h|h
    · exact Or.inl (arc_subset_of_open_subset_closed _ ha.isArc.isClosed h)
    · exact Or.inr (arc_subset_of_open_subset_closed _ hb.isArc.isClosed h)
  have unique (K L : Set Plane) (arc : Schoenflies.IsArcBetween K p q)
      (u : K ∪ L = C) (inter : K ∩ L = {p,q})
      (which : ∀ i, (e i).carrier ⊆ K ∨ (e i).carrier ⊆ L) :
      ∃! i, p ∈ (e i).carrier ∧ (e i).carrier ⊆ K := by
    let S := {i : E // (e i).carrier ⊆ K}
    let T := ⋃ i : S, (e i.1).carrier
    have hc : IsClosed T := isClosed_iUnion_of_finite fun i =>
      (Alpha.arc_upstream (e i.1)).isArc.isClosed
    have hsub : K \ {p,q} ⊆ T := by
      intro x hx
      obtain ⟨i,hi⟩ := cov x (u.le (Or.inl hx.1))
      have hs := (which i).resolve_right (fun h => hx.2 (inter.le ⟨hx.1,h hi⟩))
      exact mem_iUnion.mpr ⟨⟨i,hs⟩,hi⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show p ∈ T from (closure_minimal hsub hc) arc.left_mem_closure_diff)
    refine ⟨i.1,⟨hi,i.2⟩,?_⟩
    rintro j ⟨hj,hjK⟩
    by_contra hn
    obtain ⟨a,hca,hpa,_⟩ := Alpha.arc_of_upstream arc
    obtain ⟨s,hs⟩ := initial (a := a) (b := e i.1) (i.2.trans hca.ge) (hpa ▸ hi)
    obtain ⟨t,ht⟩ := initial (a := a) (b := e j) (hjK.trans hca.ge) (hpa ▸ hj)
    rcases le_total s t with h | h
    · obtain ⟨x,hx⟩ := (Alpha.arc_upstream (e i.1)).isConnected_diff.nonempty
      exact disjoint_left.mp (sep _ _ (Ne.symm hn)) hx
        (ht.ge (image_mono (Icc_subset_Icc le_rfl h) (hs.le hx.1)))
    · obtain ⟨x,hx⟩ := (Alpha.arc_upstream (e j)).isConnected_diff.nonempty
      exact disjoint_left.mp (sep _ _ hn) hx
        (hs.ge (image_mono (Icc_subset_Icc le_rfl h) (ht.le hx.1)))
  obtain ⟨i,⟨hi,ia⟩,ui⟩ := unique A B ha hu hd side
  obtain ⟨j,⟨hj,jb⟩,uj⟩ := unique B A hb ((union_comm B A).trans hu)
    ((inter_comm B A).trans hd) (fun k => (side k).symm)
  refine ⟨i,j,?_,fun k => ⟨fun hk => (side k).imp (fun h => ui k ⟨hk,h⟩)
    (fun h => uj k ⟨hk,h⟩),?_⟩⟩
  · rintro rfl
    obtain ⟨x,hx⟩ := (Alpha.arc_upstream (e i)).isConnected_diff.nonempty
    exact disjoint_left.mp (miss i) hx ⟨ia hx.1,jb hx.1⟩
  · rintro (rfl|rfl)
    · exact hi
    · exact hj

#print axioms two_at_jordan
end CurvedJ3.RealStar
