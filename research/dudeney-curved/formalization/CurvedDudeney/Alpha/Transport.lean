import CurvedDudeney.Alpha.Topology

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Alpha

open Set unitInterval
open Schoenflies (IsLoop IsArcBetween concatenate concatenate_of_le sideRight sideTop sideLeft sideBottom cornerSE cornerSW cornerNE isArcBetween_sideRight isArcBetween_upperSides upperSides_meet_lowerSides mem_sideRight isArcBetween_sideBottom sideBottom_meet_sideRight mem_sideBottom jordan_schoenflies_of_homeomorph)

/-- The common Arc is an upstream simple arc, with its actual endpoints. -/
theorem arc_upstream (a : Arc) : Schoenflies.IsArcBetween a.carrier a.start a.finish := by
  classical
  let f : ℝ → Plane := fun t => if ht : t ∈ I then a.point ⟨t, ht⟩ else 0
  have hf (t : ℝ) (ht : t ∈ I) : f t = a.point ⟨t, ht⟩ := dif_pos ht
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict I f = a.point := by
      funext t
      exact hf t t.property
    rw [he]
    exact a.continuous
  · intro x hx y hy he
    rw [hf x hx, hf y hy] at he
    exact congrArg Subtype.val (a.injective he)
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (hf t ht).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, hf t t.property⟩
  · exact hf 0 Schoenflies.zero_mem_I
  · exact hf 1 Schoenflies.one_mem_I

theorem arc_start_ne_finish (a : Arc) : a.start ≠ a.finish := by
  intro h
  have he := congrArg Subtype.val (a.injective h)
  change (0 : ℝ) = 1 at he
  norm_num at he

theorem homeomorph_bounded_image (H : Plane ≃ₜ Plane) (S : Set Plane) :
    Bornology.IsBounded (H '' S) ↔ Bornology.IsBounded S := by
  have fwd (F : Plane ≃ₜ Plane) (T : Set Plane) (h : Bornology.IsBounded T) :
      Bornology.IsBounded (F '' T) :=
    (h.isCompact_closure.image F.continuous).isBounded.subset (image_mono subset_closure)
  constructor
  · intro h
    have hh := fwd H.symm (H '' S) h
    rwa [← image_comp, show (H.symm ∘ H : Plane → Plane) = id by funext x; exact H.symm_apply_apply x,
      image_id] at hh
  · exact fwd H S

theorem homeomorph_image_inside (H : Plane ≃ₜ Plane) (C : Set Plane) :
    H '' jordanInside C = jordanInside (H '' C) := by
  ext y
  obtain ⟨x, rfl⟩ := H.surjective y
  have hm : H x ∉ H '' C ↔ x ∉ C := by simp
  constructor
  · rintro ⟨z, hz, he⟩
    have e : z = x := H.injective he
    subst z
    refine ⟨hm.mpr hz.1, ?_⟩
    have hc := H.image_connectedComponentIn (s := Cᶜ) (x := x) hz.1
    rw [H.image_compl] at hc
    rw [← hc]
    exact (homeomorph_bounded_image H _).mpr hz.2
  · intro hy
    have hx : x ∉ C := hm.mp hy.1
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have hc := H.image_connectedComponentIn (s := Cᶜ) (x := x) hx
    rw [H.image_compl] at hc
    exact (homeomorph_bounded_image H _).mp (hc.symm ▸ hy.2)

/-- The exact actual Jordan piece, transported by a plane homeomorphism.
Boundedness is preserved here by compact closures, not by a Lipschitz premise. -/
theorem jordanPiece_image (H : Plane ≃ₜ Plane) {S : Set Plane} (h : IsJordanPiece S) :
    IsJordanPiece (H '' S) := by
  obtain ⟨C, ⟨f, hf, hi, rfl⟩, rfl⟩ := h
  refine ⟨H '' range f, ⟨H ∘ f, H.continuous.comp hf, H.injective.comp hi,
    range_comp H f⟩, ?_⟩
  rw [image_union, homeomorph_image_inside]

/-- A prescribed arc on a Jordan loop can be sent onto a single straight
side, without assuming the original arc to be polygonal. -/
theorem straighten_arc {P A : Set Plane} {p q : Plane}
    (hP : Schoenflies.IsArcBetween P p q) (hA : Schoenflies.IsArcBetween A q p)
    (hmeet : ∀ z ∈ P, z ∈ A → z = p ∨ z = q) :
    ∃ H : Plane ≃ₜ Plane, H '' P = Schoenflies.sideBottom := by
  obtain ⟨f, hfc, hfi, hfP, hf0, hf1⟩ := hP
  obtain ⟨g, hgc, hgi, hgA, hg0, hg1⟩ := hA
  have hmid : f 1 = g 0 := hf1.trans hg0.symm
  have hclose : g 1 = f 0 := hg1.trans hf0.symm
  have hloop : IsLoop (concatenate f g) := IsLoop.concatenate hfc hfi hgc hgi hmid hclose
    (by
      intro z hz hz'
      rw [hfP] at hz
      rw [hgA] at hz'
      simpa only [hf0, hf1] using hmeet z hz hz')
  have htail : IsArcBetween (sideRight ∪ (sideTop ∪ sideLeft)) cornerSE cornerSW :=
    isArcBetween_sideRight.concatenate isArcBetween_upperSides (by
      intro z hz hz'
      rcases upperSides_meet_lowerSides z hz' (Or.inr hz) with he | he
      · exact he
      · exfalso
        subst z
        have hh := mem_sideRight.mp hz
        norm_num [cornerSW, Schoenflies.Plane.mk] at hh)
  obtain ⟨u, huc, hui, huP, hu0, hu1⟩ := isArcBetween_sideBottom
  obtain ⟨v, hvc, hvi, hvA, hv0, hv1⟩ := htail
  have hmid' : u 1 = v 0 := hu1.trans hv0.symm
  have hclose' : v 1 = u 0 := hv1.trans hu0.symm
  have hloop' : IsLoop (concatenate u v) := IsLoop.concatenate huc hui hvc hvi hmid' hclose'
    (by
      intro z hz hz'
      rw [huP] at hz
      rw [hvA] at hz'
      rw [hu0, hu1]
      rcases hz' with hz' | hz'
      · exact Or.inr (sideBottom_meet_sideRight z hz hz')
      · rcases upperSides_meet_lowerSides z hz' (Or.inl hz) with he | he
        · exfalso
          subst z
          have hh := mem_sideBottom.mp hz
          norm_num [cornerNE, Schoenflies.Plane.mk] at hh
        · exact Or.inl he)
  obtain ⟨e, he⟩ := hloop.exists_homeomorph hloop'
  obtain ⟨H, hH⟩ := jordan_schoenflies_of_homeomorph
    ⟨concatenate f g, hloop, rfl⟩ ⟨concatenate u v, hloop', rfl⟩ e
  have hm (t : ℝ) (ht : t ∈ I) : H (f t) = u t := by
    have ht' : t / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hle : t / 2 ≤ 1 / 2 := by linarith [ht.2]
    have heq := (hH ⟨concatenate f g (t / 2), mem_image_of_mem _ ht'⟩).trans (he _ ht')
    change H (concatenate f g (t / 2)) = concatenate u v (t / 2) at heq
    rw [concatenate_of_le hle, concatenate_of_le hle, show 2 * (t / 2) = t by ring] at heq
    exact heq
  refine ⟨H, ?_⟩
  rw [← hfP, ← huP]
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (hm t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨f t, ⟨t, ht, rfl⟩, hm t ht⟩

#print axioms arc_upstream
#print axioms homeomorph_image_inside
#print axioms straighten_arc

end CurvedDudeney.Alpha
