import CurvedDudeney.Beta.ActualResidual

set_option autoImplicit false

noncomputable section
namespace CurvedDudeney.Beta
open Set

/-- An intrinsic point of an open arc has an interior parameter. -/
private theorem arcOpen_parameter (a : Arc) {x : Plane} (hx : x ∈ arcOpen a) :
    ∃ s ∈ Ioo parameterZero parameterOne, a.point s = x := by
  obtain ⟨s, hs⟩ := hx.1
  have hzero : s ≠ parameterZero := by
    intro h
    apply hx.2
    exact Or.inl (hs.symm.trans (congrArg a.point h))
  have hone : s ≠ parameterOne := by
    intro h
    apply hx.2
    exact Or.inr (show x ∈ ({a.finish} : Set Plane) from
      hs.symm.trans (congrArg a.point h))
  exact ⟨s, ⟨lt_of_le_of_ne (parameterZero_le s) hzero.symm,
    lt_of_le_of_ne (parameter_le_one s) hone⟩, hs⟩

/-- One ordinary point determines the ordinary match throughout an
unmarked open arc. Marks at its endpoints are allowed. -/
theorem ordinary_whole_open_arc {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (a : IntrinsicArc D) (c : Placement)
    (hu : ∀ x ∈ arcOpen a.arc, x ∉ I.marks c a.owner)
    {p q : IntrinsicPoint D} (hp : p.owner = a.owner)
    (hpA : p.point ∈ arcOpen a.arc) (h : Ordinary I c p q) :
    ∀ (x : Plane) (hx : x ∈ arcOpen a.arc), ∃ s : IntrinsicPoint D, s.owner = q.owner ∧
      s.point = ordinaryTransport D c a.owner q.owner x ∧
      Ordinary I c ⟨a.owner, x, a.boundary hx.1⟩ s := by
  intro x hx
  obtain ⟨u, huI, hup⟩ := arcOpen_parameter a.arc hpA
  obtain ⟨v, hvI, hvx⟩ := arcOpen_parameter a.arc hx
  by_cases huv : u = v
  · have hpx : p.point = x := hup.symm.trans ((congrArg a.arc.point huv).trans hvx)
    have hpeq : p = (⟨a.owner, x, a.boundary hx.1⟩ : IntrinsicPoint D) := intrinsic_eq hp hpx
    refine ⟨q, rfl, ?_, hpeq ▸ h⟩
    rw [← hp, ← hpx, ordinaryTransport_point h]
  · have hlr : min u v < max u v := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
      · simpa only [min_eq_right hgt.le, max_eq_left hgt.le] using hgt
    let b := intrinsicInterval a (min u v) (max u v) hlr
    have hb : b.arc.carrier = a.arc.point '' Icc (min u v) (max u v) :=
      intervalSubarc_carrier a.arc (min u v) (max u v) hlr
    have hinside : b.arc.carrier ⊆ arcOpen a.arc := by
      rw [hb]
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨w, rfl⟩, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      have hw0 : parameterZero < w := (lt_min huI.1 hvI.1).trans_le hw.1
      have hw1 : w < parameterOne := hw.2.trans_lt (max_lt huI.2 hvI.2)
      exact ⟨fun h0 => (ne_of_gt hw0) (a.arc.injective h0),
        fun h1 => (ne_of_lt hw1) (a.arc.injective h1)⟩
    have hpB : p.point ∈ b.arc.carrier := by
      rw [hb]
      exact ⟨u, ⟨min_le_left _ _, le_max_left _ _⟩, hup⟩
    have hxB : x ∈ b.arc.carrier := by
      rw [hb]
      exact ⟨v, ⟨min_le_right _ _, le_max_right _ _⟩, hvx⟩
    exact ordinary_whole_arc J b c (fun y hy => hu y (hinside hy)) hp hpB h x hxB

end CurvedDudeney.Beta
