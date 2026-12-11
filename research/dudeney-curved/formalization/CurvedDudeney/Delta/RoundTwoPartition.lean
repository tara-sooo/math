import CurvedDudeney.Delta.RoundTwoArcs

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set

/-- The open intervals between consecutive cut parameters. No uniform
mesh, polygonal approximation or extra cutpoints are used. -/
def ConsecutiveCut (s : Finset ℝ) (u v : ℝ) : Prop :=
  u ∈ s ∧ v ∈ s ∧ u < v ∧ ∀ z ∈ s, ¬ (u < z ∧ z < v)

def cutIntervals (s : Finset ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (s ×ˢ s).filter (fun p => ConsecutiveCut s p.1 p.2)

theorem mem_cutIntervals {s : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ cutIntervals s ↔ ConsecutiveCut s p.1 p.2 := by
  classical
  unfold cutIntervals
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

/-- Every parameter belongs to a closed consecutive interval. Interior
points of the intervals contain no cut parameter. -/
theorem consecutiveCut_cover (s : Finset ℝ) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ u v, ConsecutiveCut s u v ∧ x ∈ Icc u v := by
  classical
  by_cases h : x < 1
  · let L := s.filter (fun z => z ≤ x)
    let R := s.filter (fun z => x < z)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,hx.1⟩⟩
    have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,h⟩⟩
    let u := L.max' hL
    let v := R.min' hR
    have hu := Finset.mem_filter.mp (Finset.max'_mem L hL)
    have hv := Finset.mem_filter.mp (Finset.min'_mem R hR)
    refine ⟨u,v,⟨hu.1,hv.1,lt_of_le_of_lt hu.2 hv.2,?_⟩,hu.2,hv.2.le⟩
    intro z hz hz'
    by_cases hzx : z ≤ x
    · have hzu : z ≤ u := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,hzx⟩)
      exact (not_lt_of_ge hzu) hz'.1
    · have hvz : v ≤ z := Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz,lt_of_not_ge hzx⟩)
      exact (not_lt_of_ge hvz) hz'.2
  · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_gt h)
    subst x
    let L := s.filter (fun z => z < 1)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,by norm_num⟩⟩
    let u := L.max' hL
    have hu := Finset.mem_filter.mp (Finset.max'_mem L hL)
    refine ⟨u,1,⟨hu.1,h1,hu.2,?_⟩,hu.2.le,le_rfl⟩
    intro z hz hz'
    have hzu : z ≤ u := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz,hz'.2⟩)
    exact (not_lt_of_ge hzu) hz'.1

theorem consecutiveCut_interior_disjoint {s : Finset ℝ} {u v p q : ℝ}
    (h : ConsecutiveCut s u v) (h' : ConsecutiveCut s p q)
    (hne : (u,v) ≠ (p,q)) : Disjoint (Ioo u v) (Icc p q) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hp : p ≤ u := by
    by_contra hn
    exact h.2.2.2 p h'.1 ⟨lt_of_not_ge hn,lt_of_le_of_lt hx'.1 hx.2⟩
  have hq : v ≤ q := by
    by_contra hn
    exact h.2.2.2 q h'.2.1 ⟨lt_of_lt_of_le hx.1 hx'.2,lt_of_not_ge hn⟩
  have hpu : p = u := by
    by_contra hn
    exact h'.2.2.2 u h.1 ⟨lt_of_le_of_ne hp hn,lt_of_lt_of_le h.2.2.1 hq⟩
  have hvq : v = q := by
    by_contra hn
    exact h'.2.2.2 v h.2.1 ⟨lt_of_le_of_lt hp h.2.2.1,lt_of_le_of_ne hq hn⟩
  exact hne (Prod.ext hpu.symm hvq)

/-- Exact affine reparametrization of a nondegenerate closed subarc. -/
def subParameter (u v : ArcParameter) (h : u < v) (t : ArcParameter) : ArcParameter :=
  ⟨u.val + (v.val-u.val)*t.val, by
    constructor
    · have hmul := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from le_of_lt h)) t.property.1
      linarith [u.property.1]
    · have hmul := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from le_of_lt h)) (sub_nonneg.mpr t.property.2)
      nlinarith [v.property.2]⟩

theorem subParameter_injective (u v : ArcParameter) (h : u < v) :
    Function.Injective (subParameter u v h) := by
  intro x y he
  apply Subtype.ext
  have hp := congrArg Subtype.val he
  change u.val + (v.val-u.val)*x.val = u.val + (v.val-u.val)*y.val at hp
  have hm : (v.val-u.val)*(x.val-y.val) = 0 := by nlinarith only [hp]
  have hn : v.val-u.val ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)

def subArc (a : Arc) (u v : ArcParameter) (h : u < v) : Arc where
  point := fun t => a.point (subParameter u v h t)
  continuous := a.continuous.comp (by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val))
  injective := a.injective.comp (subParameter_injective u v h)

theorem subArc_start (a : Arc) (u v : ArcParameter) (h : u < v) :
    (subArc a u v h).start = a.point u := by
  apply congrArg a.point
  apply Subtype.ext
  change u.val + (v.val-u.val)*0 = u.val
  ring

theorem subArc_finish (a : Arc) (u v : ArcParameter) (h : u < v) :
    (subArc a u v h).finish = a.point v := by
  apply congrArg a.point
  apply Subtype.ext
  change u.val + (v.val-u.val)*1 = v.val
  ring

theorem subArc_carrier_iff (a : Arc) (u v : ArcParameter) (h : u < v) (x : Plane) :
    x ∈ (subArc a u v h).carrier ↔ ∃ t : ArcParameter,
      u ≤ t ∧ t ≤ v ∧ a.point t = x := by
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨subParameter u v h t,?_,?_,rfl⟩
    · change u.val ≤ u.val+(v.val-u.val)*t.val
      have hm := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from le_of_lt h)) t.property.1
      linarith
    · change u.val+(v.val-u.val)*t.val ≤ v.val
      have hm := mul_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from le_of_lt h)) (sub_nonneg.mpr t.property.2)
      nlinarith
  · rintro ⟨t,ht₁,ht₂,rfl⟩
    have hv : 0 < v.val-u.val := sub_pos.mpr h
    let r : ArcParameter := ⟨(t.val-u.val)/(v.val-u.val),by
      exact ⟨div_nonneg (sub_nonneg.mpr ht₁) hv.le,
        (div_le_iff₀ hv).2 (by linarith [show t.val ≤ v.val from ht₂])⟩⟩
    refine ⟨r,?_⟩
    apply congrArg a.point
    apply Subtype.ext
    change u.val+(v.val-u.val)*((t.val-u.val)/(v.val-u.val)) = t.val
    field_simp [ne_of_gt hv]
    ring

theorem subArc_open_iff (a : Arc) (u v : ArcParameter) (h : u < v) (x : Plane) :
    x ∈ Beta.arcOpen (subArc a u v h) ↔ ∃ t : ArcParameter,
      u < t ∧ t < v ∧ a.point t = x := by
  unfold Beta.arcOpen
  rw [subArc_start,subArc_finish]
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨t,hu,hv,ht⟩ := (subArc_carrier_iff a u v h x).1 hx
    refine ⟨t,lt_of_le_of_ne hu ?_,lt_of_le_of_ne hv ?_,ht⟩
    · intro he
      apply hn
      rw [← ht,← he]
      exact Set.mem_insert _ _
    · intro he
      apply hn
      rw [← ht,he]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · rintro ⟨t,hu,hv,rfl⟩
    refine ⟨(subArc_carrier_iff a u v h _).2 ⟨t,hu.le,hv.le,rfl⟩,?_⟩
    intro hm
    rcases Set.mem_insert_iff.mp hm with he | he
    · exact (ne_of_gt hu) (a.injective he)
    · exact (ne_of_lt hv) (a.injective (Set.mem_singleton_iff.mp he))

/-- Cutpoints on the actual parametrized arc, including its endpoints. -/
def arcCutParameters (a : Arc) (marks : Set Plane) : Set ℝ :=
  {0,1} ∪ {t | ∃ p : ArcParameter, p.val = t ∧ a.point p ∈ marks}

theorem arcCutParameters_finite (a : Arc) (marks : Set Plane) (h : marks.Finite) :
    (arcCutParameters a marks).Finite := by
  unfold arcCutParameters
  apply Set.Finite.union (Set.finite_insert.mpr (Set.finite_singleton _))
  have hf : (a.point ⁻¹' marks).Finite := h.preimage a.injective.injOn
  apply (hf.image Subtype.val).subset
  rintro t ⟨p,hp,hm⟩
  exact ⟨p,hm,hp⟩

theorem arcCutParameters_range (a : Arc) (marks : Set Plane) :
    arcCutParameters a marks ⊆ Icc 0 1 := by
  intro x hx
  rcases hx with hx | ⟨p,rfl,_⟩
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact paramZero.property
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact paramOne.property
  · exact p.property

/-- The subarcs are indexed by the consecutive parameter intervals.
Their new endpoints are actual marks. -/
theorem finite_arc_partition_counted (a : Arc) (marks : Set Plane) (h : marks.Finite) :
    ∃ arcs : Fin (Fintype.card {p : ℝ × ℝ //
        p ∈ cutIntervals (arcCutParameters_finite a marks h).toFinset}) → Arc,
      (∀ i, (arcs i).carrier ⊆ a.carrier) ∧
      (∀ x ∈ a.carrier, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) ∧
      (∀ i b, Beta.arcEnd (arcs i) b ∈ marks ∪ {a.start, a.finish}) := by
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
  refine ⟨arcs,?_,?_,?_,?_,?_⟩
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
  · have hcut (t : ArcParameter) (ht : t.val ∈ s) :
        a.point t ∈ marks ∪ ({a.start, a.finish} : Set Plane) := by
      rcases (Set.Finite.mem_toFinset _).1 ht with hEnd | ⟨p, hp, hm⟩
      · right
        rcases Set.mem_insert_iff.mp hEnd with h0 | h1
        · have he : t = paramZero := Subtype.ext h0
          rw [he]
          exact Set.mem_insert _ _
        · have he : t = paramOne := Subtype.ext (Set.mem_singleton_iff.mp h1)
          rw [he]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · left
        have he : p = t := Subtype.ext hp
        exact he ▸ hm
    intro i b
    cases b
    · change (subArc a (u i) (v i) _).start ∈ _
      rw [subArc_start]
      exact hcut (u i) (hg i).1
    · change (subArc a (u i) (v i) _).finish ∈ _
      rw [subArc_finish]
      exact hcut (v i) (hg i).2.1

/-- A finite interval partition of one actual arc, with disjoint open
interiors and no marks inside a subarc. -/
theorem finite_arc_partition (a : Arc) (marks : Set Plane) (h : marks.Finite) :
    ∃ n : ℕ, ∃ arcs : Fin n → Arc,
      (∀ i, (arcs i).carrier ⊆ a.carrier) ∧
      (∀ x ∈ a.carrier, ∃ i, x ∈ (arcs i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (Beta.arcOpen (arcs i)) (arcs j).carrier) ∧
      (∀ i, Disjoint (Beta.arcOpen (arcs i)) marks) := by
  obtain ⟨arcs, hsub, hcover, hdis, hmarks, _⟩ := finite_arc_partition_counted a marks h
  exact ⟨_, arcs, hsub, hcover, hdis, hmarks⟩

/-- First exits agree for any actual monotone reparametrization of a
matched arc, not only for a chosen parametrization. For an exchanged
endpoint apply this to reverseArc. -/
theorem firstExit_sync (a b : Arc) (r : ℝ) (g : Plane ≃ᵢ Plane)
    (h : ArcParameter ≃o ArcParameter)
    (hm : ∀ t, g (a.point t) = b.point (h t))
    (hstart : g a.start = b.start) (X : FirstExit a r) (Y : FirstExit b r) :
    g X.point = Y.point := by
  let Z : FirstExit b r :=
    { parameter := h X.parameter
      radius_pos := X.radius_pos
      distance := by
        rw [← hm,← hstart,g.isometry.dist_eq]
        exact X.distance
      earlier := by
        intro t ht
        have ht' : h.symm t < X.parameter := by
          have he := h.symm.strictMono ht
          rw [OrderIso.symm_apply_apply] at he
          exact he
        have he := X.earlier (h.symm t) ht'
        have ht_eq := hm (h.symm t)
        rw [OrderIso.apply_symm_apply] at ht_eq
        rw [← ht_eq,← hstart,g.isometry.dist_eq]
        exact he }
  calc
    g X.point = Z.point := hm _
    _ = Y.point := firstExit_point_unique Z Y

end CurvedDudeney.Delta
