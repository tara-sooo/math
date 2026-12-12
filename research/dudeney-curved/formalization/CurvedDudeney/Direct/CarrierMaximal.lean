import CurvedDudeney.Direct.Carrier

/-!
Maximality on a physical line. Any convex portion of one placed frontier
on that line meeting a selected interval belongs to the interval. This
also deals with a single common endpoint, without a prior subdivision.
-/

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta
variable {D : Three} {I : Incidence D} {F : Skeleton I}

/-- A closed intrinsic interval gives an admissible competitor for
maximality, with its actual endpoints. -/
private theorem competitor (k : Key F) {s t : ℝ} (st : s < t)
    (sub : raw k '' Icc s t ⊆ frontier (D.pieces (rep k).owner)) :
    ∃ b : IntrinsicArc D, b.owner = (rep k).owner ∧ b.arc.IsStraight ∧
      b.arc.carrier = raw k '' Icc s t := by
  let x := raw k s
  let y := raw k t
  have ne : x ≠ y := by
    intro e
    have h := raw_dist k s t
    rw [show raw k s = raw k t from e, dist_self] at h
    exact st.ne (sub_eq_zero.mp (abs_eq_zero.mp h.symm))
  let b : Arc :=
    { point := fun u => AffineMap.lineMap x y (u : ℝ)
      continuous := AffineMap.lineMap_continuous.comp continuous_subtype_val
      injective := fun _ _ e => Subtype.ext (AffineMap.lineMap_injective ℝ ne e) }
  have eq : b.carrier = segment ℝ x y := by
    rw [segment_eq_image_lineMap]
    ext z
    exact ⟨fun ⟨u, h⟩ => ⟨u.val, u.property, h⟩, fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩⟩
  have car : b.carrier = raw k '' Icc s t := eq.trans (interval_image _ st.le).symm
  refine ⟨⟨(rep k).owner, b, car ▸ sub⟩, rfl, ?_, car⟩
  change b.carrier = segment ℝ b.start b.finish
  rw [eq]
  simp [b, Arc.start, Arc.finish]

theorem maximal (S : SkeletonCertificate F) (a : Occ F) {s t : ℝ}
    (l : s ≤ 0) (r : len a.2 ≤ t)
    (sub : ∀ u ∈ Icc s t, chart a u ∈ frontier (D.placed (phase a) (owner a))) :
    Icc s t ⊆ Icc 0 (len a.2) := by
  have lt := lt_of_le_of_lt l ((pos a.2).trans_le r)
  obtain ⟨b, ho, straight, eq⟩ := competitor a.2 lt (by
    rintro _ ⟨u, hu, rfl⟩
    exact (boundary_iff (D := D) (phase a) (owner a) _).mp (sub u hu))
  have small : (rep a.2).arc.carrier ⊆ b.arc.carrier := by
    rw [eq, ← raw_image]
    exact image_mono (Icc_subset_Icc l r)
  have same := (S.maximal _ (rep_mem a.2)).2 b ho straight small
  intro u hu
  have mem : raw a.2 u ∈ raw a.2 '' Icc 0 (len a.2) := by
    rw [raw_image, same, eq]
    exact mem_image_of_mem _ hu
  obtain ⟨v, hv, e⟩ := mem
  exact (chart_inj a (show chart a v = chart a u by rw [chart_apply, chart_apply, e])) ▸ hv

theorem absorb (S : SkeletonCertificate F) (a : Occ F) {U : Set Plane}
    (conv : Convex ℝ U) (line : U ⊆ range (chart a))
    (sub : U ⊆ frontier (D.placed (phase a) (owner a)))
    (meet : (U ∩ closedBand a).Nonempty) : U ⊆ closedBand a := by
  obtain ⟨_, hx, u, ⟨hu, hu'⟩, rfl⟩ := meet
  have ord := (conv.affine_preimage (chart a)).ordConnected
  intro y hy
  obtain ⟨v, rfl⟩ := line hy
  refine ⟨v, ?_, rfl⟩
  refine maximal S a (min_le_left 0 v) (le_max_left (len a.2) v) ?_ ?_
  · rintro t ⟨lo, hi⟩
    by_cases h : t < 0
    · exact sub (ord.out (x := v) hy (y := u) hx ⟨by grind, h.le.trans hu⟩)
    by_cases h' : len a.2 < t
    · exact sub (ord.out (x := u) hx (y := v) hy ⟨hu'.trans h'.le, by grind⟩)
    exact band_boundary a ⟨t, ⟨le_of_not_gt h, le_of_not_gt h'⟩, rfl⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Two different points determine the same supporting line. -/
theorem common_line (f g : ℝ →ᵃ[ℝ] Plane) {x y : Plane} (ne : x ≠ y)
    (xf : x ∈ range f) (yf : y ∈ range f) (xg : x ∈ range g) (yg : y ∈ range g) :
    range f = range g := by
  have eq (p : ℝ →ᵃ[ℝ] Plane) (hx : x ∈ range p) (hy : y ∈ range p) :
      range p = range (AffineMap.lineMap x y : ℝ → Plane) := by
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    have st : t - s ≠ 0 := sub_ne_zero.mpr (fun e => ne (hs.symm.trans ((congrArg p e.symm).trans ht)))
    rw [← hs, ← ht]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u-s)/(t-s), ?_⟩
      rw [← p.apply_lineMap, AffineMap.lineMap_apply_ring']
      rw [div_mul_cancel₀ _ st, sub_add_cancel]
    · rintro ⟨v, rfl⟩
      exact ⟨_, p.apply_lineMap s t v⟩
  exact (eq f xf yf).trans (eq g xg yg).symm

theorem label_eq (S : SkeletonCertificate F) {a b : Occ F}
    (side : a.1 = b.1) (ho : owner a = owner b)
    (line : range (chart a) = range (chart b)) (meet : (closedBand a ∩ closedBand b).Nonempty) :
    a = b := by
  have same : phase a = phase b := congrArg phaseOfBit side
  have sub {p q : Occ F} (s : phase p = phase q) (o : owner p = owner q)
      (e : range (chart p) = range (chart q)) (h : (closedBand p ∩ closedBand q).Nonempty) :
      closedBand p ⊆ closedBand q := by
    apply absorb S q ((convex_Icc _ _).affine_image (chart p)) _ _ h
    · rw [← e]
      exact image_subset_range _ _
    · rw [← s, ← o]
      exact band_boundary p
  have eq := Set.Subset.antisymm (sub same ho line meet)
    (sub same.symm ho.symm line.symm (by rwa [inter_comm]))
  have hm : motion a = motion b := by unfold motion; rw [same, ho]
  rw [band_eq, band_eq, hm] at eq
  exact Prod.ext side (rep_unique ⟨ho, (motion b).injective.image_injective eq⟩)

end CurvedDudeney.Direct.Carrier
