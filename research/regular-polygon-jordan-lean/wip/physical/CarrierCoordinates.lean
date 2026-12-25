import CurvedJ3.PhysicalSkeleton

/-! # Unit-speed affine coordinates and disjoint packing of finite carriers
No arclength of the complete Jordan curve occurs. Only distances between
the endpoints of selected nondegenerate straight segments are used. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Coordinates
open Set CurvedDudeney Straight Function
open scoped Classical BigOperators

def line (p q : Plane) : ℝ →ᵃ[ℝ] Plane :=
  (AffineMap.lineMap p q).comp (((dist p q)⁻¹ • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap)

theorem line_apply (p q : Plane) (t : ℝ) : line p q t = AffineMap.lineMap p q (t / dist p q) := by
  change AffineMap.lineMap p q ((dist p q)⁻¹ * t) = _
  congr 1
  ring

theorem line_isometry {p q : Plane} (hpq : p ≠ q) : Isometry (line p q) := by
  apply isometry_iff_dist_eq.mpr
  intro s t
  rw [line_apply,line_apply,dist_lineMap_lineMap,Real.dist_eq,Real.dist_eq,
    ← sub_div,abs_div,abs_of_pos (dist_pos.mpr hpq),div_mul_cancel₀ _ (dist_pos.mpr hpq).ne']

theorem line_image {p q : Plane} (hpq : p ≠ q) :
    line p q '' Icc 0 (dist p q) = segment ℝ p q := by
  rw [← segment_eq_Icc (dist_nonneg : 0 ≤ dist p q),image_segment,line_apply,line_apply]
  simp [div_self (dist_pos.mpr hpq).ne']

/-- The abstract two-sided germ is precisely a strictly interior chart
coordinate, for any embedded affine chart of an actual closed segment. -/
theorem through_coords (f : ℝ →ᵃ[ℝ] Plane) (hinj : Injective f) {a : ℝ} (ha : 0 < a)
    {A : Set Plane} (hA : f '' Icc 0 a = A) (x : Plane) :
    Through A x ↔ x ∈ f '' Ioo 0 a := by
  constructor
  · rintro ⟨p,q,hpq,hs,hx,hxp,hxq⟩
    obtain ⟨s,hs',rfl⟩ := hA.ge (hs (left_mem_segment _ _ _))
    obtain ⟨t,ht',rfl⟩ := hA.ge (hs (right_mem_segment _ _ _))
    have hst : s ≠ t := fun hh => hpq (congrArg f hh)
    have hxx := mem_openSegment_of_ne_left_right hxp.symm hxq.symm hx
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo' hst] at hxx
    obtain ⟨w,hw,rfl⟩ := hxx
    exact ⟨w,⟨(le_min hs'.1 ht'.1).trans_lt hw.1,hw.2.trans_le (max_le hs'.2 ht'.2)⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have h : segment ℝ (f 0) (f a) = A := by rw [← image_segment ℝ f,segment_eq_Icc ha.le,hA]
    exact ⟨f 0,f a,hinj.ne ha.ne,h.le,h.ge (hA.le ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩),
      hinj.ne ht.1.ne',hinj.ne ht.2.ne⟩

variable {ι : Type*} [Fintype ι]
structure Packing (ι : Type*) where
  len : ι → ℝ
  pos : ∀ i, 0 < len i

def Packing.width (d : Packing ι) : ℝ := 1 + ∑ i, d.len i
theorem Packing.width_pos (d : Packing ι) : 0 < d.width := by
  have h := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (d.pos i).le)
  dsimp [width]
  linarith
theorem Packing.len_lt_width (d : Packing ι) (i : ι) : d.len i < d.width := by
  have hs := Finset.single_le_sum (f:=d.len) (fun j _ => (d.pos j).le) (Finset.mem_univ i)
  dsimp [width]
  linarith

def Packing.off (d : Packing ι) (i : ι) : ℝ := ((Fintype.equivFin ι i).val : ℝ) * d.width
def Packing.block (d : Packing ι) (i : ι) : Set ℝ := Ioo (d.off i) (d.off i + d.len i)
def Packing.space (d : Packing ι) : Set ℝ := ⋃ i, d.block i
def Packing.Input (d : Packing ι) := {u : ι × ℝ // u.2 ∈ Ioo 0 (d.len u.1)}
def Packing.pack (d : Packing ι) (u : d.Input) : ℝ := d.off u.1.1 + u.1.2
theorem Packing.block_open (d : Packing ι) (i : ι) : IsOpen (d.block i) := isOpen_Ioo
theorem Packing.space_open (d : Packing ι) : IsOpen d.space := isOpen_iUnion d.block_open

theorem Packing.block_before (d : Packing ι) {i j : ι}
    (hh : (Fintype.equivFin ι i).val < (Fintype.equivFin ι j).val) :
    d.off i + d.len i < d.off j := by
  have hc : ((Fintype.equivFin ι i).val : ℝ)+1 ≤ ((Fintype.equivFin ι j).val : ℝ) := by
    exact_mod_cast (show (Fintype.equivFin ι i).val+1 ≤ (Fintype.equivFin ι j).val from hh)
  have hm := mul_le_mul_of_nonneg_right hc d.width_pos.le
  dsimp [off]
  nlinarith [d.len_lt_width i]

theorem Packing.block_disjoint (d : Packing ι) {i j : ι} (hij : i ≠ j) :
    Disjoint (d.block i) (d.block j) := by
  have hn : (Fintype.equivFin ι i).val ≠ (Fintype.equivFin ι j).val :=
    fun h => hij ((Fintype.equivFin ι).injective (Fin.ext h))
  apply disjoint_left.mpr
  rintro x ⟨hi,hi'⟩ ⟨hj,hj'⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact (lt_asymm (hi'.trans (d.block_before h)) hj)
  · exact (lt_asymm (hj'.trans (d.block_before h)) hi)

theorem Packing.in_block (d : Packing ι) (u : d.Input) : d.pack u ∈ d.block u.1.1 := by
  exact ⟨lt_add_of_pos_right _ u.2.1,add_lt_add_left u.2.2 _⟩
theorem Packing.pack_injective (d : Packing ι) : Injective d.pack := by
  rintro ⟨⟨i,s⟩,hs⟩ ⟨⟨j,t⟩,ht⟩ h
  have hi := d.in_block ⟨(i,s),hs⟩
  have hj := d.in_block ⟨(j,t),ht⟩
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (d.block_disjoint hn) hi (h ▸ hj)
  subst j
  have hst : s = t := add_left_cancel h
  subst t
  rfl
theorem Packing.pack_range (d : Packing ι) : range d.pack = d.space := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩; exact mem_iUnion.mpr ⟨v.1.1,d.in_block v⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hl,hr⟩ := hi
    refine ⟨⟨(i,x-d.off i),⟨by dsimp; linarith,by dsimp; linarith⟩⟩,?_⟩
    change d.off i + (x-d.off i) = x
    ring

/-- A single compact interval contains the disjoint union of all open
coordinate blocks. This is the compact enclosure required by the no-wandering
argument. -/
theorem Packing.compact_enclosure (d : Packing ι) :
    ∃ K : Set ℝ, IsCompact K ∧ d.space ⊆ K := by
  refine ⟨Icc 0 (((Fintype.card ι : ℕ):ℝ)*d.width),isCompact_Icc,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  change d.off i < x ∧ x < d.off i+d.len i at hi
  have ho : 0 ≤ d.off i := mul_nonneg (by positivity) d.width_pos.le
  have hn : ((Fintype.equivFin ι i).val:ℝ)+1 ≤ (Fintype.card ι:ℝ) := by
    exact_mod_cast (show (Fintype.equivFin ι i).val+1 ≤ Fintype.card ι from (Fintype.equivFin ι i).isLt)
  have hm := mul_le_mul_of_nonneg_right hn d.width_pos.le
  have hh := d.len_lt_width i
  refine ⟨ho.trans hi.1.le,?_⟩
  dsimp [off] at hi
  nlinarith [hi.2]

#print axioms through_coords
#print axioms Packing.pack_injective
#print axioms Packing.compact_enclosure
end RegularPolygonJordan.Coordinates
