import CurvedJ3.PhysicalSkeleton
import CurvedJ3.PhysicalDynamics

-- START CarrierCoordinates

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
  change d.off u.1.1 < d.off u.1.1 + u.1.2 ∧ d.off u.1.1 + u.1.2 < d.off u.1.1 + d.len u.1.1
  exact ⟨by linarith [u.2.1],by linarith [u.2.2]⟩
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
-- END CarrierCoordinates

-- START CoordPhysical

/-! # Encoding exactly the actual selected, tagged physical states
Every coordinate belongs to exactly one genuine open Euclidean segment.
All finite sets of carriers and their injectivity are constructed here. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Chart (d : System D) := {w : Bool × Fin 3 × Set Plane //
  MaximalIn (frontier (piece D w.1 w.2.1)) w.2.2 ∧ Metric.diam w.2.2 ∈ d.lengths}

instance chartFinite (d : System D) : Finite (Chart d) := by
  let S (b : Bool) (i : Fin 3) := {A : Set Plane | MaximalIn (frontier (piece D b i)) A ∧
    Metric.diam A ∈ d.lengths}
  letI (b : Bool) (i : Fin 3) : Finite ↥(S b i) := (d.sel b).1 i
  let f : Chart d → Σ b : Bool, Σ i : Fin 3, ↥(S b i) :=
    fun g => ⟨g.1.1,g.1.2.1,⟨g.1.2.2,g.2⟩⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg
    (fun v : Σ b : Bool, Σ i : Fin 3, ↥(S b i) => (v.1,v.2.1,v.2.2.1)) h)

noncomputable instance chartFintype (d : System D) : Fintype (Chart d) := Fintype.ofFinite _

def chartOf (d : System D) (u : State d) : Chart d :=
  ⟨(u.1.1,u.1.2.1,carrier d u),(carrier_spec d u).1,(carrier_spec d u).2.1⟩

def Chart.p {d : System D} (c : Chart d) : Plane := c.2.1.1.choose
def Chart.q {d : System D} (c : Chart d) : Plane := c.2.1.1.choose_spec.choose
theorem Chart.ends {d : System D} (c : Chart d) :
    c.p ≠ c.q ∧ c.1.2.2 = segment ℝ c.p c.q := c.2.1.1.choose_spec.choose_spec

def packing (d : System D) : Packing (Chart d) where
  len := fun c => dist c.p c.q
  pos := fun c => dist_pos.mpr c.ends.1

def Chart.axis {d : System D} (c : Chart d) := Coordinates.line c.p c.q
theorem Chart.unitSpeed {d : System D} (c : Chart d) : Isometry c.axis := line_isometry c.ends.1
theorem Chart.positions {d : System D} (c : Chart d) (x : Plane) :
    Through c.1.2.2 x ↔ x ∈ c.axis '' Ioo 0 ((packing d).len c) :=
  through_coords c.axis c.unitSpeed.injective ((packing d).pos c)
    ((line_image c.ends.1).trans c.ends.2.symm) x

def parameter (d : System D) (u : State d) : ℝ :=
  ((chartOf d u).positions u.1.2.2 |>.mp (carrier_spec d u).2.2).choose
theorem parameter_spec (d : System D) (u : State d) :
    parameter d u ∈ Ioo 0 ((packing d).len (chartOf d u)) ∧
      (chartOf d u).axis (parameter d u) = u.1.2.2 :=
  ((chartOf d u).positions u.1.2.2 |>.mp (carrier_spec d u).2.2).choose_spec

def readState (d : System D) (v : (packing d).Input) : State d :=
  let c := v.1.1
  ⟨(c.1.1,c.1.2.1,c.axis v.1.2),c.1.2.2,c.2.1,c.2.2,(c.positions _).mpr ⟨v.1.2,v.2,rfl⟩⟩

theorem read_chart (d : System D) (v : (packing d).Input) :
    chartOf d (readState d v) = v.1.1 := by
  let c := v.1.1
  let u := readState d v
  have hc := (Alpha.jordanPieceTopology _ ((partition D c.1.1).jordan c.1.2.1)).2.2.2.2
  have ht : Through c.1.2.2 (c.axis v.1.2) := (c.positions _).mpr ⟨v.1.2,v.2,rfl⟩
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (unique_maximal_of_through hc c.2.1 (carrier_spec d u).1 ht (carrier_spec d u).2.2.mem).symm

theorem read_parameter (d : System D) (v : (packing d).Input) :
    parameter d (readState d v) = v.1.2 := by
  have h := (parameter_spec d (readState d v)).2
  rw [read_chart] at h
  exact v.1.1.unitSpeed.injective h

def readEquiv (d : System D) : State d ≃ (packing d).Input where
  toFun := fun u => ⟨(chartOf d u,parameter d u),(parameter_spec d u).1⟩
  invFun := readState d
  left_inv := fun u => Subtype.ext (Prod.ext rfl (Prod.ext rfl (parameter_spec d u).2))
  right_inv := fun v => Subtype.ext (Prod.ext (read_chart d v) (read_parameter d v))

def encode (d : System D) (u : State d) : ℝ := (packing d).pack (readEquiv d u)
theorem encode_injective (d : System D) : Injective (encode d) :=
  (packing d).pack_injective.comp (readEquiv d).injective
theorem encode_range (d : System D) : range (encode d) = (packing d).space := by
  change range ((packing d).pack ∘ (readEquiv d)) = _
  rw [range_comp,(readEquiv d).surjective.range_eq,image_univ,(packing d).pack_range]
theorem encode_block (d : System D) (u : State d) : encode d u ∈ (packing d).block (chartOf d u) :=
  (packing d).in_block (readEquiv d u)
theorem encode_on_block (d : System D) (c : Chart d) (r : ℝ) (h : r ∈ (packing d).block c) :
    ∃ u : State d, encode d u = r ∧ chartOf d u = c ∧ u.1.1 = c.1.1 ∧ u.1.2.1 = c.1.2.1 ∧
      u.1.2.2 = c.axis (r - (packing d).off c) := by
  let t := r-(packing d).off c
  change (packing d).off c < r ∧ r < (packing d).off c + (packing d).len c at h
  have ht : t ∈ Ioo 0 ((packing d).len c) := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  let v : (packing d).Input := ⟨(c,t),ht⟩
  refine ⟨readState d v,?_,read_chart d v,rfl,rfl,rfl⟩
  change (packing d).pack ((readEquiv d) ((readEquiv d).symm v)) = _
  rw [Equiv.apply_symm_apply]
  change (packing d).off c + (r-(packing d).off c) = r
  ring

theorem encode_dist (d : System D) {u v : State d} (hc : chartOf d u = chartOf d v) :
    dist (encode d u) (encode d v) = dist u.1.2.2 v.1.2.2 := by
  change dist ((packing d).off (chartOf d u) + parameter d u)
    ((packing d).off (chartOf d v) + parameter d v) = _
  rw [hc,dist_add_left,← (parameter_spec d u).2,← (parameter_spec d v).2,hc,(chartOf d v).unitSpeed.dist_eq]

#print axioms readEquiv
#print axioms encode_range
#print axioms encode_dist
end RegularPolygonJordan.Dynamics
-- END CoordPhysical

-- START StepLocal

/-! # Local flatness of the *actual* seam-after-motion map
For two states with the same tag and owner, the spatial coordinate is
carried by one of the original isometries. At any nonsingular successor,
the entire target carrier and the terminal type are locally fixed. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def motionAt (D : Dissection X Y 3) : Bool → Fin 3 → Plane ≃ᵢ Plane
  | false,i => D.motion i
  | true,i => (D.motion i).symm

theorem moveSelected (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (h : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    SelectedThrough (frontier (piece D (!b) i)) d.lengths (motionAt D b i x) := by
  cases b
  · exact (motionThrough d i x).mp h
  · exact (motionThrough d i _).mpr (by simpa [motionAt] using h)

theorem congruence_mk (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (h : SelectedThrough (frontier (piece D b i)) d.lengths x) :
    congruence d ⟨(b,i,x),h⟩ = ⟨(!b,i,motionAt D b i x),moveSelected d b i x h⟩ := by
  cases b <;> rfl

theorem F_point (d : System D) (u : State d) :
    (F d u).1.2.2 = motionAt D u.1.1 u.1.2.1 u.1.2.2 := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> rfl

theorem F_spatial_dist (d : System D) {u v : State d}
    (hb : u.1.1 = v.1.1) (hi : u.1.2.1 = v.1.2.1) :
    dist (F d u).1.2.2 (F d v).1.2.2 = dist u.1.2.2 v.1.2.2 := by
  rw [F_point,F_point,hb,hi,(motionAt D v.1.1 v.1.2.1).dist_eq]

theorem seam_chart_local (d : System D) (b : Bool) (i : Fin 3) (x : Plane)
    (sx : SelectedThrough (frontier (piece D b i)) d.lengths x) (hn : x ∉ Physical.sites (d.cuts b)) :
    ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧ ∀ y (sy : SelectedThrough (frontier (piece D b i)) d.lengths y), y ∈ U →
      chartOf d (seam d ⟨(b,i,y),sy⟩) = chartOf d (seam d ⟨(b,i,x),sx⟩) ∧
        (seam d ⟨(b,i,y),sy⟩ ∈ exterior d ↔ seam d ⟨(b,i,x),sx⟩ ∈ exterior d) := by
  let u : State d := ⟨(b,i,x),sx⟩
  let j := (seam d u).1.2.1
  have tx : SelectedThrough (frontier (piece D b j)) d.lengths x := (seam d u).2
  obtain ⟨U,hU,hxU,hlabel⟩ := local_seam d b i x sx hn
  obtain ⟨V,hV,hxV,hcar⟩ := local_carrier d b j x tx
  refine ⟨U ∩ V,hU.inter hV,⟨hxU,hxV⟩,?_⟩
  intro y sy hy
  let v : State d := ⟨(b,i,y),sy⟩
  obtain ⟨hj,hr,_⟩ := hlabel y sy hy.1
  change (seam d v).1.2.1 = j at hj
  have hy' : SelectedThrough (frontier (piece D b (seam d v).1.2.1)) d.lengths y := (seam d v).2
  have ty : SelectedThrough (frontier (piece D b j)) d.lengths y := hj ▸ hy'
  have hv : seam d v = (⟨(b,j,y),ty⟩ : State d) :=
    Subtype.ext (Prod.ext rfl (Prod.ext hj rfl))
  have hu : seam d u = (⟨(b,j,x),tx⟩ : State d) := rfl
  refine ⟨?_,hr⟩
  change chartOf d (seam d v) = chartOf d (seam d u)
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext hj ?_)
  change carrier d (seam d v) = carrier d (seam d u)
  rw [hv,hu]
  exact hcar y ty hy.2

theorem actual_step_local (d : System D) (u : State d) (hn : F d u ∉ singular d) :
    ∃ U : Set Plane, IsOpen U ∧ u.1.2.2 ∈ U ∧ ∀ v : State d,
      v.1.1 = u.1.1 → v.1.2.1 = u.1.2.1 → v.1.2.2 ∈ U →
        chartOf d (F d v) = chartOf d (F d u) ∧ (F d v ∈ exterior d ↔ F d u ∈ exterior d) := by
  obtain ⟨⟨b,i,x⟩,sx⟩ := u
  let M := motionAt D b i
  have hsite : M x ∉ Physical.sites (d.cuts (!b)) := by
    intro hs
    apply hn
    change seam d (congruence d ⟨(b,i,x),sx⟩) ∈ singular d
    rw [congruence_mk]
    exact hs
  obtain ⟨V,hV,hxV,hnear⟩ := seam_chart_local d (!b) i (M x) (moveSelected d b i x sx) hsite
  refine ⟨M ⁻¹' V,hV.preimage M.continuous,hxV,?_⟩
  rintro ⟨⟨c,j,y⟩,sy⟩ hb hi hy
  change c = b at hb
  change j = i at hi
  subst c; subst j
  simpa only [F,comp_apply,congruence_mk] using hnear (M y) (moveSelected d b i y sy) hy

#print axioms actual_step_local
end RegularPolygonJordan.Dynamics
-- END StepLocal

-- START Conjugacy

/-! # Extending an actual involution by the identity off an embedded state set. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Conjugacy
open Function Set
open scoped Classical
variable {A T : Type*} (e : A → T)

def lift (f : A → A) (t : T) : T :=
  if H : t ∈ range e then e (f H.choose) else t

theorem lift_at (hi : Injective e) (f : A → A) (x : A) : lift e f (e x) = e (f x) := by
  let H : e x ∈ range e := ⟨x,rfl⟩
  rw [lift,dif_pos H,hi H.choose_spec]

theorem lift_involutive (hi : Injective e) {f : A → A} (hf : Involutive f) :
    Involutive (lift e f) := by
  intro t
  by_cases H : t ∈ range e
  · obtain ⟨x,rfl⟩ := H
    rw [lift_at e hi,lift_at e hi,hf]
  · simp [lift,H]

theorem mem_image (hi : Injective e) (P : Set A) (x : A) : e x ∈ e '' P ↔ x ∈ P :=
  hi.mem_set_image

theorem iterates {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x)) (n : ℕ) (x : A) :
    g^[n] (e x) = e (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hf]

theorem first_iff (hi : Injective e) {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x))
    {E B : Set A} {n : ℕ} {x y : A} :
    Reversal.First g (e '' E) (e '' B) n (e x) (e y) ↔ Reversal.First f E B n x y := by
  have hu (t : A) : e t ∈ (e '' E) ∪ (e '' B) ↔ t ∈ E ∪ B := by
    simp only [mem_union,mem_image e hi]
  simp only [Reversal.First,mem_image e hi,iterates e hf,hi.eq_iff,hu]

theorem exceptional_iff (hi : Injective e) {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x))
    {E B : Set A} {x : A} :
    e x ∈ Return.exceptional g (e '' E) (e '' B) ↔ x ∈ Return.exceptional f E B := by
  simp only [Return.exceptional,mem_setOf_eq,mem_image e hi,iterates e hf]

#print axioms first_iff
end RegularPolygonJordan.Conjugacy
-- END Conjugacy

-- START RealPhysical

/-! # The analytic atlas arises from each genuine two-placement dissection
The only coordinate choices are orientations of finite nondegenerate
segments. All local metric and terminal assumptions are proved from the
genuine charts, owners and pointwise original motions. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates Conjugacy
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def realC (d : System D) := lift (encode d) (congruence d)
def realI (d : System D) := lift (encode d) (seam d)
def realF (d : System D) := realI d ∘ realC d
def rE (d : System D) := encode d '' exterior d
def rB (d : System D) := encode d '' singular d
def rQ (d : System D) := Return.exceptional (realF d) (rE d) (rB d)
def good (d : System D) := rE d \ rQ d

theorem realF_encode (d : System D) (u : State d) :
    realF d (encode d u) = encode d (F d u) := by
  simp only [realF,comp_apply,realC,realI,lift_at _ (encode_injective d),F]
theorem encode_E (d : System D) (u : State d) : encode d u ∈ rE d ↔ u ∈ exterior d :=
  Conjugacy.mem_image _ (encode_injective d) _ _
theorem encode_B (d : System D) (u : State d) : encode d u ∈ rB d ↔ u ∈ singular d :=
  Conjugacy.mem_image _ (encode_injective d) _ _

theorem rB_finite (d : System D) : (rB d).Finite := by
  have hf : (singular d).Finite := Finite.of_injective _ (charge d).injective
  exact hf.image _
theorem exterior_singular_disjoint (d : System D) : Disjoint (rE d) (rB d) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ hB
  exact disjoint_left.mp (terminal_disjoint d) hu ((encode_B d u).mp hB)

theorem local_real_coordinates (d : System D) (u : State d) (V : Set Plane)
    (hV : IsOpen V) (hx : u.1.2.2 ∈ V) :
    ∃ U : Set ℝ, IsOpen U ∧ encode d u ∈ U ∧ ∀ r ∈ U, ∃ v : State d,
      encode d v = r ∧ chartOf d v = chartOf d u ∧ v.1.1 = u.1.1 ∧ v.1.2.1 = u.1.2.1 ∧ v.1.2.2 ∈ V := by
  let c := chartOf d u
  let G := fun r : ℝ => c.axis (r-(packing d).off c)
  have hG : Continuous G := c.unitSpeed.continuous.comp (continuous_id.sub continuous_const)
  have eval : G (encode d u) = u.1.2.2 := by
    change c.axis (((packing d).off c + parameter d u) - (packing d).off c) = _
    rw [show (packing d).off c + parameter d u - (packing d).off c = parameter d u by ring]
    exact (parameter_spec d u).2
  have hsource : encode d u ∈ G ⁻¹' V := by
    change G (encode d u) ∈ V
    rw [eval]
    exact hx
  refine ⟨(packing d).block c ∩ G ⁻¹' V,((packing d).block_open c).inter (hV.preimage hG),
    ⟨encode_block d u,hsource⟩,?_⟩
  intro r hr
  obtain ⟨v,hv,hc,hb,hi,hy⟩ := encode_on_block d c r hr.1
  have yy : v.1.2.2 ∈ V := by rw [hy]; exact hr.2
  exact ⟨v,hv,hc,hb,hi,yy⟩

theorem rE_open (d : System D) : IsOpen (rE d) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨u,hE,rfl⟩
  have hn : u ∉ singular d := fun hh => disjoint_left.mp (terminal_disjoint d) hE hh
  obtain ⟨V,hV,hx,H⟩ := local_seam d u.1.1 u.1.2.1 u.1.2.2 u.2 hn
  obtain ⟨U,hU,hr,hs⟩ := local_real_coordinates d u V hV hx
  refine ⟨U,?_,hU,hr⟩
  intro r hr
  obtain ⟨v,rfl,_,hb,hi,hsp⟩ := hs r hr
  apply (encode_E d v).mpr
  obtain ⟨⟨a,i,x⟩,sx⟩ := u
  obtain ⟨⟨b,j,y⟩,sy⟩ := v
  change b = a at hb
  change j = i at hi
  subst b; subst j
  exact (H y sy hsp).2.1.mpr hE

theorem localDistance_actual (d : System D) :
    Return.LocalDistance (realF d) (packing d).space (rE d) (rB d) := by
  intro x hx hn
  obtain ⟨u,rfl⟩ := (encode_range d).ge hx
  rw [realF_encode] at hn
  obtain ⟨V,hV,hxV,hstep⟩ := actual_step_local d u (fun hh => hn ((encode_B d _).mpr hh))
  obtain ⟨U,hU,hr,hcoord⟩ := local_real_coordinates d u V hV hxV
  have rows (r : ℝ) (hr : r ∈ U) : ∃ v : State d, encode d v = r ∧ chartOf d v = chartOf d u ∧
      v.1.1 = u.1.1 ∧ v.1.2.1 = u.1.2.1 ∧ chartOf d (F d v) = chartOf d (F d u) ∧
      (F d v ∈ exterior d ↔ F d u ∈ exterior d) := by
    obtain ⟨v,he,hc,hb,hi,hy⟩ := hcoord r hr
    obtain ⟨hc',hr'⟩ := hstep v hb hi hy
    exact ⟨v,he,hc,hb,hi,hc',hr'⟩
  refine ⟨U,hU,hr,?_,?_⟩
  · intro r hr s hs
    obtain ⟨v,rfl,hc,hb,hi,hc',_⟩ := rows r hr
    obtain ⟨w,rfl,hcw,hbw,hiw,hcw',_⟩ := rows s hs
    rw [realF_encode,realF_encode,encode_dist d (hc'.trans hcw'.symm),encode_dist d (hc.trans hcw.symm),
      F_spatial_dist d (hb.trans hbw.symm) (hi.trans hiw.symm)]
  · by_cases ht : F d u ∈ exterior d
    · left; intro s hs
      obtain ⟨v,rfl,_,_,_,_,hh⟩ := rows s hs
      exact (realF_encode d v).symm ▸ (encode_E d _).mpr (hh.mpr ht)
    · right; intro s hs
      obtain ⟨v,rfl,_,_,_,_,hh⟩ := rows s hs
      rw [realF_encode,encode_E]
      exact ht ∘ hh.mp

def actualAtlas (d : System D) :
    Return.Atlas (realF d) (packing d).space (rE d) (rB d) ((ℝ ≃ᵢ ℝ) × Bool) :=
  Return.atlasOfLocalDistance (localDistance_actual d)

theorem actual_component_pairing (d : System D) {x : ℝ} (hx : x ∈ good d) :
    let W := good d
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, Reversal.First (realF d) (rE d) (rB d) n z (g z)) ∧
      g '' U = connectedComponentIn W (g x) ∧ U ≠ connectedComponentIn W (g x) := by
  let S := (packing d).space
  have cI : Involutive (realC d) := lift_involutive _ (encode_injective d) (congruence_involutive d)
  have sI : Involutive (realI d) := lift_involutive _ (encode_injective d) (seam_involutive d)
  have free (r : ℝ) (hr : r ∈ S) : realC d r ≠ r := by
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    exact fun h => congruence_no_fixed d v ((encode_injective d) ((lift_at _ (encode_injective d) _ _).symm.trans h))
  have fixE (r : ℝ) (hr : r ∈ rE d) : realI d r = r := by
    obtain ⟨v,hv,rfl⟩ := hr
    rw [realI,lift_at _ (encode_injective d), (fixed_iff_terminal d v).mpr (Or.inl hv)]
  have fixB (r : ℝ) (hr : r ∈ rB d) : realI d r = r := by
    obtain ⟨v,hv,rfl⟩ := hr
    rw [realI,lift_at _ (encode_injective d), (fixed_iff_terminal d v).mpr (Or.inr hv)]
  have fixed (r : ℝ) (hr : r ∈ S) (h : realI d r = r) : r ∈ rE d ∪ rB d := by
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    rw [realI,lift_at _ (encode_injective d)] at h
    rcases (fixed_iff_terminal d v).mp ((encode_injective d) h) with he | hb
    · exact Or.inl ((encode_E d v).mpr he)
    · exact Or.inr ((encode_B d v).mpr hb)
  have interiorS : rE d ⊆ S := by
    rintro _ ⟨v,_,rfl⟩
    exact (encode_range d).le ⟨v,rfl⟩
  have maps : MapsTo (realF d) S S := by
    intro r hr
    obtain ⟨v,rfl⟩ := (encode_range d).ge hr
    exact (realF_encode d v).symm ▸ (encode_range d).le ⟨F d v,rfl⟩
  obtain ⟨K,hK,hSK⟩ := (packing d).compact_enclosure
  exact Return.component_pairing cI sI free fixE fixB fixed (rE_open d)
    (exterior_singular_disjoint d) (rB_finite d) interiorS hSK hK maps (actualAtlas d) hx

#print axioms rE_open
#print axioms actualAtlas
#print axioms actual_component_pairing
end RegularPolygonJordan.Dynamics
-- END RealPhysical

-- START FiniteRecords

/-! # There are finitely many whole exterior intervals, without a length measure
Convexity makes every true carrier block either entirely interior or
entirely exterior. The exceptional cut set is already finite; the signs
of its members relative to a state distinguish the remaining components. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function Coordinates
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

theorem convex_rim_line {X : Set Plane} (hc : Convex ℝ X)
    (f : ℝ →ᵃ[ℝ] Plane) {a b t : ℝ} (hf : f '' Icc a b ⊆ X)
    (ht : t ∈ Ioo a b) (hr : f t ∈ frontier X) : f '' Icc a b ⊆ frontier X := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨subset_closure (hf ⟨s,hs,rfl⟩),?_⟩
  intro hsi
  rcases lt_trichotomy s t with h | rfl | h
  · apply hr.2
    apply hc.openSegment_interior_self_subset_interior hsi (hf ⟨b,⟨ht.1.le.trans ht.2.le,le_rfl⟩,rfl⟩)
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo (h.trans ht.2)]
    exact ⟨t,⟨h,ht.2⟩,rfl⟩
  · exact hr.2 hsi
  · apply hr.2
    apply hc.openSegment_self_interior_subset_interior (hf ⟨a,⟨le_rfl,ht.1.le.trans ht.2.le⟩,rfl⟩) hsi
    rw [← image_openSegment ℝ f,openSegment_eq_Ioo (ht.1.trans h)]
    exact ⟨t,⟨ht.1,h⟩,rfl⟩

/-- This includes both endpoints; in particular a selected straight along
the outer rim cannot suddenly become an interior segment. -/
theorem entire_exterior_carrier (d : System D) (u : State d) (he : u ∈ exterior d) :
    (chartOf d u).1.2.2 ⊆ frontier (host X Y u.1.1) := by
  let c := chartOf d u
  let ℓ := (packing d).len c
  have hA : c.axis '' Icc 0 ℓ = c.1.2.2 := (line_image c.ends.1).trans c.ends.2.symm
  have hcont : c.1.2.2 ⊆ host X Y u.1.1 := fun _ hz =>
    (partition D u.1.1).subset_host u.1.2.1 (((partition D u.1.1).closed _).closure_eq.le
      (frontier_subset_closure (c.2.1.2.1 hz)))
  have hx : c.axis (parameter d u) ∈ frontier (host X Y u.1.1) := (parameter_spec d u).2 ▸ he
  exact hA.ge.trans (convex_rim_line (d.convex _) c.axis (hA.le.trans hcont) (parameter_spec d u).1 hx)

theorem block_exterior (d : System D) (u : State d) (he : u ∈ exterior d) :
    (packing d).block (chartOf d u) ⊆ rE d := by
  intro t ht
  obtain ⟨v,rfl,hc,hb,_,_⟩ := encode_on_block d _ t ht
  apply (encode_E d v).mpr
  have h := (carrier_spec d v).2.2.mem
  change v.1.2.2 ∈ (chartOf d v).1.2.2 at h
  rw [hc] at h
  have h' := entire_exterior_carrier d u he h
  change v.1.2.2 ∈ frontier (host X Y v.1.1)
  rw [hb]
  exact h'

def Record (d : System D) := {U : Set ℝ // ∃ x ∈ good d, connectedComponentIn (good d) x = U}

theorem rQ_finite (d : System D) : (rQ d).Finite := by
  have hc : Involutive (realC d) := Conjugacy.lift_involutive _ (encode_injective d) (congruence_involutive d)
  have hs : Involutive (realI d) := Conjugacy.lift_involutive _ (encode_injective d) (seam_involutive d)
  exact Return.exceptional_finite (hs.injective.comp hc.injective) _ (rB_finite d)

def cutSignature (d : System D) (r : ℝ) : ↥(rQ d) → Bool := fun q => decide ((q:ℝ) < r)

theorem same_cut_gap (d : System D) (u v : State d)
    (hu : encode d u ∈ good d) (hv : encode d v ∈ good d)
    (hc : chartOf d u = chartOf d v) (hcut : cutSignature d (encode d u) = cutSignature d (encode d v)) :
    connectedComponentIn (good d) (encode d u) = connectedComponentIn (good d) (encode d v) := by
  let x := encode d u
  let y := encode d v
  let c := chartOf d u
  have hx : x ∈ (packing d).block c := encode_block d u
  have hy : y ∈ (packing d).block c := by
    change encode d v ∈ (packing d).block (chartOf d u)
    rw [hc]; exact encode_block d v
  have hb := block_exterior d u ((encode_E d u).mp hu.1)
  have hside (q : ℝ) (hq : q ∈ rQ d) : q < x ↔ q < y := by
    have qh := congrFun hcut ⟨q,hq⟩
    simpa only [cutSignature,decide_eq_decide] using qh
  have sub (s t : ℝ) (hs : s ∈ (packing d).block c) (ht : t ∈ (packing d).block c)
      (hsQ : s ∉ rQ d) (htQ : t ∉ rQ d) (hside' : ∀ q ∈ rQ d, q < s ↔ q < t) :
      Icc s t ⊆ good d := by
    intro z hz
    refine ⟨hb ⟨hs.1.trans_le hz.1,hz.2.trans_lt ht.2⟩,?_⟩
    intro hzQ
    have zt : z < t := lt_of_le_of_ne hz.2 (fun h => htQ (h ▸ hzQ))
    exact (not_lt_of_ge hz.1) ((hside' z hzQ).mpr zt)
  rcases le_total x y with h | h
  · apply connectedComponentIn_eq
    exact (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h)
      (sub x y hx hy hu.2 hv.2 hside)) (right_mem_Icc.mpr h)
  · symm
    apply connectedComponentIn_eq
    exact (isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h)
      (sub y x hy hx hv.2 hu.2 (fun q hq => (hside q hq).symm))) (right_mem_Icc.mpr h)

instance recordsFinite (d : System D) : Finite (Record d) := by
  letI : Finite ↥(rQ d) := rQ_finite d
  have rep (A : Record d) : ∃ v : State d, encode d v ∈ good d ∧
      connectedComponentIn (good d) (encode d v) = A.1 := by
    obtain ⟨r,hr,hcomp⟩ := A.2
    obtain ⟨v,_,rfl⟩ := hr.1
    exact ⟨v,hr,hcomp⟩
  choose v hgood hrec using rep
  let key (A : Record d) := (chartOf d (v A),cutSignature d (encode d (v A)))
  apply Finite.of_injective key
  intro A B h
  exact Subtype.ext ((hrec A).symm.trans ((same_cut_gap d _ _ (hgood A) (hgood B)
    (congrArg Prod.fst h) (congrArg Prod.snd h)).trans (hrec B)))

#print axioms convex_rim_line
#print axioms entire_exterior_carrier
#print axioms recordsFinite
end RegularPolygonJordan.Dynamics
-- END FiniteRecords

-- START RimRows

/-! # An actual marked polygon side is covered by the selected straight system
The only side data used are that the *entire* segment is in the true rim
and that its endpoints are marked. Extra marks and true sites are both
accepted; no extra charge is assigned to artificial marks. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Straight Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def Retains (d : System D) (m : Bool → Finset Plane) : Prop :=
  ∀ b i A, MaximalIn (frontier (piece D b i)) A → ∀ z ∈ m b, z ∈ A → Metric.diam A ∈ d.lengths

theorem exists_marked_system (hc : Convex ℝ X) (hc' : Convex ℝ Y) (D : Dissection X Y 3)
    (m : Bool → Finset Plane) : ∃ d : System D, Retains d m := by
  obtain ⟨s,t,L,hL,hS,hT,hs,ht,_⟩ := both_actual_selections hc hc' D (m false) (m true)
  let cuts : (b : Bool) → TwoCuts (host X Y b) (piece D b) := fun b => match b with
    | false => s
    | true => t
  let d : System D := ⟨L,hL,hc,hc',cuts,fun b => by cases b <;> assumption⟩
  refine ⟨d,?_⟩
  intro b
  cases b with
  | false => exact hs
  | true => exact ht

theorem true_rim_gap (d : System D) (b : Bool) (m : Bool → Finset Plane) (hm : Retains d m)
    {p q : Plane} (hpq : p ≠ q) (hr : segment ℝ p q ⊆ frontier (host X Y b))
    (hfree : Disjoint (openSegment ℝ p q) (Physical.sites (d.cuts b) : Set Plane))
    (hmark : p ∈ Physical.sites (d.cuts b) ∨ p ∈ m b) :
    ∃ i : Fin 3, ∃ A : Set Plane, MaximalIn (frontier (piece D b i)) A ∧
      Metric.diam A ∈ d.lengths ∧ segment ℝ p q ⊆ A ∧
      (∀ x ∈ openSegment ℝ p q, Through A x ∧ ∀ j, x ∈ piece D b j → j = i) := by
  let H := partition D b
  let T := d.cuts b
  have u (x : Plane) (hx : x ∈ openSegment ℝ p q) : ∃! i, x ∈ piece D b i := by
    have hrim := hr (openSegment_subset_segment _ _ _ hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover.ge (H.closed_host.closure_eq.le hrim.1))
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hne
    exact disjoint_left.mp hfree hx (Finset.mem_union_left _ ((Physical.mem_rimSites H T x).mpr
      ⟨hrim,Physical.two_le_owners hne hj hi⟩))
  have hc : IsConnected (openSegment ℝ p q) :=
    ⟨⟨midpoint ℝ p q,midpoint_mem_openSegment p q⟩,(convex_openSegment p q).isPreconnected⟩
  obtain ⟨i,hi⟩ := Physical.connected_unique_label hc H.closed u
  have hs : segment ℝ p q ⊆ piece D b i :=
    segment_subset_closure_openSegment.trans (closure_minimal hi (H.closed i))
  have hf : segment ℝ p q ⊆ frontier (piece D b i) := fun x hx =>
    ⟨subset_closure (hs hx),fun hh => (hr hx).2 (interior_mono (H.subset_host i) hh)⟩
  have hJ := (Alpha.jordanPieceTopology _ (H.jordan i)).2.2.2.2
  obtain ⟨A,hA,hsa⟩ := extends_maximally (curve_compact hJ) hpq hf
  have hp := hsa (left_mem_segment _ _ _)
  have ha : Metric.diam A ∈ d.lengths := hmark.elim
    (fun h => (d.sel b).2.1 i A hA p h hp) (fun h => hm b i A hA p h hp)
  refine ⟨i,A,hA,ha,hsa,?_⟩
  intro x hx
  refine ⟨⟨p,q,hpq,hsa,openSegment_subset_segment _ _ _ hx,?_,?_⟩,fun j hj => (u x hx).unique hj (hi hx)⟩
  · rintro rfl; exact hpq (left_mem_openSegment_iff.mp hx)
  · rintro rfl; exact hpq (right_mem_openSegment_iff.mp hx)

/-- Sorted adjacent parameters, including an endpoint if the point itself is a mark. -/
theorem cell_at (Z : Finset ℝ) (h0 : 0 ∈ Z) (h1 : 1 ∈ Z) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ l ∈ Z, ∃ r ∈ Z, 0 ≤ l ∧ r ≤ 1 ∧ l < r ∧ t ∈ Icc l r ∧ Disjoint (Ioo l r) (Z : Set ℝ) := by
  by_cases h : t < 1
  · let A := Z.filter (· ≤ t)
    let B := Z.filter (t < ·)
    have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,ht.1⟩⟩
    have hb : B.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,h⟩⟩
    have hl := Finset.mem_filter.mp (A.max'_mem ha)
    have hr := Finset.mem_filter.mp (B.min'_mem hb)
    have h0' := A.le_max' 0 (Finset.mem_filter.mpr ⟨h0,ht.1⟩)
    have h1' := B.min'_le 1 (Finset.mem_filter.mpr ⟨h1,h⟩)
    refine ⟨A.max' ha,hl.1,B.min' hb,hr.1,h0',h1',hl.2.trans_lt hr.2,⟨hl.2,hr.2.le⟩,?_⟩
    apply disjoint_left.mpr
    intro z hz hzZ
    rcases le_or_gt z t with ht' | ht'
    · exact (not_le.mpr hz.1) (A.le_max' z (Finset.mem_filter.mpr ⟨hzZ,ht'⟩))
    · exact (not_le.mpr hz.2) (B.min'_le z (Finset.mem_filter.mpr ⟨hzZ,ht'⟩))
  · have he : t=1 := le_antisymm ht.2 (not_lt.mp h)
    subst t
    let A := Z.filter (· < 1)
    have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩⟩
    have hl := Finset.mem_filter.mp (A.max'_mem ha)
    refine ⟨A.max' ha,hl.1,1,h1,A.le_max' 0 (Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩),
      le_rfl,hl.2,⟨hl.2.le,le_rfl⟩,?_⟩
    exact disjoint_left.mpr fun z hz hzZ => (not_le.mpr hz.1) (A.le_max' z
      (Finset.mem_filter.mpr ⟨hzZ,hz.2⟩))

/-- Every point of the full original side lies in a closed selected carrier;
if not a true/mapped mark it is in its open part. This is an actual
boundary statement, not an assumption that most of the rim was covered. -/
theorem full_rim_side (d : System D) (b : Bool) (m : Bool → Finset Plane) (hm : Retains d m)
    {p q : Plane} (hpq : p ≠ q) (hp : p ∈ m b) (hq : q ∈ m b)
    (hr : segment ℝ p q ⊆ frontier (host X Y b)) {x : Plane} (hx : x ∈ segment ℝ p q) :
    ∃ i : Fin 3, ∃ A : Set Plane, MaximalIn (frontier (piece D b i)) A ∧ Metric.diam A ∈ d.lengths ∧
      x ∈ A ∧ (x ∉ Physical.sites (d.cuts b) ∪ m b → Through A x) := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  let M := Physical.sites (d.cuts b) ∪ m b
  have finj : Injective f := AffineMap.lineMap_injective ℝ hpq
  have hZ := M.finite_toSet.preimage finj.injOn
  let Z := hZ.toFinset
  have memZ (s : ℝ) : s ∈ Z ↔ f s ∈ M := hZ.mem_toFinset
  have h0 : (0 : ℝ) ∈ Z := (memZ _).mpr (by simpa only [f,AffineMap.lineMap_apply_zero] using (show p ∈ M from Finset.mem_union_right _ hp))
  have h1 : (1 : ℝ) ∈ Z := (memZ _).mpr (by simpa only [f,AffineMap.lineMap_apply_one] using (show q ∈ M from Finset.mem_union_right _ hq))
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨l,hl,r',hr',hl0,hr1,hlr,ht',hfree⟩ := cell_at Z h0 h1 ht
  have he : segment ℝ (f l) (f r') = f '' Icc l r' := by rw [← image_segment ℝ f,segment_eq_Icc hlr.le]
  have heo : openSegment ℝ (f l) (f r') = f '' Ioo l r' := by rw [← image_openSegment ℝ f,openSegment_eq_Ioo hlr]
  have hh : segment ℝ (f l) (f r') ⊆ frontier (host X Y b) := by
    rw [he]
    rintro _ ⟨s,hs,rfl⟩
    apply hr
    rw [segment_eq_image_lineMap]
    exact ⟨s,⟨hl0.trans hs.1,hs.2.trans hr1⟩,rfl⟩
  have no : Disjoint (openSegment ℝ (f l) (f r')) (Physical.sites (d.cuts b) : Set Plane) := by
    rw [heo]
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ hsite
    exact disjoint_left.mp hfree hs ((memZ s).mpr (Finset.mem_union_left _ hsite))
  obtain ⟨i,A,hA,hL,ha,hu⟩ := true_rim_gap d b m hm (finj.ne hlr.ne) hh no
    (Finset.mem_union.mp ((memZ l).mp hl))
  refine ⟨i,A,hA,hL,ha (he.ge ⟨t,ht',rfl⟩),?_⟩
  intro hn
  have nt : t ∉ Z := fun htZ => hn ((memZ t).mp htZ)
  have hto : t ∈ Ioo l r' := ⟨lt_of_le_of_ne ht'.1 (fun h => nt (h ▸ hl)),
    lt_of_le_of_ne ht'.2 (fun h => nt (h.symm ▸ hr'))⟩
  exact (hu _ (heo.ge ⟨t,hto,rfl⟩)).1

#print axioms exists_marked_system
#print axioms true_rim_gap
#print axioms full_rim_side
end RegularPolygonJordan.Dynamics
-- END RimRows

-- START SingularRecords

/-! # The singular-cut charge stays outside every regular open strip
Regard both paths as first hits of the common terminal set E∪B. Their
last endpoints have different types. Direct and reversed coincidences
of congruence records are therefore both impossible. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function Reversal
open scoped Classical

theorem regular_union {A : Type*} {F : A → A} {E B : Set A} {n : ℕ} {x y : A}
    (H : First F E B n x y) : First F (E ∪ B) ∅ n x y := by
  refine ⟨Or.inl H.1,Or.inl H.2.1,H.2.2.1,H.2.2.2.1,?_⟩
  intro i hi hj
  simpa only [union_empty] using H.2.2.2.2 i hi hj

theorem exceptional_union {A : Type*} {F : A → A} {E B : Set A} {x : A}
    (H : x ∈ exceptional F E B) :
    ∃ m : ℕ, F^[m] x ∈ B ∧ First F (E ∪ B) ∅ m x (F^[m] x) := by
  obtain ⟨m,hm,hh,havoid⟩ := singular_first_hit H
  refine ⟨m,hh,Or.inl H.1,Or.inr hh,hm,rfl,?_⟩
  intro i hi hj
  simpa only [union_empty] using havoid i hi hj

/-- Open congruence records of a B-hit cannot agree with any regular
record, either directly or across the cylinder under congruence. -/
theorem singular_regular_disjoint {A : Type*} {C I : A → A} {E B : Set A}
    (cI : Involutive C) (sI : Involutive I) (fix : ∀ x ∈ E ∪ B, I x = x)
    (d : Disjoint E B) {m n i j : ℕ} {x y p q : A}
    (hB : y ∈ B) (hs : First (I ∘ C) (E ∪ B) ∅ m x y)
    (hr : First (I ∘ C) E B n p q) (hi : i < m) (hj : j < n) :
    (I ∘ C)^[i] x ≠ (I ∘ C)^[j] p ∧ C ((I ∘ C)^[i] x) ≠ (I ∘ C)^[j] p := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨_,rfl⟩ := same_regular_visit (sI.injective.comp cI.injective) hs (regular_union hr) hi hj h
    have he := (first_unique hs (regular_union hr)).2
    exact disjoint_left.mp d hr.2.1 (he ▸ hB)
  · intro h
    have he := (reverse_regular_visit cI sI fix (fun _ hz => hz.elim) hs (regular_union hr) hi hj h).2
    exact disjoint_left.mp d hr.1 (he ▸ hB)

#print axioms singular_regular_disjoint
end RegularPolygonJordan.Return

namespace RegularPolygonJordan.Dynamics
open Set Function CurvedDudeney Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

/-- The charge in the actual host is connected to its *own* originating
cut by a finite singular itinerary missing every regular strip, including
across owner congruences. Thus later components can count it locally. -/
theorem local_charge_record (d : System D) :
    ∃ g : ↥(Return.exceptional (F d) (exterior d) (singular d)) ↪ TaggedInterior d,
      ∀ x, ∃ n : ℕ, 0 < n ∧ (F d)^[n] x.1 ∈ singular d ∧
        (g x).1 = (((F d)^[n] x.1).1.1,((F d)^[n] x.1).1.2.2) ∧
        (∀ i, 0 < i → i < n → (F d)^[i] x.1 ∉ exterior d ∪ singular d) ∧
        ∀ {m : ℕ} {p q : State d}, First (F d) (exterior d) (singular d) m p q →
          ∀ i < n, ∀ j < m,
            (F d)^[i] x.1 ≠ (F d)^[j] p ∧ congruence d ((F d)^[i] x.1) ≠ (F d)^[j] p := by
  obtain ⟨g,hg⟩ := anchored_exceptional d
  refine ⟨g,?_⟩
  intro x
  obtain ⟨n,hn,hB,hno,hanchor⟩ := hg x
  have hS : First (F d) (exterior d ∪ singular d) ∅ n x.1 ((F d)^[n] x.1) :=
    ⟨Or.inl x.2.1,Or.inr hB,hn,rfl,fun i h1 h2 => by simpa only [union_empty] using hno i h1 h2⟩
  refine ⟨n,hn,hB,hanchor,hno,?_⟩
  intro m p q hr i hi j hj
  exact Return.singular_regular_disjoint (congruence_involutive d) (seam_involutive d)
    (fun z hz => (fixed_iff_terminal d z).mpr hz) (terminal_disjoint d) hB hS hr hi hj

#print axioms local_charge_record
end RegularPolygonJordan.Dynamics
-- END SingularRecords

-- START Intrinsic

/-! # Exact intrinsic cylinder-fiber identity
No curve parameter, chart orientation, or choice of isometric copy enters
fiber equality: forget the tag after pulling the second placement back by
that owner's *own* original motion. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Function Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def intrinsic (d : System D) : State d → Fin 3 × Plane
  | ⟨(false,i,x),_⟩ => (i,x)
  | ⟨(true,i,x),_⟩ => (i,(D.motion i).symm x)

theorem intrinsic_congruence (d : System D) (u : State d) :
    intrinsic d (congruence d u) = intrinsic d u := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> simp [intrinsic,congruence]

theorem intrinsic_same_tag (d : System D) (u v : State d) (ht : u.1.1 = v.1.1)
    (hf : intrinsic d u = intrinsic d v) : u = v := by
  obtain ⟨⟨b,i,x⟩,hx⟩ := u
  obtain ⟨⟨c,j,y⟩,hy⟩ := v
  change b = c at ht
  subst c
  cases b
  · change (i,x) = (j,y) at hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    rfl
  · change (i,(D.motion i).symm x) = (j,(D.motion j).symm y) at hf
    obtain ⟨rfl,he⟩ := Prod.mk.inj hf
    obtain rfl := (D.motion i).symm.injective he
    rfl

theorem fiber_iff (d : System D) (u v : State d) :
    intrinsic d u = intrinsic d v ↔ u = v ∨ congruence d u = v := by
  constructor
  · intro h
    by_cases ht : u.1.1 = v.1.1
    · exact Or.inl (intrinsic_same_tag d _ _ ht h)
    · apply Or.inr
      apply intrinsic_same_tag d _ _ _ ((intrinsic_congruence d u).trans h)
      obtain ⟨⟨b,i,x⟩,hx⟩ := u
      obtain ⟨⟨c,j,y⟩,hy⟩ := v
      cases b <;> cases c <;> first | rfl | exact (ht rfl).elim
  · rintro (rfl|rfl)
    · rfl
    · exact (intrinsic_congruence d u).symm

/-- Sharing a fiber forces the exact same direct visit or its exact reverse
with the first route's other endpoint. -/
theorem regular_fiber_identification (d : System D) {m n i j : ℕ} {x y p q : State d}
    (hx : First (F d) (exterior d) (singular d) m x y) (hp : First (F d) (exterior d) (singular d) n p q)
    (hi : i < m) (hj : j < n) (he : intrinsic d ((F d)^[i] x) = intrinsic d ((F d)^[j] p)) :
    (i=j ∧ x=p) ∨ (i+j+1=m ∧ y=p) := by
  rcases (fiber_iff d _ _).mp he with h|h
  · exact Or.inl (Return.same_regular_visit (injective_F d) hx hp hi hj h)
  · exact Or.inr (Return.reverse_regular_visit (congruence_involutive d) (seam_involutive d)
      (fun v hv => (fixed_iff_terminal d v).mpr (Or.inl hv))
      (fun v hv => (fixed_iff_terminal d v).mpr (Or.inr hv)) hx hp hi hj h)

#print axioms fiber_iff
#print axioms regular_fiber_identification
end RegularPolygonJordan.Dynamics
-- END Intrinsic
