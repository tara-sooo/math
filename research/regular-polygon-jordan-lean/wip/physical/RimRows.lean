import CurvedJ3.PhysicalDynamics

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
  rintro (_ | _)
  · exact hs
  · exact ht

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
    (convex_openSegment p q).isPreconnected.isConnected ⟨midpoint ℝ p q,midpoint_mem_openSegment p q⟩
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
  have h0 : (0 : ℝ) ∈ Z := (memZ _).mpr (by simpa [f] using (Finset.mem_union_right (Physical.sites (d.cuts b)) hp))
  have h1 : (1 : ℝ) ∈ Z := (memZ _).mpr (by simpa [f] using (Finset.mem_union_right (Physical.sites (d.cuts b)) hq))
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
