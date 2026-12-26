import RegularJordan.ActualCapLabels
import RegularJordan.HostCorners

/-! # The division of each true regular side, in its real affine order

Choose the consecutive refined parameters on the given original side.
They bound exactly one full actual return record, in either traversal
orientation. In particular the two neighboring records at a flat point
are the actual left and right subsegments.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem refined_range (full : (⋃ z : Port d b, fullClosed z)=rim d b) :
    refined d b = range (center (d := d) (b := b)) := by
  apply subset_antisymm _ (by rintro _ ⟨a,rfl⟩; exact center_refined a)
  rintro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp (full.ge hx.1)
  have e : x=head v ∨ x=foot v := by
    by_contra h
    exact hx.2 (mem_iUnion.mpr ⟨v,(full_trim v).ge ⟨hv,h⟩⟩)
  exact e.elim (fun h => ⟨(v,false),h.symm⟩) (fun h => ⟨(v,true),h.symm⟩)

theorem refined_finite (h : (⋃ z : Port d b, fullClosed z)=rim d b) : (refined d b).Finite := by
  rw [refined_range h]
  exact finite_range _

theorem single_record {G : Set Plane} (conn : IsConnected G) (sub : G ⊆ rim d b)
    (free : Disjoint G (refined d b)) : ∃ z : Port d b, G ⊆ fullOpen z := by
  have port {x : Plane} (hx : x∈G) : ∃ z : Port d b, x∈fullOpen z := by
    by_contra! hh
    exact disjoint_left.mp free hx ⟨sub hx,fun h => (mem_iUnion.mp h).elim hh⟩
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨z,zx⟩ := port hx
  let C := fullClosed z
  let O := ⋃ i : {w : Port d b // w ≠ z}, fullClosed i.1
  have hC : IsClosed C := closed_full z
  have hO : IsClosed O := isClosed_iUnion_of_finite fun i => closed_full i.1
  have cover : G ⊆ C ∪ O := by
    intro y hy
    obtain ⟨u,hu⟩ := port hy
    have hh := ((full_trim u).le hu).1
    by_cases h : u=z
    · exact Or.inl (show y ∈ fullClosed z from h ▸ hh)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨u,h⟩,hh⟩)
  refine ⟨z,?_⟩
  intro y hy
  obtain ⟨u,hu⟩ := port hy
  by_cases h : u=z
  · exact h ▸ hu
  have ey : y∈O := mem_iUnion.mpr ⟨⟨u,h⟩,((full_trim _).le hu).1⟩
  obtain ⟨v,hv,vC,vO⟩ := isPreconnected_closed_iff.mp conn.isPreconnected C O hC hO cover
    ⟨x,hx,((full_trim _).le zx).1⟩ ⟨y,hy,ey⟩
  obtain ⟨w,hw⟩ := port hv
  have wz : w=z := by
    by_contra hn
    exact disjoint_left.mp (full_sep w z hn) hw vC
  obtain ⟨q,hq⟩ := mem_iUnion.mp vO
  exact (disjoint_left.mp (full_sep z q.1 q.2.symm) (wz ▸ hw) hq).elim

theorem side_cell {p q : Plane} (ne : p≠q) (side : segment ℝ p q ⊆ rim d b)
    {a c : ℝ} (ha : 0≤a) (hc : c≤1) (ac : a<c)
    (va : AffineMap.lineMap p q a ∈ refined d b) (vc : AffineMap.lineMap p q c ∈ refined d b)
    (clean : ∀ t∈Ioo a c, AffineMap.lineMap p q t ∉ refined d b) :
    ∃! z : Port d b, fullClosed z = segment ℝ (AffineMap.lineMap p q a) (AffineMap.lineMap p q c) ∧
      ∀ t∈Ioo a c, AffineMap.lineMap p q t ∈ fullOpen z := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have cf : Continuous f := AffineMap.lineMap_continuous
  let G := f '' Ioo a c
  have hG : IsConnected G := (isConnected_Ioo ac).image f cf.continuousOn
  have sub : G⊆rim d b := by
    rintro _ ⟨t,ht,rfl⟩
    apply side
    rw [segment_eq_image_lineMap]
    exact ⟨t,⟨ha.trans ht.1.le,ht.2.le.trans hc⟩,rfl⟩
  have di : Disjoint G (refined d b) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact clean t ht
  obtain ⟨z,hz⟩ := single_record hG sub di
  have allp : Icc a c ⊆ f ⁻¹' fullClosed z := by
    rw [← closure_Ioo ac.ne]
    exact closure_minimal (fun t ht => ((full_trim z).le (hz ⟨t,ht,rfl⟩)).1) ((closed_full z).preimage cf)
  have endpoint {t : ℝ} (ht : t∈Icc a c) (bad : f t ∈ refined d b) :
      f t = head z ∨ f t=foot z := by
    by_contra no
    exact bad.2 (mem_iUnion.mpr ⟨z,(full_trim z).ge ⟨allp ht,no⟩⟩)
  have l := endpoint (left_mem_Icc.mpr ac.le) va
  have r := endpoint (right_mem_Icc.mpr ac.le) vc
  have dif : f a ≠ f c := (AffineMap.lineMap_injective ℝ ne).ne ac.ne
  have hseg : fullClosed z = segment ℝ (head z) (foot z) := CapPort.point_segment _ (limits_spec _).1.le
  refine ⟨z,⟨?_,fun t ht => hz ⟨t,ht,rfl⟩⟩,?_⟩
  · change fullClosed z = segment ℝ (f a) (f c)
    rcases l with l|l <;> rcases r with r|r
    · exact (dif (l.trans r.symm)).elim
    · rwa [l,r]
    · rw [l,r,segment_symm]; exact hseg
    · exact (dif (l.trans r.symm)).elim
  · rintro w ⟨_,hw⟩
    by_contra hn
    let t := (a+c)/2
    have ht : t∈Ioo a c := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    exact disjoint_left.mp (full_sep w z hn) (hw t ht) (((full_trim z).le (hz ⟨t,ht,rfl⟩)).1)

theorem side_record_at (full : (⋃ z : Port d b, fullClosed z)=rim d b)
    {p q : Plane} (ne : p≠q) (side : segment ℝ p q ⊆ rim d b)
    (hp : p∈refined d b) (hq : q∈refined d b) (t : ℝ) (ht : t∈Icc 0 1) :
    ∃ a c : ℝ, 0≤a ∧ c≤1 ∧ a<c ∧ t∈Icc a c ∧
      AffineMap.lineMap p q a ∈ refined d b ∧ AffineMap.lineMap p q c ∈ refined d b ∧
      (∀ s∈Ioo a c, AffineMap.lineMap p q s ∉ refined d b) ∧
      ∃! z : Port d b, fullClosed z = segment ℝ (AffineMap.lineMap p q a) (AffineMap.lineMap p q c) ∧
        ∀ s∈Ioo a c, AffineMap.lineMap p q s∈fullOpen z := by
  let f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap p q
  have fin : (f ⁻¹' refined d b).Finite := (refined_finite full).preimage (AffineMap.lineMap_injective ℝ ne).injOn
  let Z := fin.toFinset
  have memZ (s : ℝ) : s∈Z ↔ f s ∈ refined d b := fin.mem_toFinset
  have zero : 0∈Z := (memZ _).mpr (by simpa [f] using hp)
  have one : 1∈Z := (memZ _).mpr (by simpa [f] using hq)
  obtain ⟨a,ha,c,hc,a0,c1,ac,it,miss⟩ := Dynamics.cell_at Z zero one ht
  have clean (s : ℝ) (hs : s∈Ioo a c) : f s∉refined d b :=
    fun h => disjoint_left.mp miss hs ((memZ s).mpr h)
  exact ⟨a,c,a0,c1,ac,it,(memZ _).mp ha,(memZ _).mp hc,clean,
    side_cell ne side a0 c1 ac ((memZ _).mp ha) ((memZ _).mp hc) clean⟩

/-- The explicit regular-polygon corner marks satisfy extremality in
the actual Euclidean hosts; the two independent poses may include any
choices of center and nonzero frame. -/
def regularMarks (c u e v : ℂ) (n m : ℕ) : Bool → Finset Plane
  | false => Finset.univ.image (RegularJordan.vertex c u n)
  | true => Finset.univ.image (RegularJordan.vertex e v m)

theorem regular_extreme (c u e v : ℂ) (n m : ℕ) (b : Bool) :
    ∀ x ∈ regularMarks c u e v n m b,
      x ∈ (Dynamics.host (RegularJordan.host c u n) (RegularJordan.host e v m) b).extremePoints ℝ := by
  cases b
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact RegularJordan.vertex_extreme _ _ _ i
  · intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact RegularJordan.vertex_extreme _ _ _ i

#print axioms single_record
#print axioms side_record_at
#print axioms regular_extreme
end RegularJordan.ActualSlots.Cap
