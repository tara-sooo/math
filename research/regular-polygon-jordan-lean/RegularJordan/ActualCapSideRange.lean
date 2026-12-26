import RegularJordan.ActualCapLengths

/-! # All and only the physical ports on an original side

In particular no hidden return interval can be omitted by picking a local
chart. If the original sides intersect in at most one point, every true
port has precisely one original side number. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

theorem parameter_cell {p q : Plane} (c : SideChain d b p q) {s : ℝ} (hs : s∈Icc 0 1) :
    ∃ j : Fin c.n, s∈Icc (c.t j.castSucc) (c.t j.succ) := by
  let cut := Finset.univ.filter (fun k : Fin (c.n+1) => c.t k ≤ s)
  have zero : 0∈cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [c.zero] using hs.1⟩
  let nz : cut.Nonempty := ⟨0,zero⟩
  let i := cut.max' nz
  have hleft : c.t i ≤ s := (Finset.mem_filter.mp (cut.max'_mem nz)).2
  by_cases hl : i=Fin.last c.n
  · have lastL := hleft
    rw [hl,c.one] at lastL
    have se : s=1 := le_antisymm hs.2 lastL
    let j : Fin c.n := ⟨c.n-1,by have := c.positive; omega⟩
    have last : j.succ=Fin.last c.n := Fin.ext (by dsimp [j]; have := c.positive; omega)
    refine ⟨j,?_,?_⟩
    · rw [se,← c.one]; exact c.t.monotone (Fin.le_last _)
    · rw [se,last,c.one]
  · have neq : i.val ≠ c.n := fun h => hl (Fin.ext h)
    have lt : i.val<c.n := by have hi := i.isLt; omega
    let j : Fin c.n := ⟨i.val,lt⟩
    have idc : j.castSucc=i := Fin.ext rfl
    refine ⟨j,by rw [idc]; exact hleft,?_⟩
    by_contra! ht
    have hmem : j.succ∈cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.le⟩
    have bound : j.succ ≤ i := cut.le_max' j.succ hmem
    change i.val+1 ≤ i.val at bound
    omega

theorem cell_image {p q : Plane} (c : SideChain d b p q) (j : Fin c.n) :
    AffineMap.lineMap p q '' Icc (c.t j.castSucc) (c.t j.succ) = fullClosed (c.port j) := by
  rw [← segment_eq_Icc (c.t.monotone (show j.castSucc ≤ j.succ from Fin.castSucc_lt_succ.le)),image_segment,c.intervals]

theorem side_covered {p q : Plane} (c : SideChain d b p q) :
    (⋃ j : Fin c.n, fullClosed (c.port j))=segment ℝ p q := by
  rw [segment_eq_image_lineMap]
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht,rfl⟩ := (cell_image c j).ge hj
    have l := ((c.cuts _).mp ⟨j.castSucc,rfl⟩).1.1
    have r := ((c.cuts _).mp ⟨j.succ,rfl⟩).1.2
    exact ⟨t,⟨l.trans ht.1,ht.2.trans r⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := parameter_cell c ht
    exact mem_iUnion.mpr ⟨j,(cell_image c j).le ⟨t,hj,rfl⟩⟩

theorem port_from_hit {p q : Plane} (c : SideChain d b p q) (z : Port d b)
    (h : (fullOpen z ∩ segment ℝ p q).Nonempty) : z∈range c.port := by
  obtain ⟨x,hop,hx⟩ := h
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((side_covered c).ge hx)
  by_cases eq : c.port j=z
  · exact ⟨j,eq⟩
  · exact (disjoint_left.mp (full_sep z (c.port j) (Ne.symm eq)) hop hj).elim

theorem side_ports_exact {p q : Plane} (c : SideChain d b p q) (z : Port d b) :
    z∈range c.port ↔ fullClosed z⊆segment ℝ p q := by
  constructor
  · rintro ⟨j,rfl⟩
    exact (subset_iUnion _ j).trans (side_covered c).le
  · intro sub
    have ho : CapPort.point z.1 z.1.1.lo ∈ fullOpen z := ⟨z.1.1.lo,Flags.inside _ false,rfl⟩
    exact port_from_hit c z ⟨_,ho,sub ((full_trim z).le ho).1⟩

theorem owner_side {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i))
    (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    (z : Port d b) : ∃! i, z∈range (c i).port := by
  let x := CapPort.point z.1 z.1.1.lo
  have hop : x∈fullOpen z := ⟨z.1.1.lo,Flags.inside _ false,rfl⟩
  have hr := full_rim z ((full_trim z).le hop).1
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.le hr)
  have inside := port_from_hit (c i) z ⟨x,hop,hi⟩
  refine ⟨i,inside,?_⟩
  intro j hj
  by_contra ne
  have a := (side_ports_exact (c i) z).mp inside
  have e := (side_ports_exact (c j) z).mp hj
  apply proper z
  exact apart j i ne ⟨e (full_arc z).left_mem,a (full_arc z).left_mem⟩ ⟨e (full_arc z).right_mem,a (full_arc z).right_mem⟩

def originalSide {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    (z : Port d b) := (owner_side c cover apart z).choose

theorem original_spec {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    (z : Port d b) : z∈range (c (originalSide c cover apart z)).port := (owner_side c cover apart z).choose_spec.1

theorem every_original {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton) :
    Surjective (originalSide c cover apart) := by
  intro i
  let j : Fin (c i).n := ⟨0,(c i).positive⟩
  let z := (c i).port j
  exact ⟨z,(owner_side c cover apart z).unique (original_spec c cover apart z) ⟨j,rfl⟩⟩

/-- At a flat vertex the two adjacent physical ports read the same original
side. Only the familiar true-polygon fact that distinct original sides meet
at a vertex is used, not a cyclic order hypothesis on those side labels. -/
theorem flat_same_original {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    {corner : Set Plane}
    (common : ∀ i j,i≠j → segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j) ⊆ corner)
    (v w : Port d b) {a : Plane} (hv : a∈fullClosed v) (hw : a∈fullClosed w) (flat : a∉corner) :
    originalSide c cover apart v = originalSide c cover apart w := by
  by_contra ne
  apply flat (common _ _ ne ⟨?_,?_⟩)
  · exact (side_ports_exact _ v).mp (original_spec c cover apart v) hv
  · exact (side_ports_exact _ w).mp (original_spec c cover apart w) hw

theorem original_iff {I : Type*} {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    (z : Port d b) (i : I) : originalSide c cover apart z=i ↔ z∈range (c i).port := by
  constructor
  · rintro rfl; exact original_spec c cover apart z
  · intro h
    exact (owner_side c cover apart z).unique (original_spec c cover apart z) h

/-- The mass equation in the audit row checker follows with all other ports
assigned zero. This uses the same numbered band lengths at both placements. -/
theorem true_side_mass {I : Type*} [DecidableEq I] [Fintype (Port d b)] {p q : I→Plane}
    (c : ∀ i, SideChain d b (p i) (q i)) (cover : rim d b = ⋃ i,segment ℝ (p i) (q i))
    (apart : ∀ i j,i≠j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton)
    (i : I) (ne : p i≠q i) :
    (∑ z : Port d b, if originalSide c cover apart z=i then bandLength z.1.1 else 0) = dist (p i) (q i) := by
  classical
  have eq : Finset.univ.filter (fun z => originalSide c cover apart z=i) = Finset.univ.image (c i).port := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact original_iff c cover apart z i
  rw [← Finset.sum_filter,eq,Finset.sum_image]
  · exact side_total (c i) ne
  · exact fun a _ e _ h => chain_unique_ports (c i) ne h

#print axioms true_side_mass
#print axioms every_original
#print axioms flat_same_original
#print axioms side_covered
#print axioms side_ports_exact
#print axioms owner_side
end RegularJordan.ActualSlots.Cap
