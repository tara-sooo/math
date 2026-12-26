import RegularJordan.ActualCapPairing
import RegularJordan.ActualCapCharges
import RegularJordan.ActualClasses

/-! # One honest component color per cap gap and exact tip counts -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Cap
open CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Set Function
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {b : Bool}

abbrev Color (d : System D) := Accounting.Component d
abbrev component (p : Pieces d) : Color d := Accounting.component p
theorem same_color {p q : Pieces d} : component p=component q ↔ linked p q :=
  Accounting.component_eq

def origin (g : Gap0 d b) := (residual_realized (arc_sub g (Alpha.arc_start_mem _))).choose
theorem origin_spec (g : Gap0 d b) : site (origin g) = (b,(arc g).start) :=
  (residual_realized (arc_sub g (Alpha.arc_start_mem _))).choose_spec
def gapColor (g : Gap0 d b) := component (origin g).slot

theorem inComponent_color (p : Pieces d) (g : Gap0 d b) :
    InComponent p g ↔ component p = gapColor g := by
  rw [inComponent_at p g (Alpha.arc_start_mem _),← origin_spec,contains_site_iff]
  exact same_color.symm

theorem band_side_color (B : Band d) (e : Bool) :
    gapColor (neighboringGap (B,false) e) = gapColor (neighboringGap (B,true) e) := by
  let p := (origin (neighboringGap (B,false) e)).slot
  have h : InComponent p (neighboringGap (B,false) e) := (inComponent_color _ _).mpr rfl
  exact (inComponent_color p _).mp ((paired_gap_components p B e).mp h)

theorem vertex_one_gap (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :
    ∃! g : Gap0 d b, x.val∈(arc g).carrier := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp ((all_gaps (covered_has_ports full)).ge (refined_remaining x.2))
  refine ⟨g,hg,?_⟩
  intro k hk
  by_contra ne
  exact disjoint_left.mp (gap0_apart k g ne) hk hg

def vertexGap (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :=
  (vertex_one_gap full x).choose
def vertexColor (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b)) :=
  gapColor (vertexGap full x)

theorem tip_component (full : (⋃ z : Port d b, fullClosed z)=rim d b) (x : ↥(refined d b))
    (p : Pieces d) : contains p (b,x.1) ↔ vertexColor full x=component p := by
  have hx := (vertex_one_gap full x).choose_spec.1
  rw [← inComponent_at p (vertexGap full x) hx,inComponent_color,eq_comm]
  rfl

theorem neighboring_vertex (full : (⋃ z : Port d b, fullClosed z)=rim d b) (w : WingIndex d b) :
    vertexColor full ⟨center w,center_refined w⟩=gapColor (adjacent w) := by
  apply congrArg gapColor
  apply (vertex_one_gap full ⟨center w,center_refined w⟩).unique
  · exact (vertex_one_gap full _).choose_spec.1
  · exact (adjacent_ends full w).2.1 (center_mem w)

/-- No deformation or counting the underlying set with multiplicity:
the refined physical points over the true corner marks are exactly the
original distinct vertices, including roots at a split corner. -/
def originalTips (m : Bool → Finset Plane) (d : System D) (b : Bool) :=
  {x : ↥(refined d b) // x.1∈m b}

def tips_equiv_marks {m : Bool → Finset Plane} (hm : Retains d m) (sides : Sides d m b)
    (ex : ∀ x ∈ m b, x ∈ (Dynamics.host X Y b).extremePoints ℝ) :
    originalTips m d b ≃ ↥(m b) where
  toFun z := ⟨z.1.1,z.2⟩
  invFun z := by
    have h := ex z.1 z.2
    have rim' : z.1 ∈ rim d b := ⟨subset_closure h.1,fun hi => disjoint_left.mp
      (disjoint_interior_extremePoints _) hi h⟩
    exact ⟨⟨z.1,(refined_iff hm sides ex rim').mpr (Or.inr (Or.inl z.2))⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem counts_regular_tips (c u e v : ℂ) (hu : u≠0) (hv : v≠0) (n m : ℕ)
    {D' : Dissection (RegularJordan.host c u n) (RegularJordan.host e v m) 3} (s : System D')
    (retain : Retains s (regularMarks c u e v n m)) (k : Bool) (side : Sides s (regularMarks c u e v n m) k) :
    Nat.card (originalTips (regularMarks c u e v n m) s k) = if k then m else n := by
  rw [Nat.card_congr (tips_equiv_marks retain side (regular_extreme _ _ _ _ _ _ k)),Nat.card_coe_finset]
  cases k
  · rw [regularMarks,Finset.card_image_of_injective _ (RegularJordan.vertex_injective c hu n)]
    simp
  · rw [regularMarks,Finset.card_image_of_injective _ (RegularJordan.vertex_injective e hv m)]
    simp

#print axioms band_side_color
#print axioms neighboring_vertex
#print axioms counts_regular_tips
end RegularJordan.ActualSlots.Cap
