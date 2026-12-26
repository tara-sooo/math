import RegularJordan.PolyPhysicalRead
import RegularJordan.PolySideTransfer

/-! The same bit which orders the actual rectangle ends is the
interior-side bit on the true straight material band. The determinant of
this same owner's isometry, not an independent choice, transports it to
the second placement. -/
noncomputable section
namespace RegularJordan.ActualSlots.PhysicalRead.Model
open Set CurvedDudeney RegularPolygonJordan.Dynamics RegularJordan.MiddleSlots
open CurvedJ3.PolyReplace CurvedJ3.PolyReplace.MarkedSide
open JordanDissection.PolygonalCoordinates PolygonDissection
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {i : Fin 3}
variable (M : Model d i)

theorem half_reading (v : Index d i) :
    (M.drawing.Leaves v.1.left v.1.middle ↔
      M.drawing.Leaves (center v.1) (segment ℝ (center v.1) v.1.right)) ∧
    (¬M.drawing.Leaves v.1.left v.1.middle ↔
      M.drawing.Leaves (center v.1) (segment ℝ (center v.1) v.1.left)) := by
  let C := center v.1
  have hz := center_open v.1
  have msub := (Visit.family d i).2.2.1 v
  have nL : C≠v.1.left := fun he => hz.2 (Or.inl he)
  have nR : C≠v.1.right := fun he => hz.2 (Or.inr he)
  have conv : Convex ℝ v.1.middle := v.1.straight.symm ▸ convex_segment _ _
  have hr : segment ℝ C v.1.right⊆v.1.middle := conv.segment_subset hz.1 v.1.arc.right_mem
  have hl : segment ℝ C v.1.left⊆v.1.middle := conv.segment_subset hz.1 v.1.arc.left_mem
  have aR := Schoenflies.isArcBetween_segment nR
  have aL := Schoenflies.isArcBetween_segment nL
  have eR := M.drawing.old_arc_ends aR (hr.trans msub) (cent_mem v) (right_mem v)
  have eL := M.drawing.old_arc_ends aL (hl.trans msub) (cent_mem v) (left_mem v)
  have sameR := M.drawing.old_arc_nested aR.reverse v.1.arc.reverse msub hr
    (right_mem v) (cent_mem v) (left_mem v)
  have sameL := M.drawing.old_arc_nested aL.reverse v.1.arc msub hl
    (left_mem v) (cent_mem v) (right_mem v)
  have ent := M.mid_xor v
  change (M.drawing.Leaves v.1.left v.1.middle ↔ M.drawing.Leaves C (segment ℝ C v.1.right)) ∧
    (¬M.drawing.Leaves v.1.left v.1.middle ↔ M.drawing.Leaves C (segment ℝ C v.1.left))
  tauto

theorem true_along (v : Index d i) :
    if M.sense v then
      StraightSide.Along (coords '' D.pieces i) (coords v.1.left) (coords v.1.right) M.drawing.bit
    else
      StraightSide.Along (coords '' D.pieces i) (coords v.1.right) (coords v.1.left) M.drawing.bit := by
  have own := (Visit.family d i).2.2.1 v
  have fixed : ∀ y∈v.1.middle,M.drawing.move y=y := by
    intro y hy
    exact M.drawing.fixed v y ((M.middle v).ge hy)
  by_cases h : M.drawing.Leaves v.1.left v.1.middle
  · simp only [sense,decide_eq_true h,if_true]
    exact M.drawing.positive_half (D.jordan i) v.1.proper
      (v.1.straight.ge.trans own) v rfl (fun y hy => fixed y (v.1.straight.ge hy)) ((M.half_reading v).1.mp h)
  · simp only [sense,decide_eq_false h,Bool.false_eq_true,if_false]
    have eq : center v.1=AffineMap.lineMap v.1.right v.1.left (1/2:ℝ) := by
      change AffineMap.lineMap v.1.left v.1.right (1/2:ℝ)=_
      rw [← AffineMap.lineMap_apply_one_sub]
      norm_num
    have he := v.1.straight.trans (segment_symm ℝ v.1.left v.1.right)
    exact M.drawing.positive_half (D.jordan i) v.1.proper.symm
      (he.ge.trans own) v eq (fun y hy => fixed y (he.ge hy)) ((M.half_reading v).2.mp h)

/-- The midpoint reading in the actual source plane and the *same* bit's
transport into the other host. "Along" still refers to the raw traversal;
on a reflected material its interior side is reversed deterministically. -/
theorem both_midpoints (v : Index d i) :
    let a := if M.sense v then v.1.left else v.1.right
    let b := if M.sense v then v.1.right else v.1.left
    (CellOrientation.SideAt (coords '' D.pieces i) (coords a) (coords b)
      (GeometricSubdivision.edgePoint (coords a) (coords b) (1/2)) M.drawing.bit) ∧
    CellOrientation.SideAt (coords '' (D.motion i '' D.pieces i))
      ((rigid (D.motion i)).toEquiv (coords a)) ((rigid (D.motion i)).toEquiv (coords b))
      ((rigid (D.motion i)).toEquiv (GeometricSubdivision.edgePoint (coords a) (coords b) (1/2)))
      (pushedBit (D.motion i) M.drawing.bit) := by
  dsimp only
  have h := M.true_along v
  split <;> rename_i eq <;> simp only [eq,if_true,if_false,Bool.false_eq_true] at h ⊢
  all_goals
    have atMiddle := h (1/2) (by norm_num) (by norm_num)
    exact ⟨atMiddle,push_original_side _ (D.motion i) _ _ _ _ atMiddle⟩

end RegularJordan.ActualSlots.PhysicalRead.Model
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.true_along
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.both_midpoints
