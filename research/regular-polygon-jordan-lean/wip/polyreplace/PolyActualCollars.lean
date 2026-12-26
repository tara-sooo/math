import RegularJordan.PolyTrueCollarBit
import RegularJordan.ActualSlots

/-! # Common material orientation on the actual band visits
One may probe each non-empty straight middle any finite number of times,
with repeats allowed (in particular near both of its ends). Both copies of
each edge use the same actual owner traversal. No drawing or cyclic order is
provided. A material with no band visit has no collar signs to compare. -/
noncomputable section
open Set CurvedDudeney RegularPolygonJordan.Dynamics
open CurvedJ3.PolyReplace CurvedJ3.PolyReplace.CycleRaw RegularJordan.MiddleSlots
open JordanDissection.PolygonalCoordinates PolygonDissection PolygonDissection.ProblemStatement
namespace RegularJordan.ActualSlots
variable {X Y : Set Plane} {D : Dissection X Y 3}

theorem common_original_orientation {I : Type*} [Finite I] (d : System D) (i : Fin 3)
    [Nonempty (Index d i)] (pick : I→Index d i) (x : I→Plane)
    (center : ∀ q,x q∈(pick q).1.middle \ {(pick q).1.left,(pick q).1.right}) :
    ∃ (m : ℕ) (R : Schoenflies.ClosedPolygon m) (bit : Bool)
        (h : ↥(frontier (D.pieces i)) ≃ₜ ↥R.carrier),
      (∀ q y,y∈(pick q).1.middle→∀ hy : y∈frontier (D.pieces i),(h ⟨y,hy⟩).val=y) ∧
      ∀ q,∃ (k : Fin (m+3)) (t : ℝ), 0<t ∧ t<1 ∧
        coords (x q)=GeometricSubdivision.edgePoint (vertex R k) (vertex R (next k)) t ∧
        CellOrientation.SideAt (coords '' D.pieces i) (vertex R k) (vertex R (next k)) (coords (x q)) bit := by
  classical
  obtain ⟨C⟩ := exists_subdivision d i
  choose which eq _ using C.recover
  have cv : (⋃ e,(C.edge e).carrier)=frontier (D.pieces i) :=
    Subset.antisymm (iUnion_subset C.sub) (fun y hy => mem_iUnion.mpr (C.cover y hy))
  have xc (e f : Fin C.count) (ne : e≠f) (y : Plane) (he : y∈(C.edge e).carrier)
      (hf : y∈(C.edge f).carrier) :
      (y=(C.edge e).start ∨ y=(C.edge e).finish) ∧ (y=(C.edge f).start ∨ y=(C.edge f).finish) := by
    exact ⟨by by_contra hz; exact disjoint_left.mp (C.sep e f ne) ⟨he,hz⟩ hf,
      by by_contra hz; exact disjoint_left.mp (C.sep f e ne.symm) ⟨hf,hz⟩ he⟩
  have straight (k : Index d i) : (C.edge (which k)).IsStraight := by
    have a := Alpha.arc_upstream (C.edge (which k))
    have equal : (C.edge (which k)).carrier=segment ℝ k.1.left k.1.right := (eq k).trans k.val.straight
    have con : Convex ℝ (C.edge (which k)).carrier := equal.symm ▸ convex_segment _ _
    exact a.eq_of_subset_arc (Schoenflies.isArcBetween_segment (Alpha.arc_start_ne_finish _))
      a subset_rfl (con.segment_subset a.left_mem a.right_mem)
  obtain ⟨am,_,_,apart⟩ := Visit.family d i
  have ac (q : I) : x q∈Beta.arcOpen (C.edge (which (pick q))) := by
    refine ⟨(eq _).ge (center q).1,?_⟩
    intro hh
    apply disjoint_left.mp (open_middle_unmarked am apart (pick q)) (center q)
    rcases hh with hh|hh
    · exact hh ▸ (C.ends _).1
    · exact hh ▸ (C.ends _).2
  obtain ⟨m,R,b,h,hfix,sgn⟩ := original_owner_common_bit _ (D.jordan i) C.edge cv xc
    (fun q => which (pick q)) x (fun q => straight _) ac
  exact ⟨m,R,b,h,fun q y hy => hfix q y ((eq _).ge hy),sgn⟩
end RegularJordan.ActualSlots
#print axioms RegularJordan.ActualSlots.common_original_orientation
