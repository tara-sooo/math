import RegularJordan.PolyTrueCollarBit
import RegularJordan.ActualSlots
import RegularJordan.PolyPhysicalRows
import PortedPolygonal.Chunk005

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
    (pick : I→Index d i) (x : I→CurvedDudeney.Plane)
    (center : ∀ q,x q∈(pick q).1.middle \ {(pick q).1.left,(pick q).1.right}) :
    ∃ (m : ℕ) (R : Schoenflies.ClosedPolygon m) (bit : Bool)
        (h : ↥(frontier (D.pieces i)) ≃ₜ ↥R.carrier),
      (∀ q y,y∈(pick q).1.middle→∀ hy : y∈frontier (D.pieces i),(h ⟨y,hy⟩).val=y) ∧
      ∀ q,∃ (k : Fin (m+3)) (t : ℝ), 0<t ∧ t<1 ∧
        coords (x q)=GeometricSubdivision.edgePoint (CurvedJ3.PolyReplace.CycleRaw.vertex R k) (CurvedJ3.PolyReplace.CycleRaw.vertex R (next k)) t ∧
        CellOrientation.SideAt (coords '' D.pieces i) (CurvedJ3.PolyReplace.CycleRaw.vertex R k) (CurvedJ3.PolyReplace.CycleRaw.vertex R (next k)) (coords (x q)) bit := by
  classical
  by_cases non : Nonempty (Index d i)
  · letI := non
    obtain ⟨C⟩ := exists_subdivision d i
    choose which eq _ using C.recover
    have cv : (⋃ e,(C.edge e).carrier)=frontier (D.pieces i) :=
      Subset.antisymm (iUnion_subset C.sub) (fun y hy => mem_iUnion.mpr (C.cover y hy))
    have xc (e f : Fin C.count) (ne : e≠f) (y : CurvedDudeney.Plane) (he : y∈(C.edge e).carrier)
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
  · have no (q : I) : False := non ⟨pick q⟩
    let T := d.cuts false
    obtain ⟨rows⟩ := owner_rows_from_true_partition (partition D false) T
      (RegularPolygonJordan.Physical.sites T : Set EPlane)
      (RegularPolygonJordan.Physical.sites T).finite_toSet subset_rfl
    have cv : (⋃ e,(rows.arc i e).carrier)=frontier (D.pieces i) :=
      Subset.antisymm (iUnion_subset (rows.sub i)) (fun y hy => mem_iUnion.mpr (rows.cover i y hy))
    have sep (e f : Fin (rows.n i)) (ne : e≠f) (y : EPlane) (hy : y∈(rows.arc i e).carrier)
        (hz : y∈(rows.arc i f).carrier) :
        (y=(rows.arc i e).start ∨ y=(rows.arc i e).finish) ∧
        (y=(rows.arc i f).start ∨ y=(rows.arc i f).finish) := by
      exact ⟨by by_contra hn; exact disjoint_left.mp (rows.sep i e f ne) ⟨hy,hn⟩ hz,
        by by_contra hn; exact disjoint_left.mp (rows.sep i f e ne.symm) ⟨hz,hn⟩ hy⟩
    obtain ⟨m,R,b,h,_,_⟩ := original_owner_common_bit _ (D.jordan i) (rows.arc i) cv sep
      (fun q : I => (no q).elim) x (fun q => (no q).elim) (fun q => (no q).elim)
    exact ⟨m,R,b,h,fun q => (no q).elim,fun q => (no q).elim⟩

/-- Transport the *same* old oriented traversal; the bit change is
determined once by the determinant of the real material motion. -/
def pushedBit (f : EPlane ≃ᵢ EPlane) (bit : Bool) : Bool := by
  classical
  exact if bit then decide (LeafRigidOrientation.orientation (rigid f) = 1)
    else !(decide (LeafRigidOrientation.orientation (rigid f) = 1))

theorem push_original_side (P : Set EPlane) (f : EPlane ≃ᵢ EPlane) (a b z : ℝ×ℝ)
    (bit : Bool) (h : CellOrientation.SideAt (coords '' P) a b z bit) :
    CellOrientation.SideAt (coords '' (f '' P)) ((rigid f).toEquiv a) ((rigid f).toEquiv b)
      ((rigid f).toEquiv z) (pushedBit f bit) := by
  classical
  rw [←rigid_image]
  cases bit
  · have g := CellOrientation.sideAt_reverse _ _ _ _ false h
    have q := LeafRigidOrientation.sideAt_image (rigid f) _ b a z g
    exact CellOrientation.sideAt_reverse _ _ _ _ _ q
  · exact LeafRigidOrientation.sideAt_image (rigid f) _ _ _ _ h

theorem both_original_sides {I : Type*} [Finite I] (d : System D) (i : Fin 3)
    (pick : I→Index d i) (x : I→CurvedDudeney.Plane)
    (center : ∀ q,x q∈(pick q).1.middle \ {(pick q).1.left,(pick q).1.right}) :
    ∃ (m : ℕ) (R : Schoenflies.ClosedPolygon m) (bit : Bool)
        (h : ↥(frontier (D.pieces i)) ≃ₜ ↥R.carrier),
      (∀ q y,y∈(pick q).1.middle→∀ hy : y∈frontier (D.pieces i),(h ⟨y,hy⟩).val=y) ∧
      ∀ q,∃ (k : Fin (m+3)) (t : ℝ), 0<t ∧ t<1 ∧
        (let a := CurvedJ3.PolyReplace.CycleRaw.vertex R k
         let b := CurvedJ3.PolyReplace.CycleRaw.vertex R (next k)
         let f := rigid (D.motion i)
         coords (x q)=GeometricSubdivision.edgePoint a b t ∧
         CellOrientation.SideAt (coords '' D.pieces i) a b (coords (x q)) bit ∧
         CellOrientation.SideAt (coords '' (D.motion i '' D.pieces i)) (f.toEquiv a) (f.toEquiv b)
           (coords (D.motion i (x q))) (pushedBit (D.motion i) bit)) := by
  obtain ⟨m,R,bit,h,hf,z⟩ := common_original_orientation d i pick x center
  refine ⟨m,R,bit,h,hf,?_⟩
  intro q
  obtain ⟨k,t,h0,h1,e,side⟩ := z q
  refine ⟨k,t,h0,h1,e,side,?_⟩
  simpa only [rigid_coords] using push_original_side _ (D.motion i) _ _ _ _ side

end RegularJordan.ActualSlots
#print axioms RegularJordan.ActualSlots.common_original_orientation

#print axioms RegularJordan.ActualSlots.both_original_sides
