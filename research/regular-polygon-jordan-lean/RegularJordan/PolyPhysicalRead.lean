import RegularJordan.PolyMarkedSide
import RegularJordan.PolyObservedSign
import RegularJordan.ActualRectangles

/-! No prescribed cyclic traversal: one finite marked drawing is constructed
from the real selected closed middles of this material circle. Its tests
determine both sense-of-traversal along any actual visit and the start
versus finish of each real residual rectangle incident to it. -/
noncomputable section
namespace RegularJordan.ActualSlots.PhysicalRead
open Set CurvedDudeney RegularPolygonJordan.Dynamics RegularJordan.MiddleSlots
open CurvedJ3.PolyReplace CurvedJ3.PolyReplace.MarkedSide
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def center {d : System D} (v : Visit d) : Plane :=
  AffineMap.lineMap v.left v.right (1/2:ℝ)

theorem center_open {d : System D} (v : Visit d) : center v ∈ v.middle\{v.left,v.right} := by
  have zo : center v∈openSegment ℝ v.left v.right := by
    rw [openSegment_eq_image_lineMap]; exact ⟨1/2,⟨by norm_num,by norm_num⟩,rfl⟩
  refine ⟨v.straight.ge (openSegment_subset_segment ℝ _ _ zo),?_⟩
  rintro (h|h)
  · exact v.proper (left_mem_openSegment_iff.mp (h ▸ zo))
  · exact v.proper (right_mem_openSegment_iff.mp (h ▸ zo))

def marks' (d : System D) (i : Fin 3) : Finset Plane :=
  ((marks_finite (l d i) (r d i)).union (finite_range (fun j : Index d i => center j.val))).toFinset

theorem mark_mem {d : System D} {i : Fin 3} {p : Plane} (hp : p∈marks (l d i) (r d i)) :
    p∈marks' d i := by
    simp only [marks', Set.Finite.mem_toFinset]
    exact Or.inl hp
theorem cent_mem {d : System D} {i : Fin 3} (v : Index d i) :
    center v.1∈marks' d i := by
    simp only [marks', Set.Finite.mem_toFinset]
    exact Or.inr ⟨v,rfl⟩
theorem marks_on {d : System D} {i : Fin 3} : (marks' d i:Set Plane)⊆frontier (D.pieces i) := by
  intro p hp
  obtain ⟨am,_,inc,_⟩ := Visit.family d i
  change p ∈ marks' d i at hp
  simp only [marks', Set.Finite.mem_toFinset] at hp
  rcases hp with h|⟨v,rfl⟩
  · obtain ⟨v,h|h⟩ := marks_spec.mp h
    · exact h.symm ▸ inc v (am v).left_mem
    · exact h.symm ▸ inc v (am v).right_mem
  · exact inc v (center_open v.1).1

structure Model (d : System D) (i : Fin 3) where
  n : ℕ
  A : Fin n→Arc
  probe : Index d i→Fin n
  middle : ∀ j,(A (probe j)).carrier=j.val.middle
  drawing : Drawing (D.pieces i) A probe (fun j => center j.val) (marks' d i)

theorem model_exists (d : System D) (i : Fin 3) (non : Nonempty (Index d i)) : Nonempty (Model d i) := by
  classical
  letI := non
  obtain ⟨C⟩ := exists_subdivision d i
  choose pick eq _ using C.recover
  have cv : (⋃ e,(C.edge e).carrier)=frontier (D.pieces i) :=
    Subset.antisymm (iUnion_subset C.sub) (fun y hy => mem_iUnion.mpr (C.cover y hy))
  have xc (e f : Fin C.count) (ne : e≠f) (y : Plane) (he : y∈(C.edge e).carrier)
      (hf : y∈(C.edge f).carrier) :
      (y=(C.edge e).start ∨ y=(C.edge e).finish) ∧ (y=(C.edge f).start ∨ y=(C.edge f).finish) := by
    exact ⟨by by_contra hn; exact disjoint_left.mp (C.sep e f ne) ⟨he,hn⟩ hf,
      by by_contra hn; exact disjoint_left.mp (C.sep f e ne.symm) ⟨hf,hn⟩ he⟩
  have str (j : Index d i) : (C.edge (pick j)).IsStraight := by
    have am := Alpha.arc_upstream (C.edge (pick j))
    have he : (C.edge (pick j)).carrier=segment ℝ j.val.left j.val.right := (eq j).trans j.val.straight
    have conv : Convex ℝ (C.edge (pick j)).carrier := he.symm ▸ convex_segment _ _
    exact am.eq_of_subset_arc (Schoenflies.isArcBetween_segment (Alpha.arc_start_ne_finish _))
      am subset_rfl (conv.segment_subset am.left_mem am.right_mem)
  obtain ⟨am,_,_,sep⟩ := Visit.family d i
  have ctr (j : Index d i) : center j.1∈Beta.arcOpen (C.edge (pick j)) := by
    have h := center_open j.1
    refine ⟨(eq j).ge h.1,?_⟩
    rintro (e|e)
    · exact disjoint_left.mp (open_middle_unmarked am sep j) h (e.symm ▸ (C.ends _).1)
    · exact disjoint_left.mp (open_middle_unmarked am sep j) h (e.symm ▸ (C.ends _).2)
  obtain ⟨w⟩ := MarkedSide.from_old _ (D.jordan i) C.edge cv xc pick _
    str ctr (marks' d i) marks_on
  exact ⟨⟨C.count,C.edge,pick,eq,w⟩⟩

def model (d : System D) (i : Fin 3) (non : Nonempty (Index d i)) : Model d i :=
  (model_exists d i non).some

variable {d : System D} {i : Fin 3}
namespace Model
variable (M : Model d i)

def sense (v : Index d i) : Bool := decide (M.drawing.Leaves v.1.left v.1.middle)

theorem left_mem (j : Index d i) : j.1.left∈marks' d i :=
  mark_mem (marks_spec.mpr ⟨j,Or.inl rfl⟩)
theorem right_mem (j : Index d i) : j.1.right∈marks' d i :=
  mark_mem (marks_spec.mpr ⟨j,Or.inr rfl⟩)

theorem mid_xor (j : Index d i) :
    M.drawing.Leaves j.1.left j.1.middle ↔ ¬ M.drawing.Leaves j.1.right j.1.middle := by
  exact M.drawing.old_arc_ends j.1.arc ((Visit.family d i).2.2.1 j) (left_mem j) (right_mem j)

/-- Evaluate an incoming/outgoing flag at a true rectangle end lying
on the specified visit.  The residual may have both endpoints on the same
visit; no generic-position exception is inserted. -/
theorem at_tip {H : Set Plane} {p q : Plane} (ah : Schoenflies.IsArcBetween H p q)
    (sH : H⊆remaining d i) (hp : p∈marks' d i) (hq : q∈marks' d i)
    (v : Index d i) (k : Bool)
    (eq : p=if k then v.1.right else v.1.left) :
    decide (k=M.sense v) = decide (M.drawing.Leaves p H) := by
  have msub := (Visit.family d i).2.2.1 v
  have hsub : H⊆frontier (D.pieces i) := fun _ h => (sH h).1
  have meet : v.1.middle ∩ H ⊆ {v.1.left,v.1.right} := by
    intro z hz
    by_contra hn
    exact (sH hz.2).2 (mem_iUnion.mpr ⟨v,hz.1,hn⟩)
  have rmeet : v.1.middle ∩ H ⊆ {v.1.right,v.1.left} := by
    rw [Set.pair_comm]; exact meet
  cases k
  · change p=v.1.left at eq
    subst p
    have h := M.drawing.old_arc_join v.1.arc ah msub hsub hp (right_mem v) hq meet
    by_cases hh : M.drawing.Leaves v.1.left v.1.middle
    · simp [sense,hh,h.mp hh]
    · have yes := Classical.not_not.mp (fun he => hh (h.mpr he))
      simp [sense,hh,yes]
  · change p=v.1.right at eq
    subst p
    have h := M.drawing.old_arc_join v.1.arc.reverse ah msub hsub hp (left_mem v) hq rmeet
    have hm := M.mid_xor v
    by_cases hh : M.drawing.Leaves v.1.left v.1.middle
    · have yes := Classical.not_not.mp (fun he => (hm.mp hh) (h.mpr he))
      simp [sense,hh,yes]
    · have hr := Classical.not_not.mp (fun hr => hh (hm.mpr hr))
      simp [sense,hh,h.mp hr]

end Model
end RegularJordan.ActualSlots.PhysicalRead
#print axioms RegularJordan.ActualSlots.PhysicalRead.model_exists
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.at_tip
