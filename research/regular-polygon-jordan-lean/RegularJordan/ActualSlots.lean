import RegularJordan.CutOwner
import CurvedJ3.PhysicalMiddles
import RegularJordan.JordanReduction

/-! # Cut the three original circles at the ends of the transported middles.

The data are constructed from the dissection. Even if a motion occurs
several times, its owner and each of its visits keep their own identities.
-/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots
open Set CurvedDudeney RegularPolygonJordan.Dynamics MiddleSlots
open scoped Classical

variable {X Y : Set Plane} {D : Dissection X Y 3}

abbrev Index (d : System D) (i : Fin 3) := Visit.onPiece d i
def mid (d : System D) (i : Fin 3) (j : Index d i) := j.1.middle
def l (d : System D) (i : Fin 3) (j : Index d i) := j.1.left
def r (d : System D) (i : Fin 3) (j : Index d i) := j.1.right

abbrev Subdivision (d : System D) (i : Fin 3) :=
  CutOwner (frontier (D.pieces i)) (mid d i) (l d i) (r d i)

theorem exists_subdivision (d : System D) (i : Fin 3) [Nonempty (Index d i)] :
    Nonempty (Subdivision d i) := by
  obtain ⟨arcs,proper,sub,apart⟩ := Visit.family d i
  exact cut_owner (Alpha.jordanPieceTopology _ (D.jordan i)).2.2.2.2
    (mid d i) (l d i) (r d i) arcs proper sub apart

/-- Empty means an entire uncut cylinder, with no fictitious cutpoints. -/
theorem from_dissection (D : Dissection X Y 3) (hx : Convex ℝ X) (hy : Convex ℝ Y)
    (m : Bool → Finset Plane) :
    ∃ d : System D, Retains d m ∧
      ∀ i, IsEmpty (Index d i) ∨ Nonempty (Subdivision d i) := by
  obtain ⟨d,h⟩ := exists_marked_system hx hy D m
  refine ⟨d,h,fun i => ?_⟩
  rcases isEmpty_or_nonempty (Index d i) with he|hn
  · exact Or.inl he
  · exact Or.inr (exists_subdivision d i)

#print axioms from_dissection
end RegularJordan.ActualSlots
