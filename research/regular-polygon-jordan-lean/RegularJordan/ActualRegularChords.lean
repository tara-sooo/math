import RegularJordan.SideScales
import RegularJordan.HostCorners
import PolygonDissection.ProblemStatement

/-! Adjacent vertex differences and their positive rotations in the
actual Euclidean regular-host coordinates. The last-to-first edge
is included by the root-of-unity identity, not by an unsigned length
convention. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualRegularChords
open CurvedDudeney RegularJordan.Rim
open scoped Real
attribute [local instance] Complex.finrank_real_complex_fact
local notation "nxt" => PolygonDissection.ProblemStatement.next

theorem nextPoint (c u : ℂ) {n : ℕ} (i : Fin n) :
    point c u n (nxt i).val=point c u n (i.val+1) := by
  change c+u*(step n)^((i.val+1)%n)=c+u*(step n)^(i.val+1)
  rw [← pow_eq_pow_mod (i.val+1) (step_pow (Nat.zero_lt_of_lt i.isLt))]

theorem nextChord (c u : ℂ) {n : ℕ} (i : Fin n) :
    chord c u n (nxt i).val=chord c u n (i.val+1) := by
  simp only [chord_fact]
  rw [show (nxt i).val = (i.val+1)%n from rfl]
  rw [← pow_eq_pow_mod (i.val+1) (step_pow (Nat.zero_lt_of_lt i.isLt))]

theorem side_length (c u : ℂ) (n : ℕ) (i : Fin n) :
    dist (vertex c u n i) (vertex c u n (nxt i))=UnitFrames.side u n := by
  change dist (coord (point c u n i.val)) (coord (point c u n (nxt i).val))=_
  rw [dist_coord,nextPoint,dist_comm,dist_eq_norm]
  exact UnitFrames.chord_norm _ _ _ _

theorem true_turn (c : ℂ) {u : ℂ} {n : ℕ} (hu : u≠0) (hn : 3≤n) (i : Fin n) :
    Complex.orientation.oangle (chord c u n i.val) (chord c u n (nxt i).val) =
      ((2/(n:ℝ)*π:ℝ):Real.Angle) := by
  rw [nextChord,chord_turn c hu hn]

#print axioms side_length
#print axioms true_turn
end RegularJordan.ActualRegularChords
