import RegularJordan.PolyVisitSign
import RegularJordan.PolyEndpointSide
import RegularJordan.PolySeamSign

/-! The same global material orientation yields a true positive-left
unit vector at each selected endpoint, including after applying the
original rigid motion. Two distinct owners read at one physical point
therefore yield opposite unit vectors. -/
noncomputable section
namespace CurvedJ3.PolyReplace.SeamSign
open Set JordanDissection.PolygonalCoordinates PolygonDissection
open PolygonDissection.ProblemStatement

def normalized (a b : EPlane) : EPlane := (‖b-a‖⁻¹:ℝ) • (b-a)
def directed (bit : Bool) (a b : EPlane) : EPlane := if bit then normalized a b else normalized b a

theorem norm_normalized (a b : EPlane) (ne : a≠b) : ‖normalized a b‖=1 := by
  have n : 0<‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n),inv_mul_cancel₀ n.ne']

theorem norm_directed (bit : Bool) (a b : EPlane) (ne : a≠b) : ‖directed bit a b‖=1 := by
  cases bit
  · exact norm_normalized b a ne.symm
  · exact norm_normalized a b ne

theorem normalize_axis (K : Set EPlane) (a b p : EPlane) (ne : a≠b) (atEnd : p=a ∨ p=b)
    (h : CellOrientation.SideAt (coords '' K) (coords a) (coords b) (coords p) true) :
    Left K p (normalized a b) := by
  obtain ⟨U,ho,hp,germ⟩ := h
  refine ⟨U,ho,hp,?_⟩
  intro z hz
  have n : 0<‖b-a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))
  have eq : CellOrientation.signedLine (coords p) (coords p+coords (normalized a b)) z=
      ‖b-a‖⁻¹*CellOrientation.signedLine (coords a) (coords b) z := by
    rcases atEnd with rfl|rfl <;>
      dsimp [CellOrientation.signedLine,AffineSectorTransport.det,normalized,coords_apply] <;> ring
  change z∈interior (coords '' K) ↔ 0<_
  rw [eq,mul_pos_iff_of_pos_left n]
  exact germ z hz

theorem directed_axis (K : Set EPlane) (a b p : EPlane) (ne : a≠b) (atEnd : p=a ∨ p=b)
    (bit : Bool) (h : CellOrientation.SideAt (coords '' K) (coords a) (coords b) (coords p) bit) :
    Left K p (directed bit a b) := by
  cases bit
  · exact normalize_axis K b a p ne.symm atEnd.symm (CellOrientation.sideAt_reverse _ _ _ _ false h)
  · exact normalize_axis K a b p ne atEnd h

end CurvedJ3.PolyReplace.SeamSign

namespace RegularJordan.ActualSlots.PhysicalRead.Model
open Set CurvedDudeney RegularPolygonJordan.Dynamics RegularJordan.MiddleSlots
open JordanDissection.PolygonalCoordinates PolygonDissection
open CurvedJ3.PolyReplace
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D} {i : Fin 3}
variable (M : Model d i)
def sign (v : Index d i) := if M.sense v then M.drawing.bit else !M.drawing.bit

theorem flip_along {K : Set (ℝ×ℝ)} {a b : ℝ×ℝ} {c : Bool}
    (h : StraightSide.Along K a b c) : StraightSide.Along K b a (!c) := by
  intro t ht ht'
  have hc := CellOrientation.sideAt_reverse _ _ _ _ _ (h (1-t) (by linarith) (by linarith))
  have eq : GeometricSubdivision.edgePoint a b (1-t)=GeometricSubdivision.edgePoint b a t := by
    apply Prod.ext <;> dsimp [GeometricSubdivision.edgePoint] <;> ring
  rwa [eq] at hc

theorem increasing_side (v : Index d i) :
    StraightSide.Along (coords '' D.pieces i) (coords v.1.left) (coords v.1.right) (M.sign v) := by
  have q := M.true_along v
  cases h : M.sense v
  · simp only [h,Bool.false_eq_true,if_false] at q
    simpa only [sign,h,Bool.false_eq_true,if_false] using flip_along q
  · simp only [h,if_true] at q
    simpa only [sign,h,if_true] using q

theorem source_end (v : Index d i) (e : Bool) :
    CellOrientation.SideAt (coords '' D.pieces i) (coords v.1.left) (coords v.1.right)
      (coords (v.1.coord (Flags.time v.1.1 e))) (M.sign v) := by
  have h := M.increasing_side v
  have hp : StraightSide.Along (coords '' D.pieces v.1.owner)
      (coords v.1.left) (coords v.1.right) (M.sign v) := v.2.symm ▸ h
  simpa only [v.2] using StraightSide.actual_trim_ends v.1 hp e

theorem true_left_source (v : Index d i) (e : Bool) :
    SeamSign.Left (D.pieces i) (v.1.coord (Flags.time v.1.1 e))
      (SeamSign.directed (M.sign v) v.1.left v.1.right) := by
  apply SeamSign.directed_axis _ _ _ _ v.1.proper _ _ (M.source_end v e)
  cases e
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem true_left_target (v : Index d i) (e : Bool) :
    SeamSign.Left (D.motion i '' D.pieces i) (D.motion i (v.1.coord (Flags.time v.1.1 e)))
      (SeamSign.directed (pushedBit (D.motion i) (M.sign v))
        (D.motion i v.1.left) (D.motion i v.1.right)) := by
  refine SeamSign.directed_axis _ _ _ _ ((D.motion i).injective.ne v.1.proper) ?_ _ ?_
  · cases e
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simpa only [rigid_coords] using push_original_side (D.pieces i) (D.motion i)
      (coords v.1.left) (coords v.1.right) (coords (v.1.coord (Flags.time v.1.1 e)))
      (M.sign v) (M.source_end v e)

end RegularJordan.ActualSlots.PhysicalRead.Model
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.true_left_source
#print axioms RegularJordan.ActualSlots.PhysicalRead.Model.true_left_target
