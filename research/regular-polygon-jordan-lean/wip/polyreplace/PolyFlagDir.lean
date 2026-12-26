import RegularJordan.PolyAngleFlags

/-! Comparing a material's directed vector to the actual positive
ray from a chosen trim end into its middle directly evaluates enter.
Thus equal inward rays and opposite physical directions force opposite
actual enter bits, even if the intrinsic visit records use opposite
parameter directions. -/
noncomputable section
open JordanDissection.PolygonalCoordinates
namespace CurvedJ3.PolyReplace.SeamSign
def atEnd (k : Bool) (a b : EPlane) := if k then b else a

theorem endpoint_direction (bit k : Bool) (a b : EPlane) :
    directed bit a b=if decide (k=bit) then -normalized (atEnd k a b) (atEnd (!k) a b)
      else normalized (atEnd k a b) (atEnd (!k) a b) := by
  cases bit <;> cases k <;> simp only [directed,atEnd,decide_true,decide_false,Bool.true_eq_false,
    Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true]
  all_goals first | rfl | rw [normalized_reverse]

theorem opposite_sign_of_inward {x y : EPlane} (mark mark' : Bool) (non : x≠0)
    (same : x=y)
    (op : (if mark then -x else x)= -(if mark' then -y else y)) : mark≠mark' := by
  have kill (z : EPlane) (h : z= -z) : z=0 := by
    ext i
    have e := congrArg (fun k : EPlane => k i) h
    change z i= -(z i) at e
    change z i=0
    linarith only [e]
  subst y
  rintro rfl
  cases mark <;> simp only [if_true,if_false,Bool.false_eq_true,neg_neg] at op
  · exact non (kill x op)
  · exact non (kill x op.symm)

end CurvedJ3.PolyReplace.SeamSign
#print axioms CurvedJ3.PolyReplace.SeamSign.endpoint_direction
#print axioms CurvedJ3.PolyReplace.SeamSign.opposite_sign_of_inward
