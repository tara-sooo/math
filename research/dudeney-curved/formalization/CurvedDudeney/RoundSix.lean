import CurvedDudeney.Alpha.EnumerationFree
import CurvedDudeney.Beta.EnumerationFree
import CurvedDudeney.Gamma.EnumerationFree.SevenRigidity
import CurvedDudeney.Gamma.EnumerationFree.PassPaths
import CurvedDudeney.Delta.EnumerationFree.MotionWords
import CurvedDudeney.Epsilon.EnumerationFree.Surjectivity
import CurvedDudeney.Epsilon.EnumerationFree.CoordinateRows
import CurvedDudeney.Zeta.EnumerationFree.SideBalance
import CurvedDudeney.Eta.EnumerationFree.Terminal

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open Set

/-- The properness input to residual-gap construction is now supplied
by the actual exterior geometry, independently of residual finiteness. -/
theorem residualClosure_proper_actual {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F) (i : Fin 3) :
    residualClosure F i ⊂ frontier (D.pieces i) :=
  Beta.residualClosure_proper_of_exterior S (Alpha.exteriorIntervals D I J).2 i

/-- The tight three-triple case directly supplies the opposite-side
junctions from the independent square geometry. -/
theorem square_junctions_of_three_triples {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) (ht : 3 ≤ (Eta.tripleSites J).card) :
    ∃ x y : Plane, x ≠ y ∧
      (↑(J.junctions .target) : Set Plane) = {x,y} ∧
      ¬ OuterCorner .target x ∧ ¬ OuterCorner .target y ∧
      ((x 1 = 0 ∧ y 1 = equalAreaSide) ∨
       (y 1 = 0 ∧ x 1 = equalAreaSide) ∨
       (x 0 = 0 ∧ y 0 = equalAreaSide) ∨
       (y 0 = 0 ∧ x 0 = equalAreaSide)) :=
  Eta.squareTwoJunctionsOpposite D I J (Eta.three_triples_force_junction_counts J ht).2

end CurvedDudeney.EnumerationFree
