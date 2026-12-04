import CurvedDudeney.Contracts

namespace CurvedDudeney.Zeta

/-- Field interface: no total-real or projection theorem is assumed. -/
def FieldObstruction (K : Subfield ℝ) : Prop :=
  UnitSquareSide ∉ K ∧ Real.sqrt 3 ∈ K

end CurvedDudeney.Zeta
