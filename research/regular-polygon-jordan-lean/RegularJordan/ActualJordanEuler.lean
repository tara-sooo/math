import RegularJordan.ActualHorizontalEuler
import RegularJordan.ActualCapGaps
/-! The geometric level equation and its two-level sum from the actual
capped, trimmed three-owner dissection. No Euler characteristic, count,
gap bijection or abstract surface certificate is an input. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}

theorem actual_level (p : Pieces d) (b : Bool) (extra : Finset Plane) :
    2*chi p b extra-(Nat.card (Rect.Selected p):ℤ) = (Nat.card (Cap.Gaps p b):ℤ)-localRes p b :=
  level_with_gaps p b extra (Cap.gapEnds p b)

def residualChi (p : Pieces d) (extra : Bool → Finset Plane) : ℤ :=
  chi p false (extra false) + chi p true (extra true) - Nat.card (Rect.Selected p)

theorem actual_euler (p : Pieces d) (extra : Bool → Finset Plane) :
    2*residualChi p extra=
      (Nat.card (Cap.Gaps p false):ℤ)+Nat.card (Cap.Gaps p true)-localRes p false-localRes p true :=
  PhysicalEuler.residual (actual_level p false _) (actual_level p true _)

#print axioms actual_level
#print axioms actual_euler
end RegularJordan.ActualSlots.HLevel
