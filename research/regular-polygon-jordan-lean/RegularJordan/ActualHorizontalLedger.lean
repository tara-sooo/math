import RegularJordan.ActualHorizontalCharge
import RegularJordan.ActualJordanEuler
import RegularJordan.ActualHorizontalSite
/-! Geometric Euler and flat-budget in exactly the per-row integer form.
The two resources count real sites; the two rim tip counts are genuine
extreme tips of the chosen cap marks. Rows do not receive imaginary
corners to account for additional cuts. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.HLevel
open Set CurvedDudeney RegularPolygonJordan RegularPolygonJordan.Dynamics Horizontal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : System D}
variable (p : Pieces d) (b : Bool)

def units : ℕ := ∑ x ∈ (Physical.sites (d.cuts b)).filter (fun z=>z∈level p b), resource (d.cuts b) x
theorem units_cast : (units p b:ℤ)=localRes p b := by simp only [units,localRes,Nat.cast_sum]
theorem localRes_nonnegative : 0≤localRes p b := by rw [←units_cast]; exact Nat.cast_nonneg _

def tipCount (m : Bool → Finset Plane) := Nat.card (Cap.TrueTip m p b)
def flatCount (m : Bool → Finset Plane) := Nat.card (Cap.OpenRoot m p b)+Nat.card (Cap.LocalCut p b)

theorem gap_count_of_tips {m : Bool → Finset Plane} (keep : Retains d m) (sides : Cap.Sides d m b)
    (ext : ∀ x∈m b,x∈(Dynamics.host X Y b).extremePoints ℝ) :
    Nat.card (Cap.Gaps p b)=tipCount p b m+flatCount p b m := by
  let full := Cap.full_cover keep sides
  let eq := Cap.gapVertices p full
  letI : Finite (Cap.Vertices p b) := Finite.of_injective eq.symm eq.symm.injective
  have split := Nat.card_congr (eq.trans (Cap.tipRootCut keep sides ext p))
  simpa only [Nat.card_sum,tipCount,flatCount] using split

theorem flat_bound (m : Bool → Finset Plane) :
    flatCount p false m+flatCount p true m≤units p false+units p true := by
  have h := flat_budget m p
  rw [←units_cast,←units_cast] at h
  unfold flatCount
  exact_mod_cast h

/-- Positivity is not inferred merely from the nonemptiness of a selected
horizontal region: a real trim endpoint must be tracked back to a cap. -/
theorem gap_positive (one : Nat.card (Graph.Whole p)≤1) :
    0<Nat.card (Cap.Gaps p false)+Nat.card (Cap.Gaps p true) := by
  obtain ⟨t,g⟩ := gaps_nonempty_of_one p one
  have h : 0<Nat.card (Cap.Gaps p t) := Nat.card_pos_iff.mpr ⟨g,inferInstance⟩
  cases t <;> omega

theorem tip_free_bound {m : Bool → Finset Plane} (keep : Retains d m) (sides : ∀ b,Cap.Sides d m b)
    (ext : ∀ b,∀ x∈m b,x∈(Dynamics.host X Y b).extremePoints ℝ)
    (free : tipCount p false m+tipCount p true m=0) :
    Nat.card (Cap.Gaps p false)+Nat.card (Cap.Gaps p true)≤units p false+units p true := by
  rw [gap_count_of_tips p false keep (sides false) (ext false),
    gap_count_of_tips p true keep (sides true) (ext true)]
  have h := flat_bound p m
  omega

theorem local_ledger_euler {m : Bool → Finset Plane} (keep : Retains d m) (sides : ∀ b,Cap.Sides d m b)
    (ext : ∀ b,∀ x∈m b,x∈(Dynamics.host X Y b).extremePoints ℝ) (extra : Bool → Finset Plane) :
    2*residualChi p extra = (tipCount p false m:ℤ)+tipCount p true m+
      (flatCount p false m+flatCount p true m:ℕ) - (units p false+units p true:ℕ) := by
  have h := actual_euler p extra
  rw [gap_count_of_tips p false keep (sides false) (ext false),
    gap_count_of_tips p true keep (sides true) (ext true),←units_cast,←units_cast] at h
  push_cast at h ⊢
  omega

/-- The physical charging map proves more than the numerical classifier
requires: a component of Euler characteristic one needs two original
polygon corners in total. This is independent of the two side counts. -/
theorem twice_chi_le_tips {m : Bool → Finset Plane} (keep : Retains d m) (sides : ∀ b,Cap.Sides d m b)
    (ext : ∀ b,∀ x∈m b,x∈(Dynamics.host X Y b).extremePoints ℝ) (extra : Bool → Finset Plane) :
    2*residualChi p extra ≤ (tipCount p false m:ℤ)+tipCount p true m := by
  have e := local_ledger_euler p keep sides ext extra
  have h := flat_bound p m
  omega

#print axioms twice_chi_le_tips
#print axioms gap_positive
#print axioms gap_count_of_tips
#print axioms tip_free_bound
#print axioms local_ledger_euler
end RegularJordan.ActualSlots.HLevel
