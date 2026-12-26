import RegularJordan.CollarSum
import RegularJordan.ActualHorizontalLedger
import RegularJordan.ActualJordanEuler
import CurvedJ3.WeakLedger

/-! The weak congruence from individual geometric collar readings, opposite
straight seams, genuine regular corners, and each original rigid motion.
There is no equality of total turns, smoothness hypothesis, or angle
attached to an unrectifiable material arc in the inputs. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.Collar
open Set Function Module CurvedDudeney RegularPolygonJordan HLevel
open scoped Classical Real
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V=2)]
variable (o : Orientation ℝ V (Fin 2)) (p : Pieces d) (m : Bool→Finset Plane)
variable (full : ∀ b,(⋃ z : Cap.Port d b,Cap.fullClosed z)=Cap.rim d b)

structure LocalRead (b : Bool) (n : ℕ) where
  along : Dynamics.Visit d→Bool
  dir : Rect.Ends p→V
  nz : ∀ z,dir z≠0
  pair : ∀ r,enter along p (r,false)≠enter along p (r,true)
  oppositeSigns : ∀ k,enter along p ((chart p b).symm (k,false))≠enter along p ((chart p b).symm (k,true))
  seam : ∀ i,dir (occ p b (enter along p) oppositeSigns false (.inl i))=
    -dir (occ p b (enter along p) oppositeSigns true (.inl i))
  rim : ∀ g,o.oangle (dir (occ p b (enter along p) oppositeSigns true (.inr g)))
      (dir (occ p b (enter along p) oppositeSigns false (.inr g))) =
    if isTip p b m (full b) g then ((2/(n:ℝ)*π:ℝ):Real.Angle) else 0

def readDir {b : Bool} {n : ℕ} (h : LocalRead o p m full b n) (v : Bool) : Rect.Selected p→V :=
  onRect p (enter h.along p) h.dir h.pair v

theorem side_sum {b : Bool} {n : ℕ} (h : LocalRead o p m full b n) (v : V) (nv : v≠0)
    [Fintype (Rect.Selected p)] :
    (∑ a,o.oangle (readDir o p m full h true a) (readDir o p m full h false a)) =
      Nat.card (Rect.Interior p b) • (π:Real.Angle)+tipCount p b m • ((2/(n:ℝ)*π:ℝ):Real.Angle) := by
  letI : Finite (Set.range (Rect.coord p b)) := Set.finite_range _
  letI := Fintype.ofFinite (Rect.Interior p b)
  letI := Fintype.ofFinite (Cap.Gaps p b)
  exact sum_level o p b (enter h.along p) h.dir h.pair h.oppositeSigns m (full b) _ v nv h.nz h.seam h.rim

theorem actual_fraction {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (S : LocalRead o p m full false s) (T : LocalRead o p m full true t)
    (v : V) (vn : v≠0) (extra : Bool→Finset Plane)
    (motion : ∀ j : Rect.Selected p, ∃ f : V ≃ₗᵢ[ℝ] V,
      (Orientation.map (Fin 2) f.toLinearEquiv o=o ∧
        readDir o p m full T true j=f (readDir o p m full S true j) ∧
        readDir o p m full T false j=f (readDir o p m full S false j)) ∨
      (Orientation.map (Fin 2) f.toLinearEquiv o= -o ∧
        readDir o p m full T true j= -(f (readDir o p m full S false j)) ∧
        readDir o p m full T false j= -(f (readDir o p m full S true j)))) :
    ∃ k : ℤ,k*((s:ℤ)*t)=2*((tipCount p false m:ℤ)*t-(tipCount p true m:ℤ)*s) ∧
      k%2=((units p false:ℤ)+units p true)%2 := by
  letI := Fintype.ofFinite (Rect.Selected p)
  have via := AngleInventory.matched_slots o _ _ _ _ motion
  rw [side_sum o p m full S v vn,side_sum o p m full T v vn] at via
  have split (b : Bool) : Nat.card (Rect.Selected p)=Nat.card (Rect.Interior p b)+Nat.card (Cap.Gaps p b) := by
    have h := Rect.twice_rectangles p b
    have h' := Cap.twice_gaps p b
    omega
  have hS := actual_level p false (extra false)
  have hT := actual_level p true (extra true)
  rw [← units_cast] at hS hT
  exact EndpointAngles.weak_from_cut_ends hs ht (split false) (split true) hS hT via

#print axioms actual_fraction
end RegularJordan.ActualSlots.Collar
