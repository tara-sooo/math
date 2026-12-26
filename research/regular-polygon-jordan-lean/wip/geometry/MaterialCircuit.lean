import RegularJordan.MaterialTrail
import RegularJordan.BoundaryCensus
import Mathlib.Algebra.BigOperators.Fin

/-! Close each contour exactly at its own starting physical point.
The once-per-boundary orientation bijection converts all closed-walk
fiber counts into the sum over actual band sides, not twice that sum. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActualSlots.MaterialCircuit
open Set Function Equiv CurvedDudeney RegularPolygonJordan BoundaryCensus
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3} {d : Dynamics.System D}
variable {A : Type*} (next : Perm A) (pt : A→State d)
    (step : ∀ x,Trail d (pt x) (pt (next x)))

def iterateTrace (x : A) (k : ℕ) : Trail d (pt x) (pt ((⇑next)^[k] x)) :=
  match k with
  | 0 => .nil _
  | n+1 => ((iterateTrace x n).thenTrail (step ((⇑next)^[n] x))).retarget
      (congrArg pt (iterate_succ_apply' (⇑next) n x).symm)

theorem iterate_weight (x : A) (k : ℕ) (f : State d→ℤ) :
    (iterateTrace next pt step x k).tally f =
      ∑ j : Fin k,(step ((⇑next)^[j.val] x)).tally f := by
  induction k with
  | zero => simp [iterateTrace,Trail.tally]
  | succ k ih =>
    rw [iterateTrace,Trail.retarget,Trail.cast_tally,Trail.then_tally,ih,Fin.sum_univ_castSucc]
    rfl

def circle (x : A) : Trail d (pt x) (pt x) :=
  (iterateTrace next pt step x (minimalPeriod (⇑next) x)).retarget
    (congrArg pt (isPeriodicPt_minimalPeriod (⇑next) x).eq)

theorem circle_weight (x : A) (f : State d→ℤ) :
    (circle next pt step x).tally f =
      ∑ j : Fin (minimalPeriod (⇑next) x),(step ((⇑next)^[j.val] x)).tally f := by
  rw [circle,Trail.retarget,Trail.cast_tally,iterate_weight]

variable [Finite A] {T : Type*} [Fintype T] (a b : Perm A)
local instance compFT : Fintype (BoundaryCensus.Component a b) := Fintype.ofFinite _

theorem all_weights (p : A→T) (fiber : CurvedJ3.StarOrder.Fiber p b)
    (ia : Involutive a) (ib : Involutive b) (fa : ∀ i,a i≠i) (fb : ∀ i,b i≠i)
    (node : A→State d) (hop : ∀ x,Trail d (node x) (node ((a*b) x)))
    (f : State d→ℤ) (how : T→ℤ) (one : ∀ x,(hop x).tally f=how (p x)) :
    (∑ c : BoundaryCensus.Component a b,(circle (a*b) node hop c.out).tally f) = ∑ t,how t := by
  let e := bandEnumeration a b ia ib fa fb p fiber
  calc
    _ = ∑ c : BoundaryCensus.Component a b, ∑ j : BoundaryCensus.Period a b c,
      how (p (atFlag a b ⟨c,j⟩)) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [circle_weight]
        apply Finset.sum_congr rfl
        intro j _
        exact one _
    _ = ∑ t : BoundaryCensus.Read a b, how (e t) := (Fintype.sum_sigma (fun u : BoundaryCensus.Read a b => how (p (atFlag a b u)))).symm
    _ = ∑ t,how t := e.sum_comp _
#print axioms circle_weight
#print axioms all_weights
end RegularJordan.ActualSlots.MaterialCircuit
