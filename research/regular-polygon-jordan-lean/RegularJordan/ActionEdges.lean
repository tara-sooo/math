import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Ring

/-! For each queried **actual** edge (owner, source coordinate), evaluate
a free owner word by a Euclidean motion together with its signed number
of traversals of that edge, as a function of the actual start. In particular
formal cancellation removes an actual edge, not just two equal letters.
Group products are read from right to left. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.ActionEdges
variable {X : Type*} [PseudoEMetricSpace X]

structure Trace (X : Type*) [PseudoEMetricSpace X] where
  motion : X ≃ᵢ X
  count : X → ℤ

namespace Trace

@[ext] theorem ext' {a b : Trace X} (hm : a.motion=b.motion) (hc : ∀ x, a.count x=b.count x) :
    a=b := by
  cases a
  cases b
  congr 1
  exact funext hc

instance : Group (Trace X) where
  one := ⟨1, fun _ => 0⟩
  mul a b := ⟨a.motion*b.motion, fun x => b.count x + a.count (b.motion x)⟩
  inv a := ⟨a.motion⁻¹, fun x => -a.count (a.motion⁻¹ x)⟩
  mul_assoc a b c := ext' (mul_assoc _ _ _) (fun x =>
    (add_assoc (c.count x) (b.count (c.motion x)) (a.count (b.motion (c.motion x)))).symm)
  one_mul a := ext' (one_mul _) (fun _ => add_zero _)
  mul_one a := ext' (mul_one _) (fun _ => zero_add _)
  inv_mul_cancel a := ext' (inv_mul_cancel _) (fun x => by
    change a.count x + -a.count (a.motion⁻¹ (a.motion x)) = 0
    rw [IsometryEquiv.inv_apply_self, add_neg_cancel])

@[simp] theorem one_motion : (1 : Trace X).motion = 1 := rfl
@[simp] theorem one_count (x : X) : (1 : Trace X).count x=0 := rfl
@[simp] theorem mul_motion (a b : Trace X) : (a*b).motion=a.motion*b.motion := rfl
@[simp] theorem mul_count (a b : Trace X) (x : X) :
    (a*b).count x = b.count x + a.count (b.motion x) := rfl
@[simp] theorem inv_motion (a : Trace X) : a⁻¹.motion=a.motion⁻¹ := rfl
@[simp] theorem inv_count (a : Trace X) (x : X) :
    a⁻¹.count x = -a.count (a.motion⁻¹ x) := rfl

def forget : Trace X →* (X ≃ᵢ X) where
  toFun := Trace.motion
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Walking the comparison path from its actual preimage y, traversing W,
then retracing it, cannot introduce any net marked-edge traversals. -/
theorem conjugate (t w : Trace X) (x : X) (hw : w.motion x=x) :
    let y := t.motion⁻¹ x
    (t⁻¹*w*t).motion y = y ∧ (t⁻¹*w*t).count y = w.count x := by
  dsimp only
  simp [hw, IsometryEquiv.mul_apply]

theorem pow_motion_fixed (g : Trace X) (x : X) (h : g.motion x=x) (n : ℕ) :
    (g^n).motion x=x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pow_succ, IsometryEquiv.mul_apply,h] using ih

/-- At a fixed position, not just a formal vertex, every generator pass
uses the very same actual lifts. -/
theorem pow_count_fixed (g : Trace X) (x : X) (h : g.motion x=x) (n : ℕ) :
    (g^n).count x = (n:ℤ)*g.count x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_count, h, ih]; push_cast; ring

theorem zpow_count_fixed (g : Trace X) (x : X) (h : g.motion x=x) (a : ℤ) :
    (g^a).count x = a*g.count x := by
  cases a with
  | ofNat n =>
    change (g^(n:ℤ)).count x = (n:ℤ)*g.count x
    rw [zpow_natCast, pow_count_fixed g x h n]
  | negSucc n =>
    rw [zpow_negSucc, inv_count]
    have hp := pow_motion_fixed g x h (n+1)
    have hi := congrArg (fun z : X => (g^(n+1)).motion⁻¹ z) hp
    rw [IsometryEquiv.inv_apply_self] at hi
    rw [← hi, pow_count_fixed g x h (n+1)]
    rw [Int.negSucc_eq]
    push_cast
    ring

end Trace

variable {I : Type*} (f : I → X ≃ᵢ X)
/-- We query a *specific* physical edge (i,z); edges for different labels
remain different even if their isometry functions coincide. -/
def letter (i : I) (z : X) (j : I) : Trace X := by
  classical
  exact ⟨f j, fun x => if j=i ∧ x=z then 1 else 0⟩

def evaluate (i : I) (z : X) : FreeGroup I →* Trace X :=
  FreeGroup.lift (letter f i z)

theorem evaluate_generator (i : I) (z : X) (j : I) :
    evaluate f i z (FreeGroup.of j) = letter f i z j := FreeGroup.lift_apply_of

/-- By the group law a backtrack and, more generally, a change by free
word equality preserves both its end and its queried actual-edge count. -/
theorem evaluate_forget (i : I) (z : X) :
    Trace.forget.comp (evaluate f i z) = FreeGroup.lift f := by
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply, evaluate_generator, FreeGroup.lift_apply_of]
  rfl

#print axioms Trace.conjugate
#print axioms Trace.zpow_count_fixed
end RegularJordan.ActionEdges
