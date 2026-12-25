import RegularJordan.GaugeWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Restrict a finite physical multigraph to its genuine connected
components, and compute their ranks, including loops and parallel
edges. There is no externally supplied partition into components. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
open Finset
variable {V E : Type*} {s t : E → V}

def Walk.append {a b : V} (p : Walk s t a b) {c : V} : Walk s t b c → Walk s t a c
  | .nil _ => p
  | .forward e q => .forward e (p.append q)
  | .back e q => .back e (p.append q)

def Walk.rev {a b : V} (p : Walk s t a b) : Walk s t b a := by
  induction p with
  | nil => exact .nil _
  | forward e p ih => exact (Walk.back e (.nil _) : Walk s t (t e) (s e)).append ih
  | back e p ih => exact (Walk.forward e (.nil _) : Walk s t (s e) (t e)).append ih

def connSetoid (s t : E → V) : Setoid V where
  r a b := Nonempty (Walk s t a b)
  iseqv := ⟨fun a => ⟨.nil a⟩,fun ⟨p⟩ => ⟨p.rev⟩,fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩
abbrev Comp (s t : E → V) := Quotient (connSetoid s t)
def cls (s t : E → V) (v : V) : Comp s t := Quotient.mk _ v
theorem cls_eq {a b : V} : cls s t a=cls s t b ↔ Nonempty (Walk s t a b) :=
  ⟨fun h => @Quotient.exact _ (connSetoid s t) _ _ h,fun h => @Quotient.sound _ (connSetoid s t) _ _ h⟩
theorem cls_end (e : E) : cls s t (s e)=cls s t (t e) :=
  cls_eq.mpr ⟨Walk.forward e (.nil _)⟩
abbrev CV (c : Comp s t) := {v : V // cls s t v=c}
abbrev CE (c : Comp s t) := {e : E // cls s t (s e)=c}
def localS (c : Comp s t) (e : CE c) : CV c := ⟨s e,e.2⟩
def localT (c : Comp s t) (e : CE c) : CV c := ⟨t e,(@cls_end V E s t e.val).symm.trans e.2⟩

theorem Walk.same {a b : V} (p : Walk s t a b) : cls s t a=cls s t b := cls_eq.mpr ⟨p⟩

def Walk.localize {a b : V} (p : Walk s t a b) (c : Comp s t) (ha : cls s t a=c) :
    Walk (localS c) (localT c) ⟨a,ha⟩ ⟨b,p.same.symm.trans ha⟩ := by
  induction p with
  | nil => exact .nil _
  | forward e p ih =>
    let e' : CE c := ⟨e,p.same.symm.trans ha⟩
    exact .forward e' ih
  | back e p ih =>
    let e' : CE c := ⟨e,(@cls_end V E s t e).trans (p.same.symm.trans ha)⟩
    exact .back e' ih

theorem local_connected (c : Comp s t) (a b : CV c) :
    Nonempty (Walk (localS c) (localT c) a b) := by
  obtain ⟨p⟩ := cls_eq.mp (a.2.trans b.2.symm)
  exact ⟨p.localize c a.2⟩

def representative (c : Comp s t) : CV c := ⟨c.out,Quotient.out_eq c⟩

theorem connected_card [Fintype V] [Fintype E] (r : V)
    (h : ∀ v,Nonempty (Walk s t r v)) : Fintype.card V ≤ Fintype.card E+1 := by
  classical
  let P := fun v hv => Classical.choice (exists_parent (h v) hv)
  have hh := Fintype.card_le_of_injective _ (parent_injective P)
  have hn : Fintype.card {v : V // v≠r}=Fintype.card V-1 := by simp [Fintype.card_subtype_compl]
  omega

def localRank [Finite V] [Finite E] (c : Comp s t) : ℕ :=
  Nat.card (CE c)+1-Nat.card (CV c)

theorem local_euler [Finite V] [Finite E] (c : Comp s t) :
    (Nat.card (CV c):ℤ) - Nat.card (CE c)=1-localRank c := by
  classical
  letI := Fintype.ofFinite (CV c)
  letI := Fintype.ofFinite (CE c)
  have h := connected_card (representative c) (local_connected c _)
  unfold localRank
  simp only [Nat.card_eq_fintype_card]
  omega

theorem sum_card_fiber {A Q : Type*} [Finite A] [Fintype Q] (f : A → Q) :
    (∑ q : Q,(Nat.card {a : A // f a=q}:ℤ)) = Nat.card A := by
  classical
  have e := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Nat.card_sigma] at e
  have z := congrArg (fun n : ℕ => (n:ℤ)) e
  simpa only [Nat.cast_sum] using z

/-- The old formula χ_H = component count − sum of cycle ranks holds
for the actual horizontal components induced by named physical edges. -/
theorem horizontal_euler [Finite V] [Finite E] [Fintype (Comp s t)] :
    (Nat.card V:ℤ) - Nat.card E = Nat.card (Comp s t) -
      ∑ c : Comp s t,(localRank c:ℤ) := by
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => local_euler (c : Comp s t))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h
  change (∑ c : Comp s t,(Nat.card {v : V // cls s t v=c}:ℤ)) -
    (∑ c : Comp s t,(Nat.card {e : E // cls s t (s e)=c}:ℤ)) = _ at h
  rw [sum_card_fiber (cls s t),sum_card_fiber (fun e => cls s t (s e))] at h
  simpa [Nat.card_eq_fintype_card] using h

#print axioms local_connected
#print axioms horizontal_euler
end RegularJordan.Incidence
