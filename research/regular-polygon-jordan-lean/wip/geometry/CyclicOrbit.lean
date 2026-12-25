import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Enumerate a chosen orientation of a physical boundary circuit exactly
once, by its own least period (not by the order of the full permutation,
which would repeat short circuits and destroy the parity argument). -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.CyclicOrbit
open Function Set Equiv
variable {A : Type*} [Finite A]

theorem pos (σ : Perm A) (x : A) : 0<minimalPeriod (⇑σ) x :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

def index (σ : Perm A) (x : A) :
    Fin (minimalPeriod (⇑σ) x) ≃ {y : A // σ.SameCycle x y} := by
  let f (j : Fin (minimalPeriod (⇑σ) x)) : {y : A // σ.SameCycle x y} :=
    ⟨(⇑σ)^[j.val] x,⟨(j.val:ℤ),by rw [zpow_natCast,σ.iterate_eq_pow]⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f:=σ) (x:=x) i.isLt j.isLt (congrArg Subtype.val h))
  · rintro ⟨y,hy⟩
    obtain ⟨n,hn⟩ := hy.exists_nat_pow_eq
    refine ⟨⟨n % minimalPeriod (⇑σ) x,Nat.mod_lt _ (pos σ x)⟩,Subtype.ext ?_⟩
    change (⇑σ)^[n % minimalPeriod (⇑σ) x] x=y
    rw [iterate_mod_minimalPeriod_eq,σ.iterate_eq_pow,hn]

theorem index_val (σ : Perm A) (x : A) (j : Fin (minimalPeriod (⇑σ) x)) :
    (index σ x j).val=(⇑σ)^[j.val] x := rfl

#print axioms index
end RegularJordan.CyclicOrbit
