import audit.NamedDihedral
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-! Re-read the *same* physical rim, not the checker's opaque row labels.
The inverse map on ports retains the original band identity and therefore
its actual length. A reversed source site has its old incoming port. -/
namespace CurvedJ3.AuditRim
open AuditGap AuditNamedCaps

def succC {n : Nat} [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

private theorem oldSite_mod (n : Nat) (r : Bool) (k j : Nat) :
    oldSite n r k (j%n)=oldSite n r k j := by
  simp [oldSite,Nat.mod_add_mod]

/-- Both flags of the reindexed actual port; this is stronger than
rotating or reversing the list of colors. -/
theorem unoriented_flags {n : Nat} [NeZero n] (r : Bool) (k : Nat) (i : Fin n) :
    Sym2.mk (intervalPerm r k i) (succC (intervalPerm r k i)) =
    Sym2.mk (sitePerm r k i) (sitePerm r k (succC i)) := by
  have he := oldEndpoints n (Nat.pos_of_ne_zero (NeZero.ne n)) r k i.val
  have hs : (sitePerm r k (succC i)).val=oldSite n r k (i.val+1) := by
    rw [site_val]; exact oldSite_mod _ _ _ _
  cases r
  · obtain ⟨left,right⟩ := he
    have l : intervalPerm false k i=sitePerm false k i := Fin.ext ((interval_val _ _ _).trans
        (left.trans (site_val _ _ _).symm))
    have q : succC (intervalPerm false k i)=sitePerm false k (succC i) := by
      apply Fin.ext
      change ((intervalPerm false k i).val+1)%n=_
      rw [interval_val,right,hs]
    rw [q,l]
  · obtain ⟨left,right⟩ := he
    have l : intervalPerm true k i=sitePerm true k (succC i) :=
      Fin.ext ((interval_val _ _ _).trans (left.trans hs.symm))
    have q : succC (intervalPerm true k i)=sitePerm true k i := by
      apply Fin.ext
      change ((intervalPerm true k i).val+1)%n=_
      rw [interval_val,right,site_val]
    rw [q,l]; exact Sym2.eq_swap

structure PhysicalCircle {V E : Type*} (n : Nat) [NeZero n] (ends : E → Sym2 V) where
  sites : Fin n ≃ V
  ports : Fin n ≃ E
  flags : ∀ i, ends (ports i) = Sym2.mk (sites i) (sites (succC i))

namespace PhysicalCircle
variable {V E : Type*} {n : Nat} [NeZero n] {ends : E→Sym2 V}

def read (c : PhysicalCircle n ends) (r : Bool) (k : Nat) : PhysicalCircle n ends where
  sites := (sitePerm r k).trans c.sites
  ports := (intervalPerm r k).trans c.ports
  flags i := by
    change ends (c.ports (intervalPerm r k i))=_
    rw [c.flags]
    exact congrArg (Sym2.map c.sites) (unoriented_flags r k i)

def word (c : PhysicalCircle n ends) (f : V→Nat) : List Nat :=
  List.ofFn (fun i => f (c.sites i))

theorem read_word (c : PhysicalCircle n ends) (r : Bool) (k : Nat) (f : V→Nat) :
    (c.read r k).word f=(if r then (c.word f).reverse else c.word f).rotate k := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<n
  · have ih : i<(c.word f).length := by simpa [word] using hi
    rw [site_read _ _ _ _ ih]
    have hj : oldSite n r k i<n := site_val r k (⟨i,hi⟩ : Fin n) ▸ (sitePerm r k (⟨i,hi⟩ : Fin n)).isLt
    simp only [word,List.length_ofFn]
    rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem?_eq_getElem (by simpa using hj)]
    simp only [List.getElem_ofFn,Option.some.injEq]
    change f (c.sites (sitePerm r k ⟨i,hi⟩))=f (c.sites _)
    exact congrArg (fun j=>f (c.sites j)) (Fin.ext (site_val _ _ _))
  · have h₁ : ((c.read r k).word f).length≤i := by simp [word]; omega
    have h₂ : ((if r then (c.word f).reverse else c.word f).rotate k).length≤i := by
      cases r <;> simp [word] <;> omega
    rw [List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]

/-- Reversal and rotation preserve the finite multiset of lengths on
*every previously specified physical side*, by the same port bijection. -/
theorem read_side_sum (c : PhysicalCircle n ends) (r : Bool) (k : Nat)
    (len : E→ℝ) (onSide : E→Prop) [DecidablePred onSide] :
    (∑ i : Fin n, if onSide ((c.read r k).ports i) then len ((c.read r k).ports i) else 0) =
    ∑ i : Fin n, if onSide (c.ports i) then len (c.ports i) else 0 :=
  Equiv.sum_comp (intervalPerm r k) (fun i : Fin n => if onSide (c.ports i) then len (c.ports i) else 0)

end PhysicalCircle
#print axioms unoriented_flags
#print axioms PhysicalCircle.read
#print axioms PhysicalCircle.read_word
#print axioms PhysicalCircle.read_side_sum
end CurvedJ3.AuditRim
