import audit.NamedReading
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Fin.Basic

/-! The canonical readings used by the finite solver preserve original named
sites and original intervals, even for a reversed cap. The site permutation
and the interval permutation are different in the reversal case. -/
namespace CurvedJ3.AuditNamedCaps
open AuditGap

private def rotPerm {n : Nat} [NeZero n] (k : Nat) : Equiv.Perm (Fin n) :=
  Equiv.addRight (⟨k%n,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n)

private theorem rot_val {n : Nat} [NeZero n] (k : Nat) (i : Fin n) :
    ((rotPerm k i) : Nat)=(i.val+k)%n := by
  change (i.val+k%n)%n=_
  exact Nat.add_mod_mod _ _ _

def sitePerm {n : Nat} [NeZero n] (rev : Bool) (k : Nat) : Equiv.Perm (Fin n) :=
  if rev then (rotPerm k).trans Fin.revPerm else rotPerm k

def intervalPerm {n : Nat} [NeZero n] (rev : Bool) (k : Nat) : Equiv.Perm (Fin n) :=
  if rev then (rotPerm 1).trans (sitePerm true k) else sitePerm false k

theorem site_val {n : Nat} [NeZero n] (rev : Bool) (k : Nat) (i : Fin n) :
    (sitePerm rev k i).val=oldSite n rev k i.val := by
  cases rev with
  | false => exact rot_val k i
  | true =>
    simp only [sitePerm,if_true,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev,rot_val,oldSite]
    omega

theorem interval_val {n : Nat} [NeZero n] (rev : Bool) (k : Nat) (i : Fin n) :
    (intervalPerm rev k i).val=oldInterval n rev k i.val := by
  cases rev with
  | false => exact site_val false k i
  | true =>
    simp [intervalPerm,site_val,rot_val,oldInterval,oldSite,Nat.mod_add_mod]

theorem site_read {α : Type*} (xs : List α) (rev : Bool) (k i : Nat) (hi : i<xs.length) :
    ((if rev then xs.reverse else xs).rotate k)[i]?=xs[oldSite xs.length rev k i]? := by
  cases rev with
  | false => exact List.getElem?_rotate hi
  | true =>
    have h : i<xs.reverse.length := by simpa using hi
    have e := List.getElem?_rotate (l:=xs.reverse) (n:=k) h
    rw [List.length_reverse,List.getElem?_reverse (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))] at e
    exact e

/-- Both chosen caps transport the whole actual matching via this single
bijection of *intervals*. The cap tag is preserved definitionally;
endpoint site reversal is recorded separately by `AuditGap.oldEndpoints`. -/
def bothIntervalPerm {m n : Nat} [NeZero m] [NeZero n] (rs rt : Bool) (s t : Nat) :
    Equiv.Perm (Fin m ⊕ Fin n) :=
  Equiv.sumCongr (intervalPerm rs s) (intervalPerm rt t)

theorem tip_somewhere {a q : List Nat} (tip : ∃ j∈a,j%2=1)
    (account : Accounts a q) (len : a.length=q.sum) :
    ∃ b ∈ readings a,b∈capWords q ∧ canonical b=true := by
  obtain ⟨j,hj,hb⟩ := tip
  have hi := List.idxOf_lt_length_of_mem hj
  let u:=a.rotate (a.idxOf j)
  have hu : u∈readings a := mem_readings.mpr (Or.inl ⟨_,rfl⟩)
  have start : tipStart u=true := by simp [tipStart,u,List.head?_rotate hi,List.getElem?_idxOf hj,hb]
  have p:=perm_of_reading hu
  obtain ⟨v,hv,w,c⟩:=choose_accounted_reading start (fun i => (p.count_eq i).symm.trans (account i)) (p.length_eq.symm.trans len)
  exact ⟨v,readings_trans hu hv,w,c⟩

#print axioms site_val
#print axioms interval_val
#print axioms site_read
#print axioms bothIntervalPerm
#print axioms tip_somewhere
end CurvedJ3.AuditNamedCaps
