import audit.PhysicalPairs
import CurvedJ3.GapPrimitives

/-! A step around a genuine disk is specified by one original band and
one of its two material sides. Send it to the two numerical occurrences
of that very band. Each incident real cap site can be the beginning or
the end of the re-read port; these are exactly the four allowed cases.
Works with the equivalence closure of actual steps, without an oriented
ribbon word or a separately postulated numerical disk path. -/
namespace CurvedJ3.AuditRim.Disk
open AuditGap GapMachine

def siteNumber {V W : Type*} {m n : Nat} (s : Fin m ≃ V) (t : Fin n ≃ W) :
    V⊕W ≃ Fin (m+n) := (Equiv.sumCongr s.symm t.symm).trans finSumFinEquiv

def nextBoth {m n : Nat} [NeZero m] [NeZero n] (i : Fin (m+n)) : Fin (m+n) :=
  finSumFinEquiv (Sum.map succC succC (finSumFinEquiv.symm i))

def endAt {B V W : Type*} (tag : B×Bool→Bool)
    (S : {z // tag z=false}→Bool→V) (T : {z // tag z=true}→Bool→W) (z : B×Bool) (b : Bool) : V⊕W :=
  (capSplit tag z).elim (fun p=>Sum.inl (S p b)) (fun p=>Sum.inr (T p b))

private theorem local_flags {E V : Type*} {m : Nat} [NeZero m] {ends : E→Sym2 V}
    (c : PhysicalCircle m ends) (site : E→Bool→V)
    (real : ∀ p, Sym2.mk (site p false) (site p true)=ends p) (p : E) :
    Sym2.mk (c.sites.symm (site p false)) (c.sites.symm (site p true)) =
      Sym2.mk (c.ports.symm p) (succC (c.ports.symm p)) := by
  have h := c.flags (c.ports.symm p)
  rw [c.ports.apply_symm_apply] at h
  simpa only [Sym2.map_mk,Equiv.symm_apply_apply] using
    congrArg (Sym2.map c.sites.symm) ((real p).trans h)

theorem physical_flags {B V W : Type*} {m n : Nat} [NeZero m] [NeZero n]
    (tag : B×Bool→Bool) {eS : {z // tag z=false}→Sym2 V} {eT : {z // tag z=true}→Sym2 W}
    (s : PhysicalCircle m eS) (t : PhysicalCircle n eT)
    (S : {z // tag z=false}→Bool→V) (T : {z // tag z=true}→Bool→W)
    (src : ∀ p,Sym2.mk (S p false) (S p true)=eS p)
    (dst : ∀ p,Sym2.mk (T p false) (T p true)=eT p) (z : B×Bool) :
    Sym2.mk (siteNumber s.sites t.sites (endAt tag S T z false))
      (siteNumber s.sites t.sites (endAt tag S T z true)) =
    Sym2.mk (number tag s.ports t.ports z) (nextBoth (number tag s.ports t.ports z)) := by
  cases h : tag z
  · have g:= congrArg (Sym2.map (Fin.castAdd n)) (local_flags s S src ⟨z,h⟩)
    simpa [siteNumber,number,endAt,capSplit,h,nextBoth] using g
  · have g:= congrArg (Sym2.map (Fin.natAdd m)) (local_flags t T dst ⟨z,h⟩)
    simpa [siteNumber,number,endAt,capSplit,h,nextBoth] using g

private theorem nx_at {k sh ys} (a b : List Nat) (i : Fin (a.length+b.length)) :
    nx (layout k sh ys a b) i.val =
      if i.val+1=a.length then 0 else if i.val+1=a.length+b.length then a.length else i.val+1 := by
  change (((List.range (a.length+b.length)).map _).toArray[i.val]?).getD 0=_
  rw [List.getElem?_toArray,List.getElem?_eq_getElem (by simp)]
  simp

theorem numbered_next {k sh ys} (a b : List Nat) [NeZero a.length] [NeZero b.length]
    (i : Fin (a.length+b.length)) : (nextBoth i).val=nx (layout k sh ys a b) i.val := by
  rw [nx_at]
  obtain ⟨q,rfl⟩ := finSumFinEquiv.surjective i
  rcases q with q|q
  · have shifted : nextBoth (m:=a.length) (n:=b.length) (finSumFinEquiv (Sum.inl q)) =
        finSumFinEquiv (Sum.inl (succC q)) := by unfold nextBoth; rw [Equiv.symm_apply_apply]; rfl
    rw [shifted]
    change (q.val+1)%a.length = if q.val+1=a.length then 0 else if q.val+1=a.length+b.length then a.length else q.val+1
    have pos : 0<b.length := Nat.pos_of_ne_zero (NeZero.ne _)
    by_cases h : q.val+1=a.length
    · simp [h]
    · have lt : q.val+1<a.length := by have := q.isLt; omega
      rw [Nat.mod_eq_of_lt lt,if_neg h,if_neg (by omega)]
  · have shifted : nextBoth (m:=a.length) (n:=b.length) (finSumFinEquiv (Sum.inr q)) =
        finSumFinEquiv (Sum.inr (succC q)) := by unfold nextBoth; rw [Equiv.symm_apply_apply]; rfl
    rw [shifted]
    change a.length+(q.val+1)%b.length =
      if a.length+q.val+1=a.length then 0 else if a.length+q.val+1=a.length+b.length then a.length else a.length+q.val+1
    have first : a.length+q.val+1≠a.length := by omega
    rw [if_neg first]
    by_cases h : q.val+1=b.length
    · have e : a.length+q.val+1=a.length+b.length := by omega
      simp [h,e]
    · have lt : q.val+1<b.length := by have := q.isLt; omega
      rw [Nat.mod_eq_of_lt lt,if_neg (by omega)]
      omega

#print axioms physical_flags
#print axioms numbered_next
end CurvedJ3.AuditRim.Disk
