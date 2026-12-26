import audit.PhysicalDiskFlags
import CurvedJ3.GapLeafDisk

namespace CurvedJ3.AuditRim.Disk
open AuditGap GapMachine GapMasks GapLeafDisk Relation

def realStep {B G : Type*} (ends : B×Bool→Bool→G) (x y : G) : Prop :=
  ∃ b e,x=ends (b,false) e ∧ y=ends (b,true) e

private theorem legal {L : Layout} (p : Nat×Nat) {x y : Nat}
    (hx : x=p.1 ∨ x=nx L p.1) (hy : y=p.2 ∨ y=nx L p.2)
    (hcol : col L x=col L y) : allowed L p x y ∧ allowed L p y x := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [GapMasks.allowed,swapEdge] <;> tauto

/-- For a real site number, read the two incidences above the *same*
geometric band endpoints. Two visually equal labels on different
original bands are never treated as a match. -/
theorem walks_of_actual {B G : Type*} {N : Nat} (L : Layout) (size : L.k=N)
    (sites : G ≃ Fin N) (num : (B×Bool) ≃ Fin N)
    (ends : B×Bool→Bool→G) (bs : List B) (all : ∀ b,b∈bs)
    (flags : ∀ z,Sym2.mk (sites (ends z false)).val (sites (ends z true)).val =
      Sym2.mk (num z).val (nx L (num z).val))
    (color : G→Nat) (atSite : ∀ x,col L (sites x).val=color x)
    (matched : ∀ b e,color (ends (b,false) e)=color (ends (b,true) e))
    (disk : ∀ x y,color x=color y → L.neg[color x]?.getD false=false → EqvGen (realStep ends) x y)
    (totals : ∀ h,L.sizes[h]?.getD 0=(occurrences L h).length) : DiskWalks L (numberedPairs num bs) := by
  refine ⟨totals,?_⟩
  let PathN (x y : G) := ReflTransGen (fun i j=>∃ p∈numberedPairs num bs,allowed L p i j)
    (sites x).val (sites y).val
  have side (z : B×Bool) (e : Bool) :
      (sites (ends z e)).val=(num z).val ∨ (sites (ends z e)).val=nx L (num z).val := by
    rcases Sym2.eq_iff.mp (flags z) with ⟨a,b⟩|⟨a,b⟩ <;> cases e <;> tauto
  have step (x y) (edge : realStep ends x y) : PathN x y ∧ PathN y x := by
    obtain ⟨b,e,rfl,rfl⟩ := edge
    let p := ((num (b,false)).val,(num (b,true)).val)
    have member : p∈numberedPairs num bs := List.mem_map.mpr ⟨b,all b,rfl⟩
    have c : col L (sites (ends (b,false) e)).val=col L (sites (ends (b,true) e)).val := by
      rw [atSite,atSite]; exact matched b e
    obtain ⟨fwd,back⟩:=legal p (side (b,false) e) (side (b,true) e) c
    exact ⟨.single ⟨p,member,fwd⟩,.single ⟨p,member,back⟩⟩
  have lift (x y) (h : EqvGen (realStep ends) x y) : PathN x y ∧ PathN y x := by
    induction h with
    | rel x y e => exact step x y e
    | refl x => exact ⟨.refl,.refl⟩
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact ⟨h.1.trans g.1,g.2.trans h.2⟩
  intro i j hi hj hc hn
  let x := sites.symm ⟨i,size ▸ hi⟩
  let y := sites.symm ⟨j,size ▸ hj⟩
  have px : (sites x).val=i := congrArg Fin.val (sites.apply_symm_apply _)
  have py : (sites y).val=j := congrArg Fin.val (sites.apply_symm_apply _)
  have cx : color x=col L i := by rw [←atSite x,px]
  have cy : color y=col L j := by rw [←atSite y,py]
  have path := (lift x y (disk x y ((cx.trans hc).trans cy.symm) (cx.symm ▸ hn))).1
  rw [←px,←py]; exact path

#print axioms walks_of_actual
end CurvedJ3.AuditRim.Disk
