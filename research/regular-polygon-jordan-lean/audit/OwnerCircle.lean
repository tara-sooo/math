import CurvedJ3.CapCover
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! A single common material suffices in the zero-cross case. The slots in
this lemma may be the *actual* numbered parts chosen by the physical model:
only their closed disjoint carriers and their exact residual cover are used.
There is no new cyclic ordering or identification of two noncanonical choices. -/
namespace CurvedJ3.AuditOwnerCircle
open Set

theorem common_owner (A B : Finset (Fin 3))
    (hA : (Finset.univ \ A).card≤1) (hB : (Finset.univ \ B).card≤1) :
    ∃ i∈A,i∈B := by
  classical
  by_contra hn
  have h : A⊆Finset.univ \ B := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hb => hn ⟨i,hi,hb⟩⟩
  have hh := Finset.card_le_card h
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin] at hA
  omega

/-- Every slot is supplied with its own identifier. The two bands found
below have actual marked endpoints in that very same slot. -/
theorem same_slot_two_tags {X J Z : Type*} [TopologicalSpace X] [Finite J] [Finite Z]
    {C : Set X} (mid : J→Set X) (l r : J→X) (slot : Z→Set X)
    (conn : IsPreconnected C) (closedMid : ∀ j,IsClosed (mid j))
    (mark : ∀ j,l j∈mid j) (sub : ∀ j,mid j⊆C)
    (apart : ∀ j k,j≠k → Disjoint (mid j) (mid k))
    (slotClosed : ∀ j,IsClosed (slot j)) (slotsApart : ∀ j k,j≠k → Disjoint (slot j) (slot k))
    (cover : (⋃ z,slot z) = C \ ⋃ j,mid j \ {l j,r j})
    (tag : J→Bool) (one : ∃ j,tag j=false) (two : ∃ j,tag j=true) :
    ∃ z : Z, ∃ j k : J, tag j=false ∧ tag k=true ∧
      (slot z ∩ mid j).Nonempty ∧ (slot z ∩ mid k).Nonempty ∧
      (l j∈slot z ∨ r j∈slot z) ∧ (l k∈slot z ∨ r k∈slot z) := by
  classical
  let belt (b : Bool) : Set X := ⋃ j : {j // tag j=b},mid j.1
  have closed (b : Bool) : IsClosed (belt b) :=
    isClosed_iUnion_of_finite (fun j : {j // tag j=b} => closedMid j.1)
  have has (b : Bool) (h : ∃ j,tag j=b) : (C∩belt b).Nonempty := by
    obtain ⟨j,hj⟩ := h
    exact ⟨l j,sub j (mark j),mem_iUnion.mpr ⟨⟨j,hj⟩,mark j⟩⟩
  have dis : Disjoint (belt false) (belt true) := by
    apply disjoint_left.mpr
    intro x x₀ x₁
    obtain ⟨u,hu⟩ := mem_iUnion.mp x₀
    obtain ⟨v,hv⟩ := mem_iUnion.mp x₁
    have ne : u.val≠v.val := by intro e; have h:=u.property; rw [e,v.property] at h; contradiction
    exact disjoint_left.mp (apart u.val v.val ne) hu hv
  have cov : C ⊆ (belt false∪belt true) ∪ ⋃ i,slot i := by
    intro x hx
    by_cases m : x∈⋃ j,mid j
    · obtain ⟨j,hm⟩:=mem_iUnion.mp m
      cases tj : tag j
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨j,tj⟩,hm⟩))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j,tj⟩,hm⟩))
    · apply Or.inr
      rw [cover]
      exact ⟨hx,fun hc => by obtain ⟨j,hj⟩:=mem_iUnion.mp hc; exact m (mem_iUnion.mpr ⟨j,hj.1⟩)⟩
  obtain ⟨z,⟨x,xs,xb⟩,⟨y,ys,yb⟩⟩:=CapCover.bridge_of_closed_cover conn (closed false) (closed true)
    (has false one) (has true two) dis slotClosed cov
    (fun i j neq p hp => False.elim (disjoint_left.mp (slotsApart i j neq) hp.1 hp.2))
  obtain ⟨j,hj⟩:=mem_iUnion.mp xb
  obtain ⟨k,hk⟩:=mem_iUnion.mp yb
  have flag {w : X} {i : J} (sz : w∈slot z) (mi : w∈mid i) : l i∈slot z ∨ r i∈slot z := by
    have hr : w∈C \ ⋃ j,mid j \ {l j,r j} := cover ▸ mem_iUnion.mpr ⟨z,sz⟩
    have e : w∈({l i,r i}:Set X) := by
      by_contra no
      exact hr.2 (mem_iUnion.mpr ⟨i,mi,no⟩)
    exact e.elim (fun eq=>Or.inl (eq ▸ sz)) (fun eq=>Or.inr (eq ▸ sz))
  exact ⟨z,j.val,k.val,j.property,k.property,⟨x,xs,hj⟩,⟨y,ys,hk⟩,flag xs hj,flag ys hk⟩

#print axioms common_owner
#print axioms same_slot_two_tags
end CurvedJ3.AuditOwnerCircle
