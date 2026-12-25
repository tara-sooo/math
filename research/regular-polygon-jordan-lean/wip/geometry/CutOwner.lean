import RegularJordan.SurvivingSlots
import RegularJordan.PolyAnchoredCuts
import CurvedJ3.RealStarArms

/-! The finite physical trim of one cut owner, constructed from the
disjoint selected moderate closed subarcs of its genuine Jordan circle.
An uncut owner is intentionally handled separately as a whole cylinder. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.MiddleSlots
open Set CurvedDudeney
variable {J : Type*}

structure CutOwner (C : Set Plane) (mid : J → Set Plane) (l r : J → Plane) where
  count : ℕ
  edge : Fin count → Arc
  sub : ∀ i,(edge i).carrier⊆C
  cover : ∀ x∈C,∃ i,x∈(edge i).carrier
  sep : ∀ i k,i≠k → Disjoint (Beta.arcOpen (edge i)) (edge k).carrier
  trim : ∀ i,Disjoint (Beta.arcOpen (edge i)) (marks l r)
  ends : ∀ i,(edge i).start∈marks l r ∧ (edge i).finish∈marks l r
  recover : ∀ j, ∃! i,(edge i).carrier=mid j
  survivor : ∀ x∈marks l r, ∃! a : Slot mid (fun i => (edge i).carrier), x∈(edge a.val).carrier

theorem cut_owner [Finite J] [Nonempty J] {C : Set Plane} (curve : IsJordanCurve C)
    (mid : J → Set Plane) (l r : J → Plane)
    (am : ∀ j,Schoenflies.IsArcBetween (mid j) (l j) (r j))
    (nonzero : ∀ j,l j≠r j) (subm : ∀ j,mid j⊆C)
    (apart : ∀ i j,i≠j → Disjoint (mid i) (mid j)) :
    Nonempty (CutOwner C mid l r) := by
  classical
  let j₀ : J := Classical.arbitrary _
  have left (j : J) : l j∈marks l r := marks_spec.mpr ⟨j,Or.inl rfl⟩
  have right (j : J) : r j∈marks l r := marks_spec.mpr ⟨j,Or.inr rfl⟩
  obtain ⟨n,e,sub,cov,sep,trim,ends⟩ := CurvedJ3.PolyReplace.jordan_partition_with_ends
    curve (marks l r) (marks_finite l r) (l j₀) (r j₀) (subm _ (am _).left_mem)
      (subm _ (am _).right_mem) (nonzero _) (left _) (right _)
  let ed (i : Fin n) := (e i).carrier
  have found (j : J) : ∃! i,ed i=mid j :=
    middle_edge (Alpha.jordanCurve_iff_upstream.mp curve) am nonzero subm apart
      (fun i => Alpha.arc_upstream (e i)) (fun i => Alpha.arc_start_ne_finish (e i))
      sub cov sep trim ends j
  refine ⟨⟨n,e,sub,cov,sep,trim,ends,found,?_⟩⟩
  intro x hx
  obtain ⟨j,hj⟩ := marks_spec.mp hx
  have get (p q : Plane) (pp : x=p) (np : p≠q) (hc : p∈C) (hd : q∈C)
      (hm : q∈marks l r) : ∃ i k,i≠k ∧ ∀ a,x∈ed a ↔ a=i ∨ a=k := by
    subst x
    exact CurvedJ3.RealStar.two_at_jordan curve e sub cov sep trim hc hd np hx hm
  have two : ∃ i k,i≠k ∧ ∀ a,x∈ed a ↔ a=i ∨ a=k := by
    rcases hj with h|h
    · exact get _ _ h (nonzero j) (subm j (am j).left_mem) (subm j (am j).right_mem) (right j)
    · exact get _ _ h (nonzero j).symm (subm j (am j).right_mem) (subm j (am j).left_mem) (left j)
  exact one_slot two (one_removed hx am apart found)

theorem CutOwner.slots_disjoint {C : Set Plane} {mid : J → Set Plane} {l r : J → Plane}
    (a : CutOwner C mid l r) (i k : Slot mid (fun e => (a.edge e).carrier)) (h : i≠k) :
    Disjoint (a.edge i.val).carrier (a.edge k.val).carrier :=
  slot_closed_disjoint a.sep a.ends a.survivor i k h

#print axioms cut_owner
#print axioms CutOwner.slots_disjoint
end RegularJordan.MiddleSlots
