import RegularJordan.MiddleSlots
import Mathlib.SetTheory.Cardinal.Finite

/-! The numbered surviving slots on one actual owner's circle have pairwise
disjoint *closed* carriers.  Consequently their common true-endpoint tests
in the lifted incidence graph cannot accidentally cancel across rectangles. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.MiddleSlots
open Set Schoenflies CurvedJ3.PolyReplace
variable {J E : Type*} {mid : J → Set Plane} {l r : J → Plane}
variable {ed : E → Set Plane} {s t : E → Plane}

def removed (mid : J → Set Plane) (ed : E → Set Plane) (e : E) := ∃ j,ed e=mid j
def Slot (mid : J → Set Plane) (ed : E → Set Plane) := {e : E // ¬ removed mid ed e}

theorem one_removed {x : Plane} (hx : x∈marks l r)
    (am : ∀ j,IsArcBetween (mid j) (l j) (r j))
    (apart : ∀ i j,i≠j → Disjoint (mid i) (mid j))
    (found : ∀ j,∃! i,ed i=mid j) : ∃! e,x∈ed e ∧ removed mid ed e := by
  obtain ⟨j,hj,uj⟩ := unique_middle_at am apart hx
  obtain ⟨i,hi,ui⟩ := found j
  refine ⟨i,⟨hi.symm ▸ hj,⟨j,hi⟩⟩,?_⟩
  rintro k ⟨hk,m,hm⟩
  have e := uj m (hm.le hk)
  exact ui k (hm.trans (congrArg mid e))

theorem one_slot {x : Plane} (two : ∃ i j,i≠j ∧ ∀ k,x∈ed k ↔ k=i ∨ k=j)
    (one : ∃! e,x∈ed e ∧ removed mid ed e) : ∃! a : Slot mid ed,x∈ed a.val := by
  obtain ⟨k,hk,uk⟩ := unique_survivor ed (removed mid ed) two one
  exact ⟨⟨k,hk.2⟩,hk.1,fun a ha => Subtype.ext (uk a.val ⟨ha,a.property⟩)⟩

theorem slot_closed_disjoint
    (separate : ∀ i k,i≠k → Disjoint (ed i \ {s i,t i}) (ed k))
    (ends : ∀ i,s i∈marks l r ∧ t i∈marks l r)
    (one : ∀ x∈marks l r, ∃! a : Slot mid ed,x∈ed a.val)
    (a b : Slot mid ed) (ne : a≠b) : Disjoint (ed a.val) (ed b.val) := by
  apply disjoint_left.mpr
  intro x ha hb
  by_cases hm : x∈marks l r
  · obtain ⟨k,_,uk⟩ := one x hm
    exact ne ((uk a ha).trans (uk b hb).symm)
  · apply disjoint_left.mp (separate a.val b.val (fun h => ne (Subtype.ext h))) _ hb
    refine ⟨ha,?_⟩
    rintro (h|h)
    · exact hm (h ▸ (ends a.val).1)
    · exact hm (h ▸ (ends a.val).2)

/-- For an uncut wing from its trimmed middle to the true endpoint, the
open part misses the middle-end marks.  If any interior point is not in
one of the removed arcs, the *entire closed wing*, including its true
endpoint, is in one surviving named rectangle. -/
theorem wing_in_slot {C W : Set Plane} {p q : Plane} (curve : IsJordanCurve C)
    (wing : IsArcBetween W p q) (wsub : W⊆C) (clear : Disjoint (W \ {p,q}) (marks l r))
    (free : ∃ x∈W \ {p,q},∀ j,x∉mid j)
    (ae : ∀ e,IsArcBetween (ed e) (s e) (t e)) (nd : ∀ e,s e≠t e)
    (sube : ∀ e,ed e⊆C) (cov : ∀ x∈C,∃ e,x∈ed e)
    (ends : ∀ e,s e∈marks l r ∧ t e∈marks l r) :
    ∃ a : Slot mid ed, W⊆ed a.val := by
  obtain ⟨x,hx,hfree⟩ := free
  obtain ⟨e,he⟩ := cov _ (wsub hx.1)
  have live : ¬removed mid ed e := by
    rintro ⟨j,eq⟩
    exact hfree j (eq ▸ he)
  have pair : ({s e,t e}:Set Plane) ⊆ marks l r := by
    rintro y (rfl|h)
    · exact (ends e).1
    · exact h ▸ (ends e).2
  have inside := absorb_retained_subarc curve (ae e) (nd e) (sube e)
    wing.isPreconnected_diff (sdiff_subset.trans wsub) (clear.mono_right pair) hx he
  exact ⟨⟨e,live⟩,(retained_closure_open wing) ▸ closure_minimal inside (ae e).isArc.isClosed⟩

/-- Naming an endpoint by its geometric point or by its physical interval
and its own left/right bit gives the same finite inventory. -/
theorem end_equiv {X K : Type*} {M : Set X} (p q : K → X) (neq : ∀ i,p i≠q i)
    (ends : ∀ i,p i∈M ∧ q i∈M) (one : ∀ x∈M, ∃! i,x=p i ∨ x=q i) :
    Nonempty ((K × Bool) ≃ M) := by
  let f : K × Bool → M := fun z => if z.2 then ⟨q z.1,(ends _).2⟩ else ⟨p z.1,(ends _).1⟩
  have incident (i : K) (b : Bool) : (f (i,b):X)=p i ∨ (f (i,b):X)=q i := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨k,_,uk⟩ := one (f (i,a)) (f (i,a)).property
    have z : i=j := (uk i (incident i a)).trans (uk j (h ▸ incident j b)).symm
    subst j
    have hh := congrArg Subtype.val h
    cases a <;> cases b
    · rfl
    · exact ((neq i) hh).elim
    · exact ((neq i) hh.symm).elim
    · rfl
  · rintro ⟨x,hx⟩
    obtain ⟨i,h,_⟩ := one x hx
    rcases h with h|h
    · exact ⟨(i,false),Subtype.ext h.symm⟩
    · exact ⟨(i,true),Subtype.ext h.symm⟩

#print axioms slot_closed_disjoint
#print axioms wing_in_slot
#print axioms end_equiv
end RegularJordan.MiddleSlots
