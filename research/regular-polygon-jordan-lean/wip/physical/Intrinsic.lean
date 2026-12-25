import CurvedJ3.PhysicalDynamics

/-! # Exact intrinsic cylinder-fiber identity
No curve parameter, chart orientation, or choice of isometric copy enters
fiber equality: forget the tag after pulling the second placement back by
that owner's *own* original motion. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Dynamics
open Set CurvedDudeney Function Reversal
open scoped Classical
variable {X Y : Set Plane} {D : Dissection X Y 3}

def intrinsic (d : System D) : State d → Fin 3 × Plane
  | ⟨(false,i,x),_⟩ => (i,x)
  | ⟨(true,i,x),_⟩ => (i,(D.motion i).symm x)

theorem intrinsic_congruence (d : System D) (u : State d) :
    intrinsic d (congruence d u) = intrinsic d u := by
  obtain ⟨⟨b,i,x⟩,h⟩ := u
  cases b <;> simp [intrinsic,congruence]

theorem intrinsic_same_tag (d : System D) (u v : State d) (ht : u.1.1 = v.1.1)
    (hf : intrinsic d u = intrinsic d v) : u = v := by
  obtain ⟨⟨b,i,x⟩,hx⟩ := u
  obtain ⟨⟨c,j,y⟩,hy⟩ := v
  change b = c at ht
  subst c
  cases b
  · change (i,x) = (j,y) at hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    rfl
  · change (i,(D.motion i).symm x) = (j,(D.motion j).symm y) at hf
    obtain ⟨rfl,he⟩ := Prod.mk.inj hf
    obtain rfl := (D.motion i).symm.injective he
    rfl

theorem fiber_iff (d : System D) (u v : State d) :
    intrinsic d u = intrinsic d v ↔ u = v ∨ congruence d u = v := by
  constructor
  · intro h
    by_cases ht : u.1.1 = v.1.1
    · exact Or.inl (intrinsic_same_tag d _ _ ht h)
    · apply Or.inr
      apply intrinsic_same_tag d _ _ _ ((intrinsic_congruence d u).trans h)
      obtain ⟨⟨b,i,x⟩,hx⟩ := u
      obtain ⟨⟨c,j,y⟩,hy⟩ := v
      cases b <;> cases c <;> first | rfl | exact (ht rfl).elim
  · rintro (rfl|rfl)
    · rfl
    · exact (intrinsic_congruence d u).symm

/-- Sharing a fiber forces the exact same direct visit or its exact reverse
with the first route's other endpoint. -/
theorem regular_fiber_identification (d : System D) {m n i j : ℕ} {x y p q : State d}
    (hx : First (F d) (exterior d) (singular d) m x y) (hp : First (F d) (exterior d) (singular d) n p q)
    (hi : i<m) (hj : j<n) (he : intrinsic d ((F d)^[i] x) = intrinsic d ((F d)^[j] p)) :
    (i=j ∧ x=p) ∨ (i+j+1=m ∧ y=p) := by
  rcases (fiber_iff d _ _).mp he with h|h
  · exact Or.inl (Return.same_regular_visit (injective_F d) hx hp hi hj h)
  · exact Or.inr (Return.reverse_regular_visit (congruence_involutive d) (seam_involutive d)
      (fun v hv => (fixed_iff_terminal d v).mpr (Or.inl hv))
      (fun v hv => (fixed_iff_terminal d v).mpr (Or.inr hv)) hx hp hi hj h)

#print axioms fiber_iff
#print axioms regular_fiber_identification
end RegularPolygonJordan.Dynamics
