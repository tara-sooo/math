import CurvedJ3.ExteriorReturn

/-! # Extending an actual involution by the identity off an embedded state set. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Conjugacy
open Function Set
open scoped Classical
variable {A T : Type*} (e : A → T)

def lift (f : A → A) (t : T) : T :=
  if H : t ∈ range e then e (f H.choose) else t

theorem lift_at (hi : Injective e) (f : A → A) (x : A) : lift e f (e x) = e (f x) := by
  let H : e x ∈ range e := ⟨x,rfl⟩
  rw [lift,dif_pos H,hi H.choose_spec]

theorem lift_involutive (hi : Injective e) {f : A → A} (hf : Involutive f) :
    Involutive (lift e f) := by
  intro t
  by_cases H : t ∈ range e
  · obtain ⟨x,rfl⟩ := H
    rw [lift_at e hi,lift_at e hi,hf]
  · simp [lift,H]

theorem mem_image (hi : Injective e) (P : Set A) (x : A) : e x ∈ e '' P ↔ x ∈ P :=
  hi.mem_set_image

theorem iterates {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x)) (n : ℕ) (x : A) :
    g^[n] (e x) = e (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,hf]

theorem first_iff (hi : Injective e) {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x))
    {E B : Set A} {n : ℕ} {x y : A} :
    Reversal.First g (e '' E) (e '' B) n (e x) (e y) ↔ Reversal.First f E B n x y := by
  have hu (t : A) : e t ∈ (e '' E) ∪ (e '' B) ↔ t ∈ E ∪ B := by
    simp only [mem_union,mem_image e hi]
  simp only [Reversal.First,mem_image e hi,iterates e hf,hi.eq_iff,hu]

theorem exceptional_iff (hi : Injective e) {f : A → A} {g : T → T} (hf : ∀ x, g (e x) = e (f x))
    {E B : Set A} {x : A} :
    e x ∈ Return.exceptional g (e '' E) (e '' B) ↔ x ∈ Return.exceptional f E B := by
  simp only [Return.exceptional,mem_setOf_eq,mem_image e hi,iterates e hf]

#print axioms first_iff
end RegularPolygonJordan.Conjugacy
