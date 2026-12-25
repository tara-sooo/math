import Mathlib.Algebra.Order.BigOperators.Group.List
namespace CurvedJ3.AuditGap
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]

private theorem mass_nonneg' {ι : Type*} (len : ι→G) (ys : List ι)
    (h : ∀ i∈ys,0≤len i) : 0≤(ys.map len).sum := by
  induction ys with
  | nil => simp
  | cons i ys ih =>
    exact add_nonneg (h _ (by simp)) (ih (fun j hj => h _ (by simp [hj])))

private theorem mem_mass' {ι : Type*} (len : ι→G) (ys : List ι)
    (h : ∀ i∈ys,0≤len i) {i : ι} (hi : i∈ys) : len i≤(ys.map len).sum := by
  induction ys with
  | nil => contradiction
  | cons x xs ih =>
    have tail := fun j (hj : j∈xs) => h j (by simp [hj])
    have hx := h x (by simp)
    rcases List.mem_cons.mp hi with rfl|hi
    · exact le_add_of_nonneg_right (mass_nonneg' _ _ tail)
    · exact (ih tail hi).trans (le_add_of_nonneg_left hx)

/-- Does not require Nodup: two *distinct* named intervals suffice. -/
theorem pair_le_mass {ι : Type*} (len : ι→G) (ys : List ι)
    (h : ∀ i∈ys,0≤len i) {i j : ι} (hi : i∈ys) (hj : j∈ys) (ne : i≠j) :
    len i+len j ≤ (ys.map len).sum := by
  induction ys with
  | nil => contradiction
  | cons x xs ih =>
    have tail := fun k (hk : k∈xs) => h k (by simp [hk])
    have hx := h x (by simp)
    change len i + len j ≤ len x + (xs.map len).sum
    rcases List.mem_cons.mp hi with ei|it <;> rcases List.mem_cons.mp hj with ej|jt
    · exact (ne (ei.trans ej.symm)).elim
    · rw [ei]
      exact add_le_add (le_refl (len x)) (mem_mass' len xs tail jt)
    · rw [ej,add_comm (len i) (len x)]
      exact add_le_add (le_refl (len x)) (mem_mass' len xs tail it)
    · exact (ih tail it jt).trans (le_add_of_nonneg_left hx)


#print axioms pair_le_mass
end CurvedJ3.AuditGap
