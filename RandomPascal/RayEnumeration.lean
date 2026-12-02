import RandomPascal.RayEnumerationCore

namespace RandomPascal

private theorem fold_preserves {α : Type*} (l : List α)
    (f : Std.HashSet V4 → α → Std.HashSet V4)
    (hf : ∀ s i r, r ∈ s → r ∈ f s i)
    (s : Std.HashSet V4) (r : V4) (hr : r ∈ s) :
    r ∈ l.foldl f s := by
  induction l generalizing s with
  | nil => exact hr
  | cons i is ih => exact ih (f s i) (hf s i r hr)

private theorem fold_visits {α : Type*} (l : List α)
    (f : Std.HashSet V4 → α → Std.HashSet V4)
    (hf : ∀ s i r, r ∈ s → r ∈ f s i)
    (s : Std.HashSet V4) (r : V4) (i : α)
    (hi : i ∈ l) (h : ∀ t, r ∈ f t i) :
    r ∈ l.foldl f s := by
  induction l generalizing s with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact fold_preserves js f hf _ r (h s)
    · exact ih (f s j) hm

theorem addRay_preserves (s : Std.HashSet V4) (v r : V4)
    (hr : r ∈ s) : r ∈ addRay s v := by
  unfold addRay
  split
  · exact Std.HashSet.mem_insert.mpr (Or.inr hr)
  · exact hr

theorem addRay_contains (s : Std.HashSet V4) (v : V4)
    (h : isRay v = true) : normalize v ∈ addRay s v := by
  simp [addRay,h,Std.HashSet.mem_insert]

theorem thirdLoop_preserves (ps : Array V4) (i j : Nat)
    (s : Std.HashSet V4) (r : V4) (hr : r ∈ s) :
    r ∈ thirdLoop ps i j s :=
  fold_preserves _ _ (fun s k r hr => addRay_preserves s _ r hr) s r hr

theorem secondLoop_preserves (ps : Array V4) (i : Nat)
    (s : Std.HashSet V4) (r : V4) (hr : r ∈ s) :
    r ∈ secondLoop ps i s :=
  fold_preserves _ _ (fun s j r hr => thirdLoop_preserves ps i j s r hr) s r hr

private theorem rangeFrom_mem (a b n : Nat) (ha : a ≤ b) (hb : b < n) :
    b ∈ List.range' a (n-a) := by
  apply List.mem_range'.mpr
  refine ⟨b-a, by omega, ?_⟩
  simp
  omega

/-- Every eligible ordered triple contributes its normalized ray. -/
theorem raysCertified_contains (ps : Array V4) (i j k : Nat)
    (hij : i < j) (hjk : j < k) (hk : k < ps.size)
    (h : isRay (cross ps[i]! ps[j]! ps[k]!) = true) :
    normalize (cross ps[i]! ps[j]! ps[k]!) ∈ raysCertified ps := by
  let v := cross ps[i]! ps[j]! ps[k]!
  let r := normalize v
  have ht (s : Std.HashSet V4) : r ∈ thirdLoop ps i j s := by
    unfold thirdLoop
    apply fold_visits _ _ (fun s k r hr => addRay_preserves s _ r hr) s r k
    · exact rangeFrom_mem _ _ _ (by omega) hk
    · intro t
      exact addRay_contains t v h
  have hs (s : Std.HashSet V4) : r ∈ secondLoop ps i s := by
    unfold secondLoop
    apply fold_visits _ _ (fun s j r hr => thirdLoop_preserves ps i j s r hr) s r j
    · exact rangeFrom_mem _ _ _ (by omega) (by omega)
    · exact ht
  apply Std.HashSet.mem_toArray.mpr
  unfold raySet
  exact fold_visits _ _ (fun s i r hr => secondLoop_preserves ps i s r hr)
    {} r i (List.mem_range.mpr (by omega)) hs

end RandomPascal
