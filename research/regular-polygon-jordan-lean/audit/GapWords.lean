import audit.GapChecker

/-! A count-based interpretation of the enumerator. An actual cap supplies
only its true symbol counts and an arbitrary choice of true initial tip;
the search order is not an assumption on the physical data. -/
namespace CurvedJ3.AuditGap

def classQuota : List Nat → Nat → Nat
  | [],_ => 0
  | x::_,0 => x
  | _::xs,i+1 => classQuota xs i

def consume : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,0 => (x-1)::xs
  | x::xs,i+1 => x::consume xs i

private theorem consume_get (xs : List Nat) (i j : Nat) :
  classQuota (consume xs i) j =
    (if i=j then classQuota xs j - 1 else classQuota xs j) := by
  induction xs generalizing i j with
  | nil => simp [classQuota,consume]
  | cons x xs ih =>
    cases i <;> cases j <;> simp [consume,classQuota,ih]

private theorem can_pick (xs : List Nat) (i : Nat) (hi : 0 < classQuota xs i) :
    (i,consume xs i) ∈ picks xs := by
  induction xs generalizing i with
  | nil => simp [classQuota] at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have hx : x ≠ 0 := by simpa [classQuota] using Nat.ne_of_gt hi
      simp [picks,consume,hx]
    | succ i =>
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨(i,consume xs i),ih i hi,rfl⟩

def Accounts (xs q : List Nat) := ∀ j, xs.count j = classQuota q j

private theorem account_head {i : Nat} {xs q : List Nat}
    (ha : Accounts (i::xs) q) : 0 < classQuota q i := by
  rw [←ha i]
  simp

private theorem account_tail {i : Nat} {xs q : List Nat}
    (ha : Accounts (i::xs) q) : Accounts xs (consume q i) := by
  intro j
  rw [consume_get]
  have hj := ha j
  by_cases h : i=j
  · subst j
    simp at hj
    simp [← hj]
  · simp [h] at hj ⊢
    exact hj

theorem word_mem {xs q : List Nat} (ha : Accounts xs q) :
    xs ∈ words xs.length q := by
  induction xs generalizing q with
  | nil => simp [words]
  | cons i is ih =>
    apply List.mem_flatMap.mpr
    refine ⟨(i,consume q i),can_pick q i (account_head ha),?_⟩
    exact List.mem_map.mpr ⟨is,ih (account_tail ha),rfl⟩

theorem capWord_mem {i : Nat} {xs q : List Nat}
    (hTip : i%2=1) (ha : Accounts (i::xs) q) (hl : (i::xs).length=q.sum) :
    i::xs ∈ capWords q := by
  apply List.mem_flatMap.mpr
  refine ⟨(i,consume q i),can_pick q i (account_head ha),?_⟩
  simp only [hTip,if_true]
  apply List.mem_map.mpr
  refine ⟨xs,?_,rfl⟩
  have hw := word_mem (account_tail ha)
  have he : q.sum-1=xs.length := by simp at hl; omega
  simpa [he] using hw

#print axioms capWord_mem
end CurvedJ3.AuditGap
