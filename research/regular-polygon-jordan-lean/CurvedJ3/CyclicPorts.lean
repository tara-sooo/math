import audit.Port46

/-!
# Two connected boundary-cycle counts used by the port verifier

These are universal theorems about actual cyclic words, not evaluations which
assume the cases in the tables. The boolean color can mean "gap belongs to a
mixed complement" on a rim, or "gap lies on the source cap" on one disk's
boundary circuit.
-/
namespace CurvedJ3.CyclicPorts

def walkCount (f : Bool → Bool → ℕ) (x : Bool) : List Bool → Bool → ℕ
  | [], z => f x z
  | y::ys, z => f x y + walkCount f y ys z

def tour (f : Bool → Bool → ℕ) : List Bool → ℕ
  | [] => 0
  | x::xs => walkCount f x xs x

def inside (x y : Bool) : ℕ := if x && y then 1 else 0
def exits (x y : Bool) : ℕ := if x && !y then 1 else 0
def enters (x y : Bool) : ℕ := if !x && y then 1 else 0
def crosses (x y : Bool) : ℕ := if x=y then 0 else 1

private theorem walk_flow (x : Bool) (xs : List Bool) (z : Bool) :
    walkCount exits x xs z + (if z then 1 else 0) =
      walkCount enters x xs z + (if x then 1 else 0) := by
  induction xs generalizing x with
  | nil => cases x <;> cases z <;> rfl
  | cons y ys ih =>
    have h := ih y
    cases x <;> cases y <;>
      simp only [walkCount,exits,enters,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,cond_false,cond_true,
        Bool.false_eq_true,if_false,if_true] at * <;> omega

private theorem walk_split (x : Bool) (xs : List Bool) (z : Bool) :
    walkCount crosses x xs z = walkCount exits x xs z + walkCount enters x xs z := by
  induction xs generalizing x with
  | nil => cases x <;> cases z <;> rfl
  | cons y ys ih =>
    have h := ih y
    cases x <;> cases y <;> simp [walkCount,crosses,exits,enters,h] <;> omega

private theorem walk_starts (x : Bool) (xs : List Bool) (z : Bool) :
    walkCount inside x xs z + walkCount exits x xs z = (x::xs).countP id := by
  induction xs generalizing x with
  | nil => cases x <;> cases z <;> rfl
  | cons y ys ih =>
    have h := ih y
    cases x <;> cases y <;> simp [walkCount,inside,exits,List.countP_cons] at h ⊢ <;> omega

private theorem walk_zero {x z : Bool} {xs : List Bool} (h : walkCount crosses x xs z = 0) :
    z=x ∧ ∀ y∈xs, y=x := by
  induction xs generalizing x with
  | nil =>
    cases x <;> cases z <;> simp_all [walkCount,crosses]
  | cons y ys ih =>
    have e : x=y := by
      by_contra hz
      simp [walkCount,crosses,hz] at h
    subst y
    have ho : walkCount crosses x ys z=0 := by simpa [walkCount,crosses] using h
    obtain ⟨ez,eh⟩ := ih ho
    exact ⟨ez,fun t ht => (List.mem_cons.mp ht).elim id (eh t)⟩

theorem exits_eq_enters (xs : List Bool) : tour exits xs = tour enters xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have := walk_flow x xs x
    change walkCount exits x xs x = walkCount enters x xs x
    omega

theorem crosses_eq_twice_exits (xs : List Bool) : tour crosses xs = 2 * tour exits xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h := walk_split x xs x
    have e := walk_flow x xs x
    change walkCount crosses x xs x = 2 * walkCount exits x xs x
    omega

theorem two_crossings_of_both (xs : List Bool) (ht : true∈xs) (hf : false∈xs) :
    2 ≤ tour crosses xs := by
  have hn : tour crosses xs≠0 := by
    intro hz
    cases xs with
    | nil => simp at ht
    | cons x ys =>
      have h := (walk_zero (x:=x) (xs:=ys) (z:=x) hz).2
      cases x with
      | false => have hy : true∈ys := by simpa using ht
                 exact Bool.noConfusion (h true hy)
      | true => have hy : false∈ys := by simpa using hf
                exact Bool.noConfusion (h false hy)
  have heq := crosses_eq_twice_exits xs
  omega

private theorem trueCount_of_noFalse (xs : List Bool) (hf : false∉xs) :
    xs.countP id=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (by simp_all)
    cases x <;> simp_all [List.countP_cons]

private theorem trueCount_of_noTrue (xs : List Bool) (hf : true∉xs) :
    xs.countP id=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (by simp_all)
    cases x <;> simp_all [List.countP_cons]

/-- Number of intervals with two marked endpoints in one cyclic rim is at most
marked gap count, and strictly smaller when the marked set is nonempty proper. -/
theorem both_endpoints_bound (xs : List Bool) :
    tour inside xs ≤ AuditPort.capBound (xs.countP id) xs.length := by
  have hcount : tour inside xs + tour exits xs = xs.countP id := by
    cases xs with
    | nil => rfl
    | cons x ys => exact walk_starts x ys x
  unfold AuditPort.capBound
  split_ifs with h
  · by_cases ht : true∈xs
    · have hf : false∈xs := by
        by_contra hh
        have hlen := trueCount_of_noFalse xs hh
        omega
      have hit := two_crossings_of_both xs ht hf
      have flow := crosses_eq_twice_exits xs
      omega
    · have hzero := trueCount_of_noTrue xs ht
      omega
  · omega

end CurvedJ3.CyclicPorts
