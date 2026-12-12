import Init

/-!
A first-return criterion for a family of exterior starts. The state space
may be infinite. In Straight.lean local translations and reflections on
bounded carriers supply the step and packing lemmas.
-/
set_option autoImplicit false
namespace CurvedDudeney.Direct.ExteriorGap
variable {X J : Type}

def run (T : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => T (run T n x)

theorem runAdd (T : X → X) (m n : Nat) (x : X) :
    run T (m+n) x = run T m (run T n x) := by
  induction m with
  | zero => simp [run]
  | succ m ih => simp [Nat.succ_add,run,ih]

theorem cancel {T : X → X} (inj : ∀ x y, T x = T y → x = y)
    (n : Nat) (x y : X) (h : run T n x = run T n y) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (inj _ _ h)

def First (T : X → X) (terminal : X → Prop) (x : X) (n : Nat) : Prop :=
  0 < n ∧ terminal (run T n x) ∧ ∀ j, 0 < j → j < n → ¬ terminal (run T j x)

/-- In particular, the starts in E with first stop in B inject into B.
    The cardinality conclusion uses finiteness of B, not of X. -/
theorem firstInjective {T : X → X} {terminal : X → Prop}
    (inj : ∀ x y, T x = T y → x = y)
    {x y : X} (tx : terminal x) (ty : terminal y)
    {m n : Nat} (a : First T terminal x m) (b : First T terminal y n)
    (eq : run T m x = run T n y) : m=n ∧ x=y := by
  have hm := a.1
  have hn := b.1
  have le : m ≤ n := by
    apply Classical.byContradiction
    intro h
    have e : run T (m-n) x = y := by
      apply cancel inj n
      rw [← runAdd, show n + (m-n) = m by omega, eq]
    exact a.2.2 (m-n) (by omega) (by omega) (e.symm ▸ ty)
  have ge : n ≤ m := by
    apply Classical.byContradiction
    intro h
    have e : run T (n-m) y = x := by
      apply cancel inj m
      rw [← runAdd, show m + (n-m) = n by omega, eq]
    exact b.2.2 (n-m) (by omega) (by omega) (e.symm ▸ tx)
  have he : m=n := by omega
  subst n
  exact ⟨rfl,cancel inj m _ _ eq⟩

def imageAt (T : X → X) (start : J → X) (n : Nat) : J → X :=
  fun j => run T n (start j)

def Clear (T : X → X) (terminal : X → Prop) (start : J → X) (n : Nat) : Prop :=
  ∀ k, 0 < k → k ≤ n → ∀ j, ¬ terminal (imageAt T start k j)

/-- If each step uniformly stops or preserves a family of regular paths,
packing excludes an infinite sequence of disjoint images. Keep the shape
of the last image as well as the common first return time. -/
theorem gapReturns (T : X → X) (exterior terminal : X → Prop) (start : J → X)
    (wide : (J → X) → Prop)
    (inj : ∀ x y, T x = T y → x = y)
    (inside : ∀ x, exterior x → terminal x)
    (init : ∀ j, exterior (start j))
    (base : wide start)
    (step : ∀ n, Clear T terminal start n → wide (imageAt T start n) →
      wide (imageAt T start (n+1)) ∧
      ((∀ j, exterior (imageAt T start (n+1) j)) ∨
       (∀ j, ¬ terminal (imageAt T start (n+1) j))))
    (pack : ∀ f : Nat → J → X, (∀ n, wide (f n)) →
      ∃ m n, m<n ∧ ∃ a b, f m a = f n b) :
    ∃ n, wide (imageAt T start n) ∧ ∀ j, First T terminal (start j) n ∧ exterior (run T n (start j)) := by
  apply Classical.byContradiction
  intro h
  have all : ∀ n, Clear T terminal start n ∧ wide (imageAt T start n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_,base⟩
      intro k hk hk'
      omega
    | succ n ih =>
      obtain ⟨nextWide,hit | miss⟩ := step n ih.1 ih.2
      · apply False.elim
        apply h
        refine ⟨n+1, nextWide, fun j => ⟨⟨Nat.zero_lt_succ n,inside _ (hit j),?_⟩,hit j⟩⟩
        intro k hk hk'
        exact ih.1 k hk (by omega) j
      · refine ⟨?_,nextWide⟩
        intro k hk hk' j
        by_cases e : k=n+1
        · subst k
          exact miss j
        · exact ih.1 k hk (by omega) j
  obtain ⟨m,n,lt,a,b,eq⟩ := pack (imageAt T start) (fun n => (all n).2)
  have e : run T (n-m) (start b) = start a := by
    apply cancel inj m
    rw [← runAdd, show m + (n-m) = n by omega]
    exact eq.symm
  apply (all n).1 (n-m) (by omega) (by omega) b
  show terminal (run T (n-m) (start b))
  rw [e]
  exact inside _ (init a)

end CurvedDudeney.Direct.ExteriorGap
