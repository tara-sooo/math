import RegularJordan.Refinement

/-! Statement of CORE-J3: the pieces and the two actual covers use the existing
CurvedDudeney geometry. Vertex sets are regular by definition, not by a
dissection-dependent certificate. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open CurvedDudeney Set MeasureTheory

/-- Coordinates in the Euclidean (not max-norm) plane. -/
def coord (z : ℂ) : Plane := WithLp.toLp 2 ![z.re,z.im]

/-- Vertices, with center c and nonzero radius vector u. Their convex hull
ranges over all positions, directions and positive scales of the closed
regular n-gon. Reversing cyclic order describes the same host set. -/
def vertex (c u : ℂ) (n : ℕ) (j : Fin n) : Plane :=
  coord (c + u * (Complex.exp (((2 / (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)) ^ j.val)

def host (c u : ℂ) (n : ℕ) : Set Plane := convexHull ℝ (range (vertex c u n))

/-- The equality and positivity of areas are conditions on the *hosts only*. -/
def EqualPositiveArea (S T : Set Plane) : Prop :=
  0 < volume S ∧ volume S = volume T

/-- The target proposition; the four-piece assertion is not assumed as a
field of any geometric object. -/
def CORE_J3 : Prop :=
  ∀ (m n : ℕ) (c u d v : ℂ), 3 ≤ m → 3 ≤ n → m ≠ n → u ≠ 0 → v ≠ 0 →
    EqualPositiveArea (host c u m) (host d v n) →
    ∀ k : ℕ, JordanDissectsInto (host c u m) (host d v n) k → 4 ≤ k

theorem vertex_mem_host (c u : ℂ) (n : ℕ) (j : Fin n) : vertex c u n j ∈ host c u n :=
  subset_convexHull ℝ _ (mem_range_self j)

theorem host_nonempty (c u : ℂ) {n : ℕ} (hn : 0 < n) : (host c u n).Nonempty :=
  ⟨_, vertex_mem_host c u n ⟨0, hn⟩⟩

theorem host_convex (c u : ℂ) (n : ℕ) : Convex ℝ (host c u n) :=
  convex_convexHull ℝ _

theorem host_compact (c u : ℂ) (n : ℕ) : IsCompact (host c u n) :=
  (finite_range _).isCompact_convexHull ℝ

end RegularJordan
end

set_option autoImplicit false
noncomputable section
namespace RegularJordan
open Set CurvedDudeney

private def refineAtZero {α : Type*} {n : ℕ}
    (P : Fin (n+1) → α) (b c : α) : Fin (n+2) → α :=
  Fin.cons b (Fin.cons c (fun i : Fin n => P i.succ))

private theorem union_refineAtZero {n : ℕ} (P : Fin (n+1) → Set Plane)
    {B C : Set Plane} (h : B ∪ C = P 0) :
    (⋃ i, refineAtZero P B C i) = ⋃ i, P i := by
  change Set.iUnion (Fin.cons B (Fin.cons C (fun i : Fin n => P i.succ))) = _
  rw [Set.iUnion_cons, Set.iUnion_cons, ← union_assoc, h,
    iUnion_fin_add_one_eq_iUnion_succ P]
  rfl

private theorem disjointCons {n : ℕ} (P : Fin n → Set Plane) (B : Set Plane)
    (h : ∀ i, Disjoint (interior B) (interior (P i)))
    (ho : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Pairwise (fun i j => Disjoint (interior (Fin.cons (α := fun _ : Fin (n+1) => Set Plane) B P i)) (interior (Fin.cons (α := fun _ : Fin (n+1) => Set Plane) B P j))) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact h j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (h i).symm
    | succ j => exact ho (fun eq => hij (congrArg Fin.succ eq))

private theorem disjoint_refineAtZero {n : ℕ} (P : Fin (n+1) → Set Plane)
    {B C : Set Plane} (hu : B ∪ C = P 0) (h : Disjoint (interior B) (interior C))
    (ho : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    Pairwise (fun i j => Disjoint (interior (refineAtZero P B C i))
      (interior (refineAtZero P B C j))) := by
  have hb : B ⊆ P 0 := hu ▸ subset_union_left
  have hc : C ⊆ P 0 := hu ▸ subset_union_right
  have base (i : Fin n) : Disjoint (interior (P 0)) (interior (P i.succ)) :=
    ho (Fin.succ_ne_zero i).symm
  apply disjointCons
  · intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact (base j).mono_left (interior_mono hb)
  · apply disjointCons
    · exact fun j => (base j).mono_left (interior_mono hc)
    · exact fun i j hij => ho (fun he => hij (Fin.succ_inj.mp he))

/-- Split the first of the given pieces; both children use precisely the
parent's rigid motion. No regularity is imposed on the two hosts. -/
theorem increaseCount {S T : Set Plane} {n : ℕ}
    (d : JordanDissectsInto S T (n+1)) : JordanDissectsInto S T (n+2) := by
  obtain ⟨P, f, hj, hs, ht, hd, he⟩ := d
  obtain ⟨B, C, hB, hC, hu, hD⟩ := splitJordan (hj 0)
  let P' := refineAtZero P B C
  let f' := refineAtZero f (f 0) (f 0)
  let Q := fun i : Fin (n+1) => f i '' P i
  have hm : (fun i => f' i '' P' i) = refineAtZero Q (f 0 '' B) (f 0 '' C) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl
  have hv : f 0 '' B ∪ f 0 '' C = Q 0 := by rw [← image_union, hu]
  have hJ : ∀ i, IsJordanPiece (P' i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hB
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hC
      | succ i => exact hj i.succ
  have hDt : Disjoint (interior (f 0 '' B)) (interior (f 0 '' C)) := by
    let H := (f 0).toHomeomorph
    change Disjoint (interior (H '' B)) (interior (H '' C))
    rw [← H.image_interior, ← H.image_interior]
    exact (Set.disjoint_image_iff H.injective).mpr hD
  refine ⟨P', f', hJ, (union_refineAtZero P hu).trans hs, ?_,
    disjoint_refineAtZero P hu hD hd, ?_⟩
  · rw [hm, union_refineAtZero Q hv]
    exact ht
  · change Pairwise (fun i j => Disjoint (interior ((fun t => f' t '' P' t) i))
      (interior ((fun t => f' t '' P' t) j)))
    rw [hm]
    exact disjoint_refineAtZero Q hv hDt he

/-- No zero-piece exact cover of a nonempty source. -/
theorem noZero {S T : Set Plane} (hs : S.Nonempty) : ¬ JordanDissectsInto S T 0 := by
  rintro ⟨P, _, _, h, _⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨i, _⟩ := mem_iUnion.mp (h.ge hx)
  exact Fin.elim0 i

/-- For the actual Jordan dissection predicate, excluding three pieces is
equivalent to the four-piece lower bound, even for nonpolygonal hosts. -/
theorem four_iff_not_three {S T : Set Plane} (hs : S.Nonempty) :
    (∀ k, JordanDissectsInto S T k → 4 ≤ k) ↔ ¬ JordanDissectsInto S T 3 := by
  constructor
  · intro h d
    have := h 3 d
    omega
  · intro h k d
    by_contra! hk
    interval_cases k
    · exact noZero hs d
    · exact h (increaseCount (n := 1) (increaseCount (n := 0) d))
    · exact h (increaseCount (n := 1) d)
    · exact h d

#print axioms increaseCount
#print axioms four_iff_not_three
end RegularJordan
end

set_option autoImplicit false
noncomputable section
namespace RegularJordan
open Set CurvedDudeney

/-- Swap the two actual placements; each piece uses its own inverse isometry. -/
theorem reverse {S T : Set Plane} {k : ℕ} (h : JordanDissectsInto S T k) :
    JordanDissectsInto T S k := by
  obtain ⟨P, f, hj, hs, ht, hd, he⟩ := h
  have invs (i : Fin k) : (f i).symm '' (f i '' P i) = P i := by
    ext x
    simp
  refine ⟨fun i => f i '' P i, fun i => (f i).symm,
    fun i => Alpha.jordanPiece_image (f i).toHomeomorph (hj i), ht, ?_, he, ?_⟩
  · simpa only [invs] using hs
  · simpa only [invs] using hd

/-- The geometric target reduces exactly to ordered side counts and three
actual Jordan pieces, without auxiliary topological certificates. -/
theorem core_iff_ordered_three :
    CORE_J3 ↔ ∀ (m n : ℕ) (c u d v : ℂ), 3 ≤ m → m < n → u ≠ 0 → v ≠ 0 →
      EqualPositiveArea (host c u m) (host d v n) →
      ¬ JordanDissectsInto (host c u m) (host d v n) 3 := by
  constructor
  · intro H m n c u d v hm hmn hu hv harea
    apply (four_iff_not_three (host_nonempty c u (by omega : 0 < m))).mp
    exact H m n c u d v hm (by omega) (by omega) hu hv harea
  · intro H m n c u d v hm hn hne hu hv harea
    apply (four_iff_not_three (host_nonempty c u (by omega : 0 < m))).mpr
    intro D
    rcases lt_or_gt_of_ne hne with h | h
    · exact H m n c u d v hm h hu hv harea D
    · have ea : EqualPositiveArea (host d v n) (host c u m) :=
        ⟨harea.2 ▸ harea.1, harea.2.symm⟩
      exact H n m d v c u hn h hv hu ea (reverse D)

#print axioms reverse
#print axioms core_iff_ordered_three
end RegularJordan
end
