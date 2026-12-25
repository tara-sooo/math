import RegularJordan.IncidenceTree
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Closed walks in a tree-plus-one-edge labelled multigraph have one
actual gauge generator. The exponent is the signed traversal count of
that particular *numbered* non-tree edge. Distinct rectangle edges may
have identical owner labels. -/
set_option autoImplicit false
namespace RegularJordan.Incidence
variable {V E H : Type*} [Group H] {s t : E → V}

def Walk.eval (f : E → H) {v w : V} : Walk s t v w → H
  | .nil _ => 1
  | .forward e p => f e * p.eval f
  | .back e p => (f e)⁻¹ * p.eval f

def Walk.weight (f : E → ℤ) {v w : V} : Walk s t v w → ℤ
  | .nil _ => 0
  | .forward e p => f e + p.weight f
  | .back e p => -f e + p.weight f

/-- Transport between *different* horizontal slots, as well as loop
holonomy. The horizontal comparison fixes the tagged physical coordinate
in the evaluation and requires no legitimate same-level motion. -/
theorem Walk.eval_of_gauge (f : E → H) (F : V → H) (h : H) (q : E → ℤ)
    (hs : ∀ e, (F (t e))⁻¹ * f e * F (s e) = h^(q e))
    {a b : V} (p : Walk s t a b) :
    p.eval f = F b * h^(p.weight q) * (F a)⁻¹ := by
  have forward (e : E) : f e = F (t e)*h^(q e)*(F (s e))⁻¹ := by
    rw [← hs e]; group
  have backward (e : E) : (f e)⁻¹ = F (s e)*h^(-q e)*(F (t e))⁻¹ := by
    rw [forward e, zpow_neg]; group
  induction p with
  | nil => simp [Walk.eval, Walk.weight]
  | forward e p ih =>
    simp only [Walk.eval, Walk.weight, ih, zpow_add]
    rw [forward e]
    group
  | back e p ih =>
    simp only [Walk.eval, Walk.weight, ih, zpow_add]
    rw [backward e]
    group

/-- Given a selected predecessor at each nonroot, graph cardinality alone
supplies a common generator and the concrete unsigned edge used to count
the exponents. The zero weight records the tree-only case. -/
theorem gauge_rank_one [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {d : V → ℕ} {r : V} (P : (v : V) → v ≠ r → Parent s t d v)
    (sz : Fintype.card E ≤ Fintype.card V) (f : E → H) :
    ∃ (g : H) (w : E → ℤ), ((∀ e, w e=0) ∨ ∃ e₀, ∀ e, w e = if e=e₀ then 1 else 0) ∧
      ∀ (a b : V) (p : Walk s t a b), p.eval f =
        (frame P f b) * g^(p.weight w) * (frame P f a)⁻¹ := by
  classical
  let A := Finset.univ \ treeEdges P
  have size : A.card ≤ 1 := leftover_le_one P sz
  have tr (e : E) (he : e ∈ treeEdges P) :
      (frame P f (t e))⁻¹ * f e * frame P f (s e) = 1 := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp he
    exact parent_gauge P f v v.2
  by_cases h : A.Nonempty
  · obtain ⟨e₀,he₀⟩ := h
    let g := (frame P f (t e₀))⁻¹ * f e₀ * frame P f (s e₀)
    let q := fun e : E => if e=e₀ then (1:ℤ) else 0
    refine ⟨g,q,Or.inr ⟨e₀,fun _ => rfl⟩,fun a b p => p.eval_of_gauge f _ _ _ ?_⟩
    intro e
    by_cases eq : e=e₀
    · subst e; simp [g,q]
    · have he : e ∈ treeEdges P := by
        by_contra hn
        have ha : e ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
        exact eq (Finset.card_le_one.mp size e ha e₀ he₀)
      simp [q,eq,tr e he]
  · refine ⟨1,fun _ => 0,Or.inl (fun _ => rfl),fun a b p => p.eval_of_gauge f _ _ _ ?_⟩
    intro e
    have he : e ∈ treeEdges P := by
      by_contra hn
      exact h ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩
    simp [tr e he]

#print axioms gauge_rank_one
end RegularJordan.Incidence
