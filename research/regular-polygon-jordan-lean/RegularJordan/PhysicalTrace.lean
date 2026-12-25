import RegularJordan.ResidualDichotomy

/-! Evaluate the numbered rectangle walks directly on actual coordinates.
The parity branch now counts *unsigned geometric traversals of a specified
fiber*. A backward step queries its source-level preimage, not its target
point. This explicitly distinguishes equal motions with different owners. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
open ActionEdges
variable {V E I B X : Type*} [PseudoEMetricSpace X] {s t : E → V}

def Walk.place (owner : E → I) (f : I → X ≃ᵢ X) (x : X) {a b : V} :
    Walk s t a b → X
  | .nil _ => x
  | .forward e p => f (owner e) (p.place owner f x)
  | .back e p => (f (owner e))⁻¹ (p.place owner f x)

def Walk.uses [DecidableEq I] [DecidableEq X]
    (owner : E → I) (f : I → X ≃ᵢ X) (i : I) (z x : X) {a b : V} :
    Walk s t a b → ℤ
  | .nil _ => 0
  | .forward e p => (if owner e=i ∧ p.place owner f x=z then 1 else 0) + p.uses owner f i z x
  | .back e p => (if owner e=i ∧ (f (owner e))⁻¹ (p.place owner f x)=z then 1 else 0) +
      p.uses owner f i z x

theorem Walk.place_eq (owner : E → I) (f : I → X ≃ᵢ X) (x : X) {a b : V}
    (p : Walk s t a b) :
    p.place owner f x = (FreeGroup.lift f (p.eval (fun e => FreeGroup.of (owner e)))) x := by
  induction p with
  | nil => simp [Walk.place,Walk.eval]
  | forward e p ih =>
    simp only [Walk.place, Walk.eval,map_mul,FreeGroup.lift_apply_of, IsometryEquiv.mul_apply,ih]
  | back e p ih =>
    simp only [Walk.place, Walk.eval,map_mul,map_inv,FreeGroup.lift_apply_of,
      IsometryEquiv.mul_apply,ih]

theorem Walk.uses_minus_query [DecidableEq I] [DecidableEq X]
    (owner : E → I) (f : I → X ≃ᵢ X) (i : I) (z x : X) {a b : V}
    (p : Walk s t a b) :
    Even (p.uses owner f i z x -
      (evaluate f i z (p.eval (fun e => FreeGroup.of (owner e)))).count x) := by
  have M (w : FreeGroup I) : (evaluate f i z w).motion=FreeGroup.lift f w :=
    DFunLike.congr_fun (evaluate_forget f i z) w
  induction p with
  | nil => simp [Walk.uses,Walk.eval]
  | forward e p ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k,?_⟩
    simp only [Walk.uses,Walk.eval,map_mul,Trace.mul_count,evaluate_generator,M,
      ← Walk.place_eq,letter]
    omega
  | back e p ih =>
    obtain ⟨k,h⟩ := ih
    let hit : ℤ := if owner e=i ∧ (f (owner e))⁻¹ (p.place owner f x)=z then 1 else 0
    refine ⟨k+hit,?_⟩
    simp only [Walk.uses,Walk.eval,map_mul,map_inv,Trace.mul_count,Trace.inv_count,
      evaluate_generator,M,← Walk.place_eq,letter,hit]
    by_cases he : owner e=i ∧ (f (owner e))⁻¹ (p.place owner f x)=z <;>
      simp only [he,↓reduceIte] <;> omega

/-- Single connected residual graph, no word or formal parity in the
statement. Actual boundary walks close at the given true endpoints.
The first alternative bounds even *all* walks between any two slots;
this includes the physically admissible subset. -/
theorem finite_or_even_fibers [Fintype V] [Fintype E] [Fintype B]
    [DecidableEq E] [DecidableEq I]
    (root : V) (conn : ∀ v, Nonempty (Walk s t root v))
    (size : Fintype.card E ≤ Fintype.card V)
    (owner : E → I) (motion : I → ℂ ≃ᵢ ℂ)
    (slot : B → V) (W : (j : B) → Walk s t (slot j) (slot j)) (x : B → ℂ)
    (closed : ∀ j,(W j).place owner motion (x j)=x j)
    (twice : ∀ e, Even (∑ j,(W j).hits e)) :
    (∀ (u v : V) (z : ℂ), (Set.range (fun p : Walk s t u v => p.place owner motion z)).Finite) ∨
    (∀ i : I, ∀ z : ℂ, Even (∑ j,(W j).uses owner motion i z (x j))) := by
  obtain h|h := finite_or_zero_actual root conn size owner motion slot W x
    (fun j => ((W j).place_eq owner motion (x j)).symm.trans (closed j)) twice
  · left
    simpa only [Walk.place_eq] using h
  · right
    intro i z
    choose k hk using fun j => (W j).uses_minus_query owner motion i z (x j)
    have hd : (∑ j,(W j).uses owner motion i z (x j)) -
        (∑ j,(evaluate motion i z ((W j).eval (fun e => FreeGroup.of (owner e)))).count (x j))
        = (∑ j,k j)+(∑ j,k j) := by
      simp only [← Finset.sum_sub_distrib,hk,Finset.sum_add_distrib]
    obtain ⟨a,ha⟩ := h i z
    exact ⟨(∑ j,k j)+a,by omega⟩

#print axioms finite_or_even_fibers
end RegularJordan.Incidence
