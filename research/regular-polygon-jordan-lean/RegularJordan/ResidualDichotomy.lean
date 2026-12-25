import RegularJordan.GaugeWalk
import RegularJordan.RankOneBoundary
import Mathlib.GroupTheory.OrderOfElement

/-! Rank-zero/rank-one residual component, without classification of
surfaces. The dichotomy uses the same unmarked holonomy for every query
of an actual edge. In particular its conclusion cannot accidentally pick
a different finite/infinite branch for each queried endpoint. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
open ActionEdges Finset Function
variable {V E I B : Type*} {s t : E → V}

def Walk.hits [DecidableEq E] (e₀ : E) {v w : V} : Walk s t v w → ℤ
  | .nil _ => 0
  | .forward e p => (if e=e₀ then 1 else 0)+p.hits e₀
  | .back e p => (if e=e₀ then 1 else 0)+p.hits e₀

theorem Walk.hits_minus_weight [DecidableEq E] (e₀ : E) {v w : V} (p : Walk s t v w) :
    Even (p.hits e₀ - p.weight (fun e => if e=e₀ then 1 else 0)) := by
  induction p with
  | nil => simp [Walk.hits,Walk.weight]
  | forward e p ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k,?_⟩
    simp only [Walk.hits,Walk.weight]
    omega
  | back e p ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+(if e=e₀ then 1 else 0),?_⟩
    simp only [Walk.hits,Walk.weight]
    omega

theorem Walk.weight_zero {v w : V} (p : Walk s t v w) : p.weight (fun _ => 0)=0 := by
  induction p <;> simp_all [Walk.weight]

/-- Purely finite, global-per-component result. Input walks are *actual*
boundaries read on the numbered rectangle graph; the loop closure is at
each walk's own coordinate. The hypotheses on numbers of walks, graph
edges and endpoint usages are not conclusions of this statement. -/
theorem finite_or_zero_actual
    [Fintype V] [Fintype E] [Fintype B] [DecidableEq E]
    (root : V) (conn : ∀ v, Nonempty (Walk s t root v))
    (size : Fintype.card E ≤ Fintype.card V)
    (owner : E → I) (motion : I → ℂ ≃ᵢ ℂ)
    (slot : B → V) (W : (j : B) → Walk s t (slot j) (slot j)) (x : B → ℂ)
    (closed : ∀ j, (FreeGroup.lift motion ((W j).eval (fun e => FreeGroup.of (owner e)))) (x j)=x j)
    (twice : ∀ e, Even (∑ j,(W j).hits e)) :
    (∀ (u v : V) (z : ℂ), (Set.range (fun p : Walk s t u v =>
      (FreeGroup.lift motion (p.eval (fun e => FreeGroup.of (owner e)))) z)).Finite) ∨
    (∀ i : I, ∀ z : ℂ, Even (∑ j,
        (evaluate motion i z ((W j).eval (fun e => FreeGroup.of (owner e)))).count (x j))) := by
  classical
  let label := fun e => FreeGroup.of (owner e)
  let M := FreeGroup.lift motion
  let P := fun v hv => Classical.choice (exists_parent (conn v) hv)
  let F := frame P label
  obtain ⟨g,q,kind,form⟩ := gauge_rank_one P size label
  change ∀ u v (p : Walk s t u v), p.eval label = F v*g^(p.weight q)*(F u)⁻¹ at form
  by_cases finite : IsOfFinOrder (M g)
  · left
    have hfin : (Subgroup.zpowers (M g) : Set (ℂ ≃ᵢ ℂ)).Finite := by
      apply ((Finset.range (orderOf (M g))).image (fun n : ℕ => (M g)^n)).finite_toSet.subset
      exact fun _ hh => finite.mem_zpowers_iff_mem_range_orderOf.mp hh
    intro u v z
    apply (hfin.image (fun h : ℂ ≃ᵢ ℂ => (M (F v)*h*(M (F u))⁻¹) z)).subset
    rintro _ ⟨p,rfl⟩
    refine ⟨(M g)^(p.weight q),⟨p.weight q,rfl⟩,?_⟩
    change _ = M (p.eval label) z
    rw [form, map_mul,map_mul,map_zpow,map_inv]
  · right
    have inf : ∀ n : ℕ, 0<n → ∃ z : ℂ, (M g : ℂ → ℂ)^[n] z ≠ z := by
      intro n hn
      by_contra! bad
      apply finite
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
      ext z
      exact (Holonomy.pow_act _ _ _).trans (bad z)
    have ev : Even (∑ j,(W j).weight q) := by
      rcases kind with h|⟨e,h⟩
      · rw [funext h]
        simp [Walk.weight_zero]
      · rw [funext h]
        have dif : Even ((∑ j,(W j).hits e)-
            (∑ j,(W j).weight (fun k => if k=e then 1 else 0))) := by
          rw [← sum_sub_distrib]
          choose k hk using fun j => (W j).hits_minus_weight e
          exact ⟨∑ j,k j,by simp only [hk,sum_add_distrib]⟩
        obtain ⟨u,hu⟩ := twice e
        obtain ⟨v,hv⟩ := dif
        exact ⟨u-v,by omega⟩
    intro i z
    let A := evaluate motion i z
    have hfun (w : FreeGroup I) : (A w).motion=M w :=
      DFunLike.congr_fun (evaluate_forget motion i z) w
    apply RankOne.zero_mod_two (A g) (by simpa only [hfun] using inf)
      (fun j => A ((W j).eval label)) (fun j => A (F (slot j))) x
      (fun j => (W j).weight q) (fun j => (hfun _ ▸ closed j)) _ ev
    intro j
    rw [form, map_mul,map_mul,map_zpow,map_inv]
    group

#print axioms finite_or_zero_actual
end RegularJordan.Incidence
