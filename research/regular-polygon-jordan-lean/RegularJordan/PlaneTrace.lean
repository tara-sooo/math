import RegularJordan.PhysicalTrace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Rank-one parity applies directly to the actual Euclidean plane of the
Jordan dissection. The complex-plane proof is transported by an honest
isometric equivalence, including for reflected labels and inverse steps. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.Incidence
open Set
variable {V E I B X : Type*} [MetricSpace X] {s t : E → V}

def conjugateBy (e : X ≃ᵢ ℂ) (f : X ≃ᵢ X) : ℂ ≃ᵢ ℂ := (e.symm.trans f).trans e

theorem place_equiv (e : X ≃ᵢ ℂ) (label : E → I) (f : I → X ≃ᵢ X) (x : X)
    {u v : V} (p : Walk s t u v) :
    p.place label (fun i => conjugateBy e (f i)) (e x)=e (p.place label f x) := by
  induction p with
  | nil => rfl
  | forward d p ih =>
    change e ((f (label d)) (e.symm (p.place label (fun i => conjugateBy e (f i)) (e x)))) =
      e ((f (label d)) (p.place label f x))
    rw [ih,IsometryEquiv.symm_apply_apply]
  | back d p ih =>
    change e ((f (label d)).symm (e.symm (p.place label (fun i => conjugateBy e (f i)) (e x)))) =
      e ((f (label d)).symm (p.place label f x))
    rw [ih,IsometryEquiv.symm_apply_apply]

theorem uses_equiv [DecidableEq I] [DecidableEq X] (e : X ≃ᵢ ℂ) (label : E → I)
    (f : I → X ≃ᵢ X) (i : I) (z x : X) {u v : V} (p : Walk s t u v) :
    p.uses label (fun i => conjugateBy e (f i)) i (e z) (e x)=p.uses label f i z x := by
  induction p with
  | nil => rfl
  | forward d p ih =>
    simp only [Walk.uses,place_equiv,e.injective.eq_iff,ih]
  | back d p ih =>
    simp only [Walk.uses,place_equiv,ih]
    change (if label d=i ∧ e ((f (label d)).symm (e.symm (e _)))=e z then 1 else 0)+_ = _
    rw [IsometryEquiv.symm_apply_apply]
    simp only [e.injective.eq_iff]
    rfl

theorem finite_or_even_on_plane [Fintype V] [Fintype E] [Fintype B]
    [DecidableEq E] [DecidableEq I] [DecidableEq X] (e : X ≃ᵢ ℂ)
    (root : V) (conn : ∀ v, Nonempty (Walk s t root v)) (size : Fintype.card E ≤ Fintype.card V)
    (label : E → I) (f : I → X ≃ᵢ X)
    (slot : B → V) (W : (j : B) → Walk s t (slot j) (slot j)) (x : B → X)
    (closed : ∀ j,(W j).place label f (x j)=x j) (twice : ∀ d, Even (∑ j,(W j).hits d)) :
    (∀ (u v : V) (z : X),(range (fun p : Walk s t u v => p.place label f z)).Finite) ∨
    (∀ i : I,∀ z : X, Even (∑ j,(W j).uses label f i z (x j))) := by
  obtain hf|hf := finite_or_even_fibers root conn size label (fun i => conjugateBy e (f i))
    slot W (e ∘ x) (fun j => (place_equiv e label f (x j) (W j)).trans (congrArg e (closed j))) twice
  · left
    intro u v z
    refine ((hf u v (e z)).preimage e.injective.injOn).subset ?_
    rintro y ⟨p,rfl⟩
    exact ⟨p,place_equiv e label f z p⟩
  · right
    intro i z
    simpa only [Function.comp_apply,uses_equiv] using hf i (e z)

abbrev euclideanToComplex : EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv

#print axioms finite_or_even_on_plane
end RegularJordan.Incidence
