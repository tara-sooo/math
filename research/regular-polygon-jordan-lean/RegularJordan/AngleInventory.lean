import RegularJordan.ModuloAngles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The weak-angle ledger from a finite enumeration of *individual*
corners and oriented edges. No real-valued total turn is introduced
for a nonsmooth owner arc. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.AngleInventory
open Set Finset Module ModuloAngles
open scoped Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V=2)] (o : Orientation ℝ V (Fin 2))

/-- Named physical events. An internal vertex contributes its cyclic star,
a rim vertex its open fan of owner sectors, an internal edge two opposite
traversals, and an exterior straight edge a single zero-bend traversal. -/
abbrev Event {I R : Type*} (d : I → ℕ) (t : R → ℕ) (E F : Type*) :=
  ((i : I) × Fin (d i+2)) ⊕ (((j : R) × Fin (t j+1)) ⊕ ((E × Bool) ⊕ F))

def reading {I R E F : Type*} (d : I → ℕ) (t : R → ℕ) (a : I → ℕ → V)
    (b : R → ℕ → V) (x y : E → V) (z : F → V) :
    Event d t E F → Real.Angle
  | .inl ⟨i,k⟩ => o.oangle (-(a i k.val)) (a i (k.val+1))
  | .inr (.inl ⟨j,k⟩) => o.oangle (-(b j k.val)) (b j (k.val+1))
  | .inr (.inr (.inl (e,side))) =>
      if side then o.oangle (x e) (-(y e)) else o.oangle (y e) (-(x e))
  | .inr (.inr (.inr e)) => o.oangle (z e) (z e)

theorem sum_reading {I R E F : Type*} [Fintype I] [Fintype R] [Fintype E] [Fintype F]
    (d : I → ℕ) (t : R → ℕ) (a : I → ℕ → V) (b : R → ℕ → V)
    (x y : E → V) (z : F → V) (tip : R → Bool) (delta : Real.Angle)
    (ai : ∀ i k,a i k≠0) (bi : ∀ j k,b j k≠0)
    (closed : ∀ i,a i (d i+2)=a i 0)
    (host : ∀ j,o.oangle (-(b j 0)) (b j (t j+1)) = if tip j then delta else 0) :
    (∑ i,reading o d t a b x y z i) =
      ((∑ i,d i)+(∑ j,t j)) • (π:Real.Angle) +
      (univ.filter (fun j => tip j)).card • delta := by
  have inner (i : I) : (∑ k : Fin (d i+2),
      o.oangle (-(a i k.val)) (a i (k.val+1))) = d i • (π : Real.Angle) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => o.oangle (-(a i k)) (a i (k+1))) (d i+2)]
    exact internalStar o (a i) (ai i) (d i) (closed i)
  have rim (j : R) : (∑ k : Fin (t j+1),
      o.oangle (-(b j k.val)) (b j (k.val+1))) =
      (if tip j then delta else 0)+t j • (π:Real.Angle) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => o.oangle (-(b j k)) (b j (k+1))) (t j+1),rimStar o _ (bi j),host]
  have pair (e : E) : (∑ k : Bool, if k then o.oangle (x e) (-(y e))
      else o.oangle (y e) (-(x e)))=0 := by
    rw [Fintype.sum_bool]
    exact edgeCancel o (x e) (y e)
  have tips : (∑ j, if tip j then delta else 0) = (univ.filter (fun j => tip j)).card • delta := by
    rw [← Finset.sum_filter]; simp
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,reading,
    inner,rim,pair,o.oangle_self,sum_const_zero,add_zero,sum_add_distrib,
    sum_nsmul_assoc,tips,add_nsmul]
  abel

/-- A relabelling of every transition in the horizontal owner slots by
its exact physical corner/edge occurrence. The individual readings,
not an equality of their pre-summed turns, are compared. -/
theorem from_slots {J K : Type*} [Fintype J] [Fintype K] (n : J → ℕ)
    (r : J → ℕ → V) (nonzero : ∀ j p,r j p≠0)
    (bij : ((j : J) × Fin (n j)) ≃ K) (physical : K → Real.Angle)
    (match_event : ∀ j (p : Fin (n j)),
      o.oangle (r j p.val) (r j (p.val+1)) = physical (bij ⟨j,p⟩)) :
    (∑ k,physical k) = ∑ j,o.oangle (r j 0) (r j (n j)) := by
  rw [← Equiv.sum_comp bij physical,Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  simp only [← match_event]
  rw [Fin.sum_univ_eq_sum_range (fun k => o.oangle (r j k) (r j (k+1))) (n j)]
  exact walk o (r j) (nonzero j) (n j)

/-- Reflection is physical: its linear part and the positive orientation
of the two traversals both reverse. Uncut surviving circles contribute
zero by equal first and last directions. -/
theorem matched_slots {J : Type*} [Fintype J] (s t u v : J → V)
    (transport : ∀ j, ∃ f : V ≃ₗᵢ[ℝ] V,
      ((Orientation.map (Fin 2) f.toLinearEquiv o=o) ∧ u j=f (s j) ∧ v j=f (t j)) ∨
      ((Orientation.map (Fin 2) f.toLinearEquiv o= -o) ∧ u j= -(f (t j)) ∧ v j= -(f (s j)))) :
    (∑ j,o.oangle (s j) (t j))=∑ j,o.oangle (u j) (v j) := by
  apply sum_congr rfl
  intro j _
  obtain ⟨f,⟨hof,hx,hy⟩ | ⟨hof,hx,hy⟩⟩ := transport j
  · rw [hx,hy]
    exact ((transported o f _ _).1 hof).symm
  · rw [hx,hy]
    exact ((transported o f _ _).2 hof).symm

theorem as_fraction (p r m : ℕ) :
    p • (π : Real.Angle) + r • ((2/(m:ℝ)*π : ℝ):Real.Angle) =
      ((((p:ℝ)+2*r/m)*π:ℝ):Real.Angle) := by
  rw [← Real.Angle.coe_nsmul,← Real.Angle.coe_nsmul,← Real.Angle.coe_add]
  congr 1
  simp only [nsmul_eq_mul]
  ring

#print axioms sum_reading
#print axioms from_slots
#print axioms matched_slots
end RegularJordan.AngleInventory
