import CurvedDudeney.Zeta.EnumerationFree.Terminal
import Mathlib.Data.List.Nodup

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta
open EnumerationFree
open scoped Classical BigOperators

section SideBalance
variable (A : ActualFiniteInstance)

/-- The side-indexed set of actual interval occurrences, with no
quotient of parallel edges or multiplicity. -/
def sideIntervals (U : Finset (Fin 7)) : Finset (Fin (2*A.exterior.m)) :=
  Finset.univ.filter (fun i => A.exterior.side i∈U)

theorem sideIntervals_length (U : Finset (Fin 7)) :
    (∑ i ∈ sideIntervals A U, A.exterior.length i) =
      ∑ r ∈ U, sideDemand r := by
  classical
  unfold sideIntervals
  rw [Finset.sum_filter]
  calc
    _ = ∑ r ∈ U, vertexWeight A.exterior.side A.exterior.length r := by
      rw [sum_vertexWeight]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : A.exterior.side i ∈ U <;> simp [hi]
    _ = ∑ r ∈ U, sideDemand r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← A.exterior.sideSum r]
      unfold vertexWeight
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : A.exterior.side i = r <;> simp [hi]

theorem mate_image_sideIntervals (U V : Finset (Fin 7))
    (h : ∀ i, A.exterior.side i∈U ↔ A.exterior.side (A.exterior.mate i)∈V) :
    (sideIntervals A U).image A.exterior.mate=sideIntervals A V := by
  classical
  ext i
  simp only [Finset.mem_image,sideIntervals,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (h j).mp hj
  · intro hi
    refine ⟨A.exterior.mate i,?_,A.exterior.mate_involutive i⟩
    apply (h (A.exterior.mate i)).mpr
    rw [A.exterior.mate_involutive]
    exact hi

/-- General bipartite length balance across two sets of sides.
The hypothesis says the actual matching interchanges their occurrences. -/
theorem side_bipartite_balance (U V : Finset (Fin 7))
    (h : ∀ i, A.exterior.side i∈U ↔ A.exterior.side (A.exterior.mate i)∈V) :
    (∑ r ∈ U, sideDemand r) = ∑ r ∈ V, sideDemand r := by
  rw [← sideIntervals_length A U,← sideIntervals_length A V,
    ← mate_image_sideIntervals A U V h]
  rw [Finset.sum_image (fun i _ j _ he => A.exterior.mate_involutive.injective he)]
  apply Finset.sum_congr rfl
  intro i _
  exact (A.exterior.mateLength i).symm

def sourceSideCount (U : Finset (Fin 7)) : ℕ :=
  (U.filter (fun r => r.val<3)).card

def targetSideCount (U : Finset (Fin 7)) : ℕ :=
  (U.filter (fun r => ¬ r.val<3)).card

theorem sideDemand_sum (U : Finset (Fin 7)) :
    (∑ r ∈ U, sideDemand r) =
      2*(sourceSideCount U : ℝ)+equalAreaSide*(targetSideCount U : ℝ) := by
  classical
  have he (r : Fin 7) : sideDemand r =
      (if r.val<3 then (2 : ℝ) else 0)+(if ¬ r.val<3 then equalAreaSide else 0) := by
    by_cases h : r.val<3 <;> simp [sideDemand,h]
  simp_rw [he,Finset.sum_add_distrib,← Finset.sum_filter]
  simp [sourceSideCount,targetSideCount,mul_comm]

/-- Irrational row demands force equality of both type inventories
in the parts of a bipartite component, even for parallel edges. -/
theorem side_bipartite_type_balance (U V : Finset (Fin 7))
    (h : ∀ i, A.exterior.side i∈U ↔ A.exterior.side (A.exterior.mate i)∈V) :
    sourceSideCount U=sourceSideCount V ∧ targetSideCount U=targetSideCount V := by
  let K := realCyclotomic
  let u : K := ((sourceSideCount U : K)+(sourceSideCount U : K))-
    ((sourceSideCount V : K)+(sourceSideCount V : K))
  let v : K := (targetSideCount U : K)-(targetSideCount V : K)
  have hb := side_bipartite_balance A U V h
  rw [sideDemand_sum,sideDemand_sum] at hb
  have hz : (u : ℝ)+equalAreaSide*(v : ℝ)=0 := by
    dsimp [u,v]
    push_cast
    linear_combination hb
  obtain ⟨hu,hv⟩ := separate_scalar K equalAreaSide scale_not_realCyclotomic u v hz
  have hu' := congrArg (fun x : K => (x : ℝ)) hu
  have hv' := congrArg (fun x : K => (x : ℝ)) hv
  dsimp [u,v] at hu' hv'
  push_cast at hu' hv'
  constructor
  · exact_mod_cast (show (sourceSideCount U : ℝ)=(sourceSideCount V : ℝ) by linarith)
  · exact_mod_cast (show (targetSideCount U : ℝ)=(targetSideCount V : ℝ) by linarith)

theorem scale_gt_one : 1<equalAreaSide := by
  by_contra hn
  have hle : equalAreaSide≤1 := le_of_not_gt hn
  have hp := equalAreaSide_pos
  have hpow := equalAreaSide_pow_four
  have h4 : equalAreaSide^4≤(1 : ℝ)^4 := pow_le_pow_left₀ hp.le hle 4
  norm_num at h4
  linarith

theorem scale_lt_two : equalAreaSide<2 := by
  by_contra hn
  have hle : 2≤equalAreaSide := le_of_not_gt hn
  have h4 : (2 : ℝ)^4≤equalAreaSide^4 := pow_le_pow_left₀ (by norm_num) hle 4
  rw [equalAreaSide_pow_four] at h4
  norm_num at h4

/-- Two complete S sides cannot be matched into one T side.
They would demand 2a>2 of its actual positive intervals. -/
theorem two_full_squares_not_same_source (r s t : Fin 7)
    (hr : 3 ≤ r.val) (hs : 3 ≤ s.val) (ht : t.val<3)
    (hrs : r≠s) (hd₁ : A.exterior.sideDegree r=1) (hd₂ : A.exterior.sideDegree s=1)
    {i j : Fin (2*A.exterior.m)}
    (hi : A.exterior.side i=r) (hj : A.exterior.side j=s)
    (hmi : A.exterior.side (A.exterior.mate i)=t)
    (hmj : A.exterior.side (A.exterior.mate j)=t) : False := by
  have hn : i≠j := by intro he; exact hrs (hi.symm.trans (he ▸ hj))
  have hm : A.exterior.mate i≠A.exterior.mate j :=
    fun he => hn (A.exterior.mate_involutive.injective he)
  have h := subset_side_length_le A t {A.exterior.mate i,A.exterior.mate j} (by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption)
  rw [Finset.sum_insert (by simpa using hm),Finset.sum_singleton,
    A.exterior.mateLength,A.exterior.mateLength,
    full_side_length A r hd₁ hi,full_side_length A s hd₂ hj] at h
  simp [sideDemand,show ¬ r.val<3 by omega,show ¬ s.val<3 by omega,ht] at h
  linarith [scale_gt_one]

/-- Generic positive triangle demands: each demand is strictly
smaller than the sum of the other two. Used on residual side graphs. -/
theorem positive_triangle_demand (x y z d₁ d₂ d₃ : ℝ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h₁ : x+y=d₁) (h₂ : y+z=d₂) (h₃ : z+x=d₃) :
    d₁<d₂+d₃ ∧ d₂<d₃+d₁ ∧ d₃<d₁+d₂ := by
  constructor
  · linarith
  constructor <;> linarith

/-- The three residual vertices in the middle-cross branch of §8.3
cannot form a triangle with strictly positive edge lengths. -/
theorem residual_triangle_impossible (x y z : ℝ) (hz : 0<z)
    (h₁ : x+z=2-equalAreaSide) (h₂ : x+y=2)
    (h₃ : y+z=equalAreaSide) : False := by
  linarith

end SideBalance

end CurvedDudeney.Zeta
