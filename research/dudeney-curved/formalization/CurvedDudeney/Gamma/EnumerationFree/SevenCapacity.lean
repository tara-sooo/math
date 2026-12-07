import CurvedDudeney.Gamma.EnumerationFree.FiniteStage

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open EnumerationFree
open scoped BigOperators Classical

section FiniteCapacity

variable {X : Type} [Fintype X]

private theorem sub_sum_le (f : X → ℕ) (A : Finset X) :
    (∑ q ∈ A, f q) ≤ ∑ q, f q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem single_sum_le (f : X → ℕ) (q : X) : f q ≤ ∑ p, f p := by
  simpa using sub_sum_le f {q}

private theorem pair_sum_le (f : X → ℕ) {q r : X} (h : q ≠ r) :
    f q+f r ≤ ∑ p, f p := by
  simpa [h] using sub_sum_le f {q,r}

private theorem triple_sum_le (f : X → ℕ) {q r t : X}
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    f q+f r+f t ≤ ∑ p, f p := by
  simpa [hqr,hqt,hrt, Nat.add_assoc] using sub_sum_le f {q,r,t}

/-- If a subset uses the entire available budget, all other terms vanish. -/
private theorem exhausted_outside (b : X → ℕ) (A : Finset X) (d : ℕ)
    (hb : (∑ q, b q) ≤ d) (ha : d ≤ ∑ q ∈ A, b q)
    (q : X) (hq : q∉A) : b q=0 := by
  have h := sub_sum_le b (insert q A)
  rw [Finset.sum_insert hq] at h
  omega

private theorem sum_supported (f : X → ℕ) (A : Finset X)
    (h : ∀ q, q∉A → f q=0) : (∑ q, f q)=∑ q ∈ A, f q := by
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => h q hq)

private theorem supported_cuts (b k : X → ℕ) (A : Finset X) (d : ℕ)
    (hb : (∑ q, b q) ≤ d) (ha : d ≤ ∑ q ∈ A, b q)
    (hlink : ∀ q, 0 < k q → 0 < b q) :
    (∑ q, k q)=∑ q ∈ A, k q := by
  apply sum_supported
  intro q hq
  have hz := exhausted_outside b A d hb ha q hq
  by_contra h
  have hp := hlink q (by omega)
  omega

/-- Section 7.2: derive the entire tip distribution by component
capacity, using only the integral leaf equations, parity, exact
global counts and the fact that every cut lies in a branch component.
The index type is arbitrary; invisible rank-one components are allowed. -/
theorem seven_component_distribution
    (Y : X) (b t s σ k r : X → ℕ) (d K splitCount : ℕ)
    (hd : d ≤ 3) (hb : (∑ q, b q) ≤ d)
    (hkTotal : (∑ q, k q)=K) (hsTotal : (∑ q, s q)=4)
    (hσTotal : (∑ q, σ q)=splitCount)
    (ht : ∀ q, t q=if q=Y then 3 else 0)
    (hY : r Y=0) (hr : ∀ q, r q ≤ 1)
    (hpar : ∀ q, s q%2=0) (hσle : ∀ q, σ q ≤ s q)
    (hleaf : ∀ q, b q+σ q+2=t q+s q+k q+2*r q)
    (hk : K ≤ d) (hcount : K+1=d+splitCount)
    (hpass : 2 ≤ K → splitCount=0)
    (hlink : ∀ q, 0 < k q → 0 < b q) :
    splitCount=0 ∧ K+1=d ∧
      ∃ U V : X, U ≠ V ∧ U ≠ Y ∧ V ≠ Y ∧
        r U=0 ∧ r V=0 ∧ s U=2 ∧ s V=2 ∧
        ∀ q, q ≠ U → q ≠ V → s q=0 := by
  have hy := hleaf Y
  rw [ht,if_pos rfl,hY] at hy
  have hbY : 1 ≤ b Y := by
    have := hσle Y
    omega
  have hbYle := single_sum_le b Y
  have hsplit : splitCount=0 := by
    by_contra h
    have hK : K < 2 := by
      by_contra hn
      exact h (hpass (by omega))
    have hd1 : d=1 := by omega
    have hks := supported_cuts b k {Y} d hb
      (by simpa using (show d ≤ b Y by omega)) hlink
    have hkY : K=k Y := by simpa [hkTotal] using hks
    have := hσle Y
    omega
  have hσzero (q : X) : σ q=0 := by
    have h := single_sum_le σ q
    omega
  have hkCount : K+1=d := by omega
  have hyLeaf : b Y+2=3+s Y+k Y := by
    have h := hσzero Y
    omega
  have hySquare : s Y=0 := by
    by_contra hn
    have hp := hpar Y
    have h2 : 2 ≤ s Y := by omega
    have hd3 : d=3 := by omega
    have hz : k Y=0 := by omega
    have hks := supported_cuts b k {Y} d hb
      (by simpa using (show d ≤ b Y by omega)) hlink
    have hkY : K=k Y := by simpa [hkTotal] using hks
    omega
  have other (q : X) (hq : q ≠ Y) (hp : 0 < s q) : r q=0 ∧ s q=2 := by
    have hqleaf := hleaf q
    rw [ht,if_neg hq,hσzero q] at hqleaf
    have hqpar := hpar q
    have hqr := hr q
    have hbs := pair_sum_le b (Ne.symm hq)
    by_contra hn
    have hlarge : 4 ≤ s q+2*r q := by omega
    have hbq : 2 ≤ b q := by omega
    have hd3 : d=3 := by omega
    have hky : k Y=0 := by omega
    have hkq : k q=0 := by omega
    have hks := supported_cuts b k {Y,q} d hb
      (by simpa [Ne.symm hq] using (show d ≤ b Y+b q by omega)) hlink
    have hkSum : K=k Y+k q := by simpa [hkTotal,Ne.symm hq] using hks
    omega
  have hexU : ∃ q, s q ≠ 0 := by
    by_contra h
    have hz (q : X) : s q=0 := by
      by_contra hn
      exact h ⟨q,hn⟩
    simp [hz] at hsTotal
  obtain ⟨U,hU⟩ := hexU
  have hUY : U ≠ Y := by
    intro h
    exact hU (by simpa [h] using hySquare)
  obtain ⟨hUr,hUs⟩ := other U hUY (by omega)
  have hexV : ∃ q, q ≠ U ∧ s q ≠ 0 := by
    by_contra h
    have hz (q : X) (hq : q∉({U} : Finset X)) : s q=0 := by
      by_contra hn
      exact h ⟨q,by simpa using hq,hn⟩
    have hs := sum_supported s {U} hz
    simp [hsTotal,hUs] at hs
  obtain ⟨V,hVU,hV⟩ := hexV
  have hVY : V ≠ Y := by
    intro h
    exact hV (by simpa [h] using hySquare)
  obtain ⟨hVr,hVs⟩ := other V hVY (by omega)
  refine ⟨hsplit,hkCount,U,V,Ne.symm hVU,hUY,hVY,hUr,hVr,hUs,hVs,?_⟩
  intro q hqU hqV
  have h := triple_sum_le s (Ne.symm hVU) (Ne.symm hqU) (Ne.symm hqV)
  omega

end FiniteCapacity

section ActualCounts

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S}

/-- Actual new exterior vertices inject into the exterior cut states.
This proof uses the physical vertex and placement, not a model count. -/
theorem added_le_exteriorCuts (E : ExteriorData S) :
    E.added.card ≤ S.cutData.exteriorCuts.card := by
  classical
  have hex (i : E.added) :
      ∃ x : S.cutData.exteriorCuts,
        x.val.placement=(E.leaf i.val).val.1 ∧ x.val.placed=E.vertex i.val := by
    obtain ⟨x,hx,hp,hv⟩ := (E.addedCutExact i.val).mp i.property
    exact ⟨⟨x,hx⟩,hp,hv⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    apply E.vertexInjective
    · calc
        (E.leaf i.val).val.1 = (f i).val.placement := (hf i).1.symm
        _ = (f j).val.placement := congrArg (fun x : S.cutData.exteriorCuts => x.val.placement) h
        _ = (E.leaf j.val).val.1 := (hf j).1
    · calc
        E.vertex i.val = (f i).val.placed := (hf i).2.symm
        _ = (f j).val.placed := congrArg (fun x : S.cutData.exteriorCuts => x.val.placed) h
        _ = E.vertex j.val := (hf j).2
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe] using hc

theorem added_le_passes (E : ExteriorData S) :
    E.added.card ≤ S.cutData.passes.card :=
  (added_le_exteriorCuts E).trans S.cutData.exteriorBound

theorem two_added_unsplit (B : ExteriorBudget E) (h : 2 ≤ E.added.card) :
    E.splitS=0 := by
  have hc := added_le_passes E
  have hp := S.cutData.passBound
  exact (B.tightPass (by omega)).2.2

/-- Two adjacent full square sides cannot coexist when the common
tip is unsplit. Once that geometric condition is proved, this purely
combinatorial count uses the two disjoint adjacent-side pairs, not
a list of exterior profiles. -/
theorem full_square_bound_of_no_consecutive
    (h : ∀ a b : Fin 7, 3 ≤ a.val → b.val=a.val+1 →
      E.sideDegree a=1 → E.sideDegree b=1 → False) :
    fullSquareCount E ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun r : Fin 7 => 3 ≤ r.val ∧ E.sideDegree r=1)
  let f (r : A) : Fin 2 := ⟨(r.val.val-3)/2,by have := r.val.isLt; omega⟩
  have hinj : Function.Injective f := by
    intro a b he
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have hh := congrArg Fin.val he
    change (a.val.val-3)/2=(b.val.val-3)/2 at hh
    apply Subtype.ext
    apply Fin.ext
    by_contra hn
    have hor : b.val.val=a.val.val+1 ∨ a.val.val=b.val.val+1 := by omega
    rcases hor with hor|hor
    · exact h a.val b.val ha.1 hor ha.2 hb.2
    · exact h b.val a.val hb.1 hor hb.2 ha.2
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe A, Fintype.card_fin] at hc
  exact hc

end ActualCounts
end CurvedDudeney.Gamma
