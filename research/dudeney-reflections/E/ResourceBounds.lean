import Mathlib

/-! Round 7: independent arithmetic of the A24 resource interface.
No claim that these hypotheses have yet been extracted in Lean from
the upstream polygonal disk definition. -/
namespace DudeneyReflections.E.Round7
open scoped BigOperators

/-- Convex-minus-reflex count and the two-root resource bound. -/
theorem resource_basic (n k bp cp fp bs cs fs is : ℕ)
    (hcc : n+bp+2*cp+fp = 4+bs+2*cs+fs)
    (hB : bs+is ≤ 2*(k-1)) (hI : is+2 ≤ 2*(k-1))
    (hCF : cs+fs ≤ is) : n+2 ≤ 4*k := by omega

/-- Equality for n=4k-2 forces two open-side S roots, no P
noncorner roots, and no flat sectors in either placement. -/
theorem even_saturation (n k bp cp fp bs cs fs is : ℕ)
    (hn : n+2=4*k)
    (hcc : n+bp+2*cp+fp = 4+bs+2*cs+fs)
    (hB : bs+is ≤ 2*(k-1)) (hI : is+2 ≤ 2*(k-1))
    (hCF : cs+fs ≤ is) :
    bp=0 ∧ cp=0 ∧ fp=0 ∧ bs=2 ∧ fs=0 := by omega

/-- Sum of the component corner units a,b and cycle rank beta is
exactly the number of components at even saturation. Each component
consumes at least one unit, so it consumes exactly one. -/
theorem saturated_component_weights {I : Type*} [Fintype I]
    (j : ℕ) (a b p q B beta : I → ℕ)
    (ha : ∑ i, a i = 2) (hb : ∑ i, b i = 2)
    (hp : ∑ i, p i = 2*j) (hq : ∑ i, q i = 2*j)
    (hB : ∑ i, B i = 2)
    (he : ∀ i, 2*beta i+(2*j+1)*a i+2*b i+B i=p i+q i+2)
    (hn : ∀ i, 1 ≤ a i+b i+beta i) :
    ∀ i, a i+b i+beta i=1 := by
  classical
  have hs : (∑ i, (2*beta i+(2*j+1)*a i+2*b i+B i)) =
      ∑ i, (p i+q i+2) := Finset.sum_congr rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul] at hs
  rw [ha,hb,hp,hq,hB] at hs
  have hw : (∑ i, (a i+b i+beta i)) = Fintype.card I := by
    simp only [Finset.sum_add_distrib,ha,hb]
    omega
  intro i
  by_contra hne
  have hlt : (∑ _l : I, (1 : ℕ)) < ∑ l, (a l+b l+beta l) :=
    Finset.sum_lt_sum (fun l _ => hn l) ⟨i,Finset.mem_univ i,by have h := hn i; omega⟩
  rw [hw] at hlt
  simp at hlt

/-- A square-only tree with two square corners cannot occur if all
noncorner roots are in S: B≤q contradicts both component equations.
This avoids the separate resource-minimum comparison of the scouting proof. -/
theorem square_only_tree_impossible (p q B : ℕ)
    (hbalance : q+1=p) (hEuler : 2+B=p+q+2)
    (hB : B≤q) : False := by omega

theorem even_saturated_components_impossible {I : Type*} [Fintype I]
    (j : ℕ) (a b p q B beta : I → ℕ)
    (ha : ∑ i, a i = 2) (hb : ∑ i, b i = 2)
    (hp : ∑ i, p i = 2*j) (hq : ∑ i, q i = 2*j)
    (hB : ∑ i, B i = 2)
    (he : ∀ i, 2*beta i+(2*j+1)*a i+2*b i+B i=p i+q i+2)
    (hn : ∀ i, 1 ≤ a i+b i+beta i)
    (hbal : ∀ i, q i+b i=p i+a i)
    (hroot : ∀ i, B i≤q i) : False := by
  have hw := saturated_component_weights j a b p q B beta ha hb hp hq hB he hn
  have hz : ∀ i, b i=0 := by
    intro i
    by_contra hne
    have hi := hw i
    have hb1 : b i=1 := by omega
    have ha0 : a i=0 := by omega
    have hbeta : beta i=0 := by omega
    have h1 := hbal i
    have h2 := he i
    rw [ha0,hb1] at h1 h2
    rw [hbeta] at h2
    exact square_only_tree_impossible (p i) (q i) (B i) (by omega) (by omega) (hroot i)
  simp [hz] at hb

/-- Odd polygon: b=s/2; all n source corners lie in Y. -/
theorem odd_component_bound (n k p q b B F beta : ℕ)
    (hp : p≤2*(k-1)) (hq : q≤2*(k-1))
    (hbal : p+2=q+b)
    (he : 2*beta+n+2*b+B+F=p+q+2) :
    n≤4*(k-1) := by omega

/-- Odd n=4j+3, k=j+2 cannot saturate the bound:
if all S resource is in Y, zero S corners requires B≥2, and
two S corners requires B≥1 by the square arc packing. -/
theorem odd_saturation_impossible (j p q b B F beta : ℕ)
    (hp : p≤2*j+2) (hq : q≤2*j+2) (hb : b≤2)
    (hbal : p+2=q+b)
    (he : 2*beta+(4*j+3)+2*b+B+F=p+q+2)
    (h0 : q=2*j+2 → b=0 → 2≤B)
    (h1 : q=2*j+2 → b=1 → 1≤B) : False := by
  have hcase : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases hcase with h | h | h
  · have hq' : q=2*j+2 := by omega
    have hB := h0 hq' h
    omega
  · have hq' : q=2*j+2 := by omega
    have hB := h1 hq' h
    omega
  · omega

theorem square_arc_no_two_split (J c : ℕ) (h : 4+c≤2*J)
    (_hJ : 2≤J) (hc : J=c) (hb : c≤2) : False := by omega

/-- Rounding of the basic bound, with the unique even equality
case excluded by the saturated component theorem. -/
theorem even_rounding (n k : ℕ) (hn : n%2=0)
    (h : n+2≤4*k) (hex : n+2≠4*k) : n≤4*(k-1) := by omega

theorem odd_rounding_strong (n k : ℕ) (hn : n%4=3)
    (h : n≤4*(k-1)) (hex : n+5≠4*k) : n≤4*(k-2) := by omega

/-- Generic Nat-infimum rounding: the nonempty feasible set is explicit.
Use r=1 for all n≥5 and r=2 for n≡3 mod 4. -/
theorem resource_minimum_bound (S : Set ℕ) (n r : ℕ) (hn : 0<n)
    (hne : S.Nonempty) (h : ∀ k ∈ S, n≤4*(k-r)) :
    r+(n+3)/4≤sInf S := by
  apply le_csInf hne
  intro k hk
  have hk' := h k hk
  omega


#print axioms resource_basic
#print axioms even_saturation
#print axioms saturated_component_weights
#print axioms square_only_tree_impossible
#print axioms even_saturated_components_impossible
#print axioms odd_component_bound
#print axioms odd_saturation_impossible
#print axioms square_arc_no_two_split
#print axioms even_rounding
#print axioms odd_rounding_strong
#print axioms resource_minimum_bound
end DudeneyReflections.E.Round7
