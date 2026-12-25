import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-! # Reversal and non-self-pairing in the exterior return graph

The two colored matchings need not commute. A terminal is a fixed point of
the seam matching; congruence has no fixed point because the placements are
tagged separately. Only these elementary facts enter the proof below. -/

set_option autoImplicit false
namespace RegularPolygonJordan.Reversal
open Function Set

private theorem reverse_iter {X : Type*} {F I : X → X}
    (h : ∀ z, F (I (F z)) = I z) (n : ℕ) (x : X) :
    F^[n] (I (F^[n] x)) = I x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    calc
      F^[n+1] (I (F^[n+1] x)) = F (F^[n] (I (F^[n] (F x)))) := by
        rw [iterate_succ_apply F n x, iterate_succ_apply']
      _ = I x := by rw [ih, h]

/-- The visit at time m from the reversed endpoint is the seam-reflected
visit at time n-m of the original chain. -/
theorem reverse_at {X : Type*} {F I : X → X} (h : ∀ z, F (I (F z)) = I z)
    {m n : ℕ} (hmn : m ≤ n) (x : X) :
    F^[m] (I (F^[n] x)) = I (F^[n-m] x) := by
  have he : F^[n] x = F^[m] ((F^[n-m]) x) := by
    rw [← iterate_add_apply,show m + (n-m) = n by omega]
  rw [he,reverse_iter h]

theorem reverse_step {X : Type*} {C I : X → X} (hC : Involutive C) (hI : Involutive I)
    (x : X) : (I ∘ C) (I ((I ∘ C) x)) = I x := by
  change I (C (I (I (C x)))) = I x
  rw [hI,hC]

/-- Ordinary first return on the degree-one exterior. The positive-length
chain has neither an earlier exterior nor any internal singular terminal. -/
def First {X : Type*} (F : X → X) (E B : Set X) (n : ℕ) (x y : X) : Prop :=
  x ∈ E ∧ y ∈ E ∧ 0 < n ∧ F^[n] x = y ∧
    ∀ m, 0 < m → m < n → F^[m] x ∉ E ∪ B

theorem First.reverse {X : Type*} {C I : X → X} {E B : Set X} {x y : X} {n : ℕ}
    (hC : Involutive C) (hI : Involutive I)
    (hE : ∀ p ∈ E, I p = p) (hB : ∀ p ∈ B, I p = p)
    (H : First (I ∘ C) E B n x y) : First (I ∘ C) E B n y x := by
  obtain ⟨hx,hy,hn,hit,avoid⟩ := H
  have eq (m : ℕ) (hmn : m ≤ n) :
      (I ∘ C)^[m] y = I ((I ∘ C)^[n-m] x) := by
    have h := reverse_at (reverse_step hC hI) hmn x
    rwa [hit,hE y hy] at h
  refine ⟨hy,hx,hn,by simpa [hE x hx] using eq n le_rfl,?_⟩
  intro m hm hmn hz
  rw [eq m hmn.le] at hz
  have hfix : ∀ p ∈ E ∪ B, I p = p := fun p hp => hp.elim (hE p) (hB p)
  have hmem (z : X) (hz' : I z ∈ E ∪ B) : z ∈ E ∪ B := by
    have h : z = I z := (hI z).symm.trans (hfix (I z) hz')
    simpa only [← h] using hz'
  exact avoid (n-m) (by omega) (by omega) (hmem _ hz)

/-- A regular chain cannot close up on its degree-one start. If its length
is even, the midpoint is seam-fixed and therefore a terminal. If it is odd,
the middle congruence step is fixed, which the tags exclude. -/
theorem First.ne {X : Type*} {C I : X → X} {E B : Set X} {x y : X} {n : ℕ}
    (hC : Involutive C) (hI : Involutive I) (hCfree : ∀ z, C z ≠ z)
    (hE : ∀ p ∈ E, I p = p) (hFix : ∀ p, I p = p → p ∈ E ∪ B)
    (H : First (I ∘ C) E B n x y) : x ≠ y := by
  rintro rfl
  obtain ⟨hx,_,hn,hret,havoid⟩ := H
  let F := I ∘ C
  have eq (m : ℕ) (hm : m ≤ n) : F^[m] x = I (F^[n-m] x) := by
    have h := reverse_at (reverse_step hC hI) hm x
    rwa [hret,hE x hx] at h
  let k := n/2
  have hle : k ≤ n := by dsimp [k]; omega
  have hm := eq k hle
  by_cases h : n % 2 = 0
  · have he : n-k = k := by dsimp [k]; omega
    rw [he] at hm
    exact havoid k (by dsimp [k]; omega) (by dsimp [k]; omega)
      (hFix _ hm.symm)
  · have he : n-k = k+1 := by dsimp [k]; omega
    rw [he,iterate_succ_apply'] at hm
    change F^[k] x = I (I (C (F^[k] x))) at hm
    rw [hI] at hm
    exact hCfree _ hm.symm

/-- Local form: behavior of the extensions away from the actual bounded state set is irrelevant. -/
theorem First.ne_within {X : Type*} {C I : X → X} {E B S : Set X} {x y : X} {n : ℕ}
    (hC : Involutive C) (hI : Involutive I) (hCfree : ∀ z ∈ S, C z ≠ z)
    (hE : ∀ p ∈ E, I p = p) (hFix : ∀ p ∈ S, I p = p → p ∈ E ∪ B)
    (hFS : MapsTo (I ∘ C) S S) (hxS : x ∈ S)
    (H : First (I ∘ C) E B n x y) : x ≠ y := by
  rintro rfl
  obtain ⟨hx,_,hn,hret,havoid⟩ := H
  let F := I ∘ C
  have eq (m : ℕ) (hm : m ≤ n) : F^[m] x = I (F^[n-m] x) := by
    have h := reverse_at (reverse_step hC hI) hm x
    rwa [hret,hE x hx] at h
  let k := n/2
  have hle : k ≤ n := by dsimp [k]; omega
  have hkS : F^[k] x ∈ S := hFS.iterate k hxS
  have hm := eq k hle
  by_cases h : n % 2 = 0
  · have he : n-k = k := by dsimp [k]; omega
    rw [he] at hm
    exact havoid k (by dsimp [k]; omega) (by dsimp [k]; omega)
      (hFix _ hkS hm.symm)
  · have he : n-k = k+1 := by dsimp [k]; omega
    rw [he,iterate_succ_apply'] at hm
    change F^[k] x = I (I (C (F^[k] x))) at hm
    rw [hI] at hm
    exact hCfree _ hkS hm.symm

/-- An involution of a connected real interval cannot move every point if
it maps into the same interval. No boundedness or derivative hypothesis
is needed for this last step. -/
theorem interval_involution_has_fixed {U : Set ℝ} (hc : IsConnected U) {g : ℝ → ℝ}
    (hg : ContinuousOn g U) (hmap : MapsTo g U U) (hI : ∀ x ∈ U, g (g x) = x) :
    ∃ x ∈ U, g x = x := by
  obtain ⟨x,hx⟩ := hc.nonempty
  let v := fun t => g t - t
  have hcv : IsConnected (v '' U) := hc.image _ (hg.sub continuousOn_id)
  have hx' : v x ∈ v '' U := ⟨x,hx,rfl⟩
  have hx'' : -(v x) ∈ v '' U := by
    refine ⟨g x,hmap hx,?_⟩
    dsimp [v]
    rw [hI x hx]
    ring
  have hzero : (0 : ℝ) ∈ v '' U := by
    by_cases h : 0 ≤ v x
    · exact hcv.isPreconnected.ordConnected.out hx'' hx' ⟨neg_nonpos.mpr h,h⟩
    · exact hcv.isPreconnected.ordConnected.out hx' hx'' ⟨le_of_not_ge h,neg_nonneg.mpr
        (le_of_not_ge h)⟩
  obtain ⟨t,ht,he⟩ := hzero
  exact ⟨t,ht,sub_eq_zero.mp he⟩

#print axioms First.reverse
#print axioms First.ne
#print axioms interval_involution_has_fixed
end RegularPolygonJordan.Reversal

