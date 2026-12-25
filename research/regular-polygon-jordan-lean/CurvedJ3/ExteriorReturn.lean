import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Function
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyConnected

-- START IntervalReturn
/-!
# Exact first return on connected intervals, without a.e. recurrence

If the ordinary steps of an injective return dynamics admit disjoint open
isometry charts and the terminal obstruction is finite, an interval of
exterior starts not hitting an obstruction before its next exterior visit
has a uniform positive first return time. No measurability, length measure,
or uniform a-priori bound on the number of steps is used.

Charts are preimages under the step of the two alternatives "arrives on the
exterior" and "continues"; singular arrivals have no chart. In the two
involution model the seam involution is extended by the identity at both
kinds of endpoint. The hypotheses of this file do not by themselves
construct the physical straight skeleton.
-/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Set Function
open scoped Classical

/-- The exceptional exterior *starts*, as opposed to the singular sites
themselves. -/
def exceptional {X : Type*} (F : X → X) (E B : Set X) : Set X :=
  {x | x ∈ E ∧ ∃ n : ℕ, 0 < n ∧ F^[n] x ∈ B ∧ ∀ j, 0 < j → j < n → F^[j] x ∉ E}

private theorem cancel_time {X : Type*} {F : X → X} (hF : Injective F)
    {x y : X} {m n : ℕ} (hmn : m ≤ n) (he : F^[m] x = F^[n] y) :
    x = F^[n-m] y := by
  apply hF.iterate m
  rw [← iterate_add_apply]
  simpa only [show m + (n-m) = n by omega] using he

theorem first_arrival_injective {X : Type*} {F : X → X} (hF : Injective F) {E : Set X}
    {x y : X} {m n : ℕ} (hx : x ∈ E) (hy : y ∈ E) (hm : 0 < m) (hn : 0 < n)
    (hxm : ∀ j, 0 < j → j < m → F^[j] x ∉ E)
    (hyn : ∀ j, 0 < j → j < n → F^[j] y ∉ E)
    (he : F^[m] x = F^[n] y) : m = n ∧ x = y := by
  rcases lt_trichotomy m n with h | rfl | h
  · have HH := cancel_time hF h.le he
    exact (hyn (n-m) (by omega) (by omega) (HH ▸ hx)).elim
  · exact ⟨rfl,hF.iterate m he⟩
  · have HH := cancel_time hF h.le he.symm
    exact (hxm (m-n) (by omega) (by omega) (HH ▸ hy)).elim

/-- Actual injection into the singular sites, so the *count* of cuts is
bounded, not just their finiteness. -/
theorem exceptional_embeds {X : Type*} {F : X → X} (hF : Injective F)
    (E B : Set X) : Nonempty (↥(exceptional F E B) ↪ ↥B) := by
  choose n hpos harr hfresh using
    fun x : ↥(exceptional F E B) => x.2.2
  let hit : ↥(exceptional F E B) → ↥B := fun x => ⟨F^[n x] x.1,harr x⟩
  refine ⟨⟨hit,?_⟩⟩
  intro x y h
  exact Subtype.ext (first_arrival_injective hF x.2.1 y.2.1 (hpos x) (hpos y)
    (hfresh x) (hfresh y) (congrArg Subtype.val h)).2

theorem exceptional_finite {X : Type*} {F : X → X} (hF : Injective F)
    (E : Set X) {B : Set X} (hB : B.Finite) : (exceptional F E B).Finite := by
  letI : Finite B := hB
  exact Finite.of_injective _ (exceptional_embeds hF E B).some.injective

/-- The actual coordinate charts required of the step. A chart describes
the *single next step* only, never the return time. The index is unrestricted.
In particular, splitting a real interval into unrelated artificial charts is
not an unstated assumption at an ordinary point. -/
structure Atlas {X : Type*} [MetricSpace X] (F : X → X) (S E B : Set X) (J : Type*) where
  dom : J → Set X
  isOpen_dom : ∀ i, IsOpen (dom i)
  disj : Pairwise fun i j => Disjoint (dom i) (dom j)
  covers : ∀ x ∈ S, F x ∉ B → ∃ i, x ∈ dom i
  isom : J → (X ≃ᵢ X)
  step : ∀ i, EqOn F (isom i) (dom i)
  kind : ∀ i, (∀ x ∈ dom i, F x ∈ E) ∨ (∀ x ∈ dom i, F x ∉ E)

private theorem single_open_chart {X J : Type*} [TopologicalSpace X] {U : J → Set X}
    (hU : ∀ j, IsOpen (U j)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {Z : Set X} (hc : IsConnected Z) (hs : ∀ x ∈ Z, ∃ j, x ∈ U j) : ∃ j, Z ⊆ U j := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨j,hj⟩ := hs x hx
  let V := ⋃ i : {i : J // i ≠ j}, U i.1
  have ho : IsOpen V := isOpen_iUnion fun i => hU i.1
  have hdis : Disjoint (U j) V := by
    apply disjoint_left.mpr
    intro y hy hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact disjoint_left.mp (hd i.2.symm) hy hi
  have hcov : Z ⊆ U j ∪ V := by
    intro y hy
    obtain ⟨i,hi⟩ := hs y hy
    by_cases he : i = j
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,he⟩,hi⟩)
  exact ⟨j,(hc.isPreconnected.subset_or_subset (hU j) ho hdis hcov).resolve_right
    (fun hh => disjoint_left.mp hdis hj (hh hx))⟩

/-- Distinct time levels of starts that never return are disjoint,
independently of any measure. -/
theorem wandering_disjoint {X : Type*} {F : X → X} (hF : Injective F) {E A : Set X}
    (hAE : A ⊆ E) (hno : ∀ d, 0 < d → ∀ x ∈ A, F^[d] x ∉ E) :
    Pairwise (fun m n : ℕ => Disjoint ((F^[m]) '' A) ((F^[n]) '' A)) := by
  intro m n hmn
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hno (n-m) (by omega) y hy ((cancel_time hF h.le he.symm) ▸ hAE hx)
  · exact hno (m-n) (by omega) x hx ((cancel_time hF h.le he) ▸ hAE hy)

/-- A single open ball cannot have pairwise-disjoint congruent images
inside a compact set. The proof separates its image centers. -/
theorem no_wandering_congruent {X : Type*} [MetricSpace X] (K A : Set X)
    (hK : IsCompact K) (x : X) (r : ℝ) (hr : 0 < r) (hb : Metric.ball x r ⊆ A)
    (g : ℕ → (X ≃ᵢ X)) (hk : ∀ n, g n '' A ⊆ K)
    (hd : Pairwise fun i j => Disjoint (g i '' A) (g j '' A)) : False := by
  have hx : x ∈ A := hb (Metric.mem_ball_self hr)
  have hc (n : ℕ) : g n x ∈ K := hk n ⟨x,hx,rfl⟩
  have hsep (i j : ℕ) (hh : i ≠ j) : r ≤ dist (g i x) (g j x) := by
    by_contra! H
    have hy : g i x ∈ g j '' Metric.ball x r := by
      rw [(g j).image_ball]
      exact Metric.mem_ball.mpr H
    exact disjoint_left.mp (hd hh) ⟨x,hx,rfl⟩ (image_mono hb hy)
  obtain ⟨N,_,hf,hn⟩ := finite_cover_balls_of_compact hK (e := r/2) (half_pos hr)
  have near (i : ℕ) : ∃ c ∈ N, dist (g i x) c < r/2 := by
    have h := hn (hc i)
    simp only [mem_iUnion,Metric.mem_ball] at h
    obtain ⟨c,hc,hd⟩ := h
    exact ⟨c,hc,hd⟩
  choose c hN hd' using near
  let f : ℕ → ↥N := fun i => ⟨c i,hN i⟩
  have inj : Injective f := by
    intro i j he
    have hh : c i = c j := congrArg Subtype.val he
    by_contra hne
    have hi := hd' i
    have hj := hd' j
    rw [← hh,dist_comm (g j x)] at hj
    linarith [hsep i j hne, dist_triangle (g i x) (c i) (g j x)]
  letI : Finite ↥N := hf
  letI : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

/-- Uniform exact (not a.e.) first return. For example A can be any
component open interval of the exterior with the finitely many exceptional
starts removed. Its time and its isometry are both uniform on the entire
interval. The result is stronger than existence of a dense set of returns. -/
theorem uniform_first_return {X J : Type*} [MetricSpace X] {F : X → X} (hF : Injective F)
    {S E B K A : Set X} (atlas : Atlas F S E B J) (hFS : MapsTo F S S)
    (hK : IsCompact K) (hSK : S ⊆ K) (hAE : A ⊆ E) (hAS : A ⊆ S)
    (hAQ : Disjoint A (exceptional F E B)) (hc : IsConnected A)
    (hball : ∃ x r, 0 < r ∧ Metric.ball x r ⊆ A) :
    ∃ n : ℕ, 0 < n ∧ (∀ x ∈ A, F^[n] x ∈ E) ∧
      (∀ j, 0 < j → j < n → ∀ x ∈ A, F^[j] x ∉ E) ∧
      ∃ g : X ≃ᵢ X, EqOn (F^[n]) g A := by
  by_contra H
  have track : ∀ n : ℕ, (∃ g : X ≃ᵢ X, EqOn (F^[n]) g A) ∧
      ∀ j, 0 < j → j ≤ n → ∀ x ∈ A, F^[j] x ∉ E := by
    intro n
    induction n with
    | zero => exact ⟨⟨IsometryEquiv.refl X,fun _ _ => rfl⟩,fun j hj h0 => by omega⟩
    | succ n ih =>
      obtain ⟨⟨g,hg⟩,hfresh⟩ := ih
      let Z := (F^[n]) '' A
      have hZ : Z = g '' A := hg.image_eq
      have hcZ : IsConnected Z := by rw [hZ]; exact hc.image _ g.continuous.continuousOn
      have hch : ∀ z ∈ Z, ∃ j, z ∈ atlas.dom j := by
        rintro z ⟨x,hx,rfl⟩
        apply atlas.covers _ ((hFS.iterate n) (hAS hx))
        intro hsing
        apply disjoint_left.mp hAQ hx
        exact ⟨hAE hx,n+1,by omega,by simpa only [iterate_succ_apply'] using hsing,
          fun j hj hjn => hfresh j hj (by omega) x hx⟩
      obtain ⟨i,hsub⟩ := single_open_chart atlas.isOpen_dom atlas.disj hcZ hch
      have hd (x : X) (hx : x ∈ A) : F^[n] x ∈ atlas.dom i := hsub ⟨x,hx,rfl⟩
      have hnge : EqOn (F^[n+1]) (g.trans (atlas.isom i)) A := by
        intro x hx
        rw [iterate_succ_apply', atlas.step i (hd x hx), hg hx]
        rfl
      rcases atlas.kind i with hret | hpass
      · exact (H ⟨n+1,by omega,fun x hx => by rw [iterate_succ_apply']; exact hret _ (hd x hx),
          fun j hj hlt => hfresh j hj (by omega),g.trans (atlas.isom i),hnge⟩).elim
      · refine ⟨⟨g.trans (atlas.isom i),hnge⟩,?_⟩
        intro j hj hle x hx
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact hfresh j hj (by omega) x hx
        · rw [iterate_succ_apply']
          exact hpass _ (hd x hx)
  choose g hg using fun n => (track n).1
  have heq (n : ℕ) : g n '' A = (F^[n]) '' A := (hg n).image_eq.symm
  obtain ⟨x,r,hr,hb⟩ := hball
  apply no_wandering_congruent K A hK x r hr hb g
  · intro n
    rw [heq n]
    rintro _ ⟨y,hy,rfl⟩
    exact hSK (hFS.iterate n (hAS hy))
  · intro m n hmn
    rw [heq m,heq n]
    exact wandering_disjoint hF hAE (fun d hd => (track d).2 d hd le_rfl) hmn

#print axioms exceptional_embeds
#print axioms uniform_first_return
end RegularPolygonJordan.Return
-- END IntervalReturn

-- START ReturnReversal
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
-- END ReturnReversal

-- START ReturnPairing
/-! # Exact pairing of complementary exterior components

From only one-step charts, involutive congruence and seam maps, compactness,
and the finite singular set, the entire open component containing a good
exterior point is paired onto a different whole component. No a.e. or
pre-existing return partition is a hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace RegularPolygonJordan.Return
open Function Set Reversal
open scoped Classical

theorem first_unique {X : Type*} {F : X → X} {E B : Set X} {m n : ℕ} {x y z : X}
    (h : First F E B m x y) (h' : First F E B n x z) : m = n ∧ y = z := by
  obtain ⟨_,hy,hm,hym,avoid⟩ := h
  obtain ⟨_,hz,hn,hzn,avoid'⟩ := h'
  rcases lt_trichotomy m n with hh | rfl | hh
  · exact (avoid' m hm hh (Or.inl (hym.symm ▸ hy))).elim
  · exact ⟨rfl,hym.symm.trans hzn⟩
  · exact (avoid n hn hh (Or.inl (hzn.symm ▸ hz))).elim

theorem regular_not_exceptional {X : Type*} {F : X → X} {E B : Set X} (hEB : Disjoint E B)
    {n : ℕ} {x y : X} (h : First F E B n x y) : x ∉ exceptional F E B := by
  obtain ⟨_,hy,hn,hh,hno⟩ := h
  rintro ⟨_,m,hm,hB,hE⟩
  rcases lt_trichotomy m n with h | rfl | h
  · exact hno m hm h (Or.inr hB)
  · exact disjoint_left.mp hEB hy (hh ▸ hB)
  · exact hE n hn h (hh.symm ▸ hy)

theorem component_return {J : Type*} {C I : ℝ → ℝ} {S E B K : Set ℝ}
    (hC : Involutive C) (hI : Involutive I)
    (hEfix : ∀ x ∈ E, I x = x) (hBfix : ∀ x ∈ B, I x = x)
    (he : IsOpen E) (hEB : Disjoint E B) (hB : B.Finite)
    (hES : E ⊆ S) (hSK : S ⊆ K) (hK : IsCompact K)
    (hFS : MapsTo (I ∘ C) S S) (a : Atlas (I ∘ C) S E B J)
    {x : ℝ} (hx : x ∈ E \ exceptional (I ∘ C) E B) :
    let F := I ∘ C
    let W := E \ exceptional F E B
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, First F E B n z (g z)) ∧
      g '' U ⊆ W ∧ g '' U ⊆ connectedComponentIn W (g x) := by
  let F := I ∘ C
  let W := E \ exceptional F E B
  let U := connectedComponentIn W x
  have inj : Injective F := hI.injective.comp hC.injective
  have hopen : IsOpen W := he.sdiff ((exceptional_finite inj E hB).isClosed)
  have hu := (isConnected_connectedComponentIn_iff.mpr hx : IsConnected U)
  obtain ⟨δ,hδ,hdW⟩ := Metric.isOpen_iff.mp hopen x hx
  have hconn : IsPreconnected (Metric.ball x δ) := by
    rw [Real.ball_eq_Ioo]; exact isPreconnected_Ioo
  have hball : ∃ r > (0:ℝ), Metric.ball x r ⊆ U :=
    ⟨δ,hδ,hconn.subset_connectedComponentIn (Metric.mem_ball_self hδ) hdW⟩
  have hUW : U ⊆ W := connectedComponentIn_subset W x
  have hUE : U ⊆ E := fun _ hz => (hUW hz).1
  have hQ : Disjoint U (exceptional F E B) := disjoint_left.mpr fun _ hz => (hUW hz).2
  obtain ⟨n,hn,hret,hfresh,g,hg⟩ := uniform_first_return inj a hFS hK hSK hUE
    (hUE.trans hES) hQ hu ⟨x,hball⟩
  have hF (z : ℝ) (hz : z ∈ U) : First F E B n z (g z) := by
    refine ⟨hUE hz,hg hz ▸ hret z hz,hn,hg hz,?_⟩
    intro j hj hjn hterm
    rcases hterm with he' | hb'
    · exact hfresh j hj hjn z hz he'
    · exact (hUW hz).2 ⟨hUE hz,j,hj,hb',fun k hk hkj => hfresh k hk (hkj.trans hjn) z hz⟩
  have hGW : g '' U ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    have h := hF z hz
    exact ⟨h.2.1,regular_not_exceptional hEB (h.reverse hC hI hEfix hBfix)⟩
  exact ⟨n,g,hF,hGW,(hu.image _ g.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
    ⟨x,mem_connectedComponentIn hx,rfl⟩ hGW⟩

/-- Each good exterior interval pairs bijectively (including uniform time
and affine isometry) onto an entire different component. The reversed
itinerary gives its pointwise inverse. -/
theorem component_pairing {J : Type*} {C I : ℝ → ℝ} {S E B K : Set ℝ}
    (hC : Involutive C) (hI : Involutive I) (hCfree : ∀ x ∈ S, C x ≠ x)
    (hEfix : ∀ x ∈ E, I x = x) (hBfix : ∀ x ∈ B, I x = x)
    (hFix : ∀ x ∈ S, I x = x → x ∈ E ∪ B)
    (he : IsOpen E) (hEB : Disjoint E B) (hB : B.Finite)
    (hES : E ⊆ S) (hSK : S ⊆ K) (hK : IsCompact K)
    (hFS : MapsTo (I ∘ C) S S) (a : Atlas (I ∘ C) S E B J)
    {x : ℝ} (hx : x ∈ E \ exceptional (I ∘ C) E B) :
    let F := I ∘ C
    let W := E \ exceptional F E B
    let U := connectedComponentIn W x
    ∃ n : ℕ, ∃ g : ℝ ≃ᵢ ℝ, (∀ z ∈ U, First F E B n z (g z)) ∧
      g '' U = connectedComponentIn W (g x) ∧
      U ≠ connectedComponentIn W (g x) := by
  let F := I ∘ C
  let W := E \ exceptional F E B
  let U := connectedComponentIn W x
  have xU : x ∈ U := mem_connectedComponentIn hx
  obtain ⟨n,g,hF,hGW,hGV⟩ := component_return hC hI hEfix hBfix he hEB hB hES hSK hK hFS a hx
  let V := connectedComponentIn W (g x)
  have gxU : g x ∈ g '' U := ⟨x,xU,rfl⟩
  have gy : g x ∈ W := hGW gxU
  have gxV : g x ∈ V := hGV gxU
  obtain ⟨m,f,hF',_,hFU'⟩ := component_return hC hI hEfix hBfix he hEB hB hES hSK hK hFS a gy
  have hrev (z : ℝ) (hz : z ∈ U) : First F E B n (g z) z :=
    (hF z hz).reverse hC hI hEfix hBfix
  obtain ⟨_,heq⟩ := first_unique (hF' (g x) gxV) (hrev x xU)
  have hFU : f '' V ⊆ U := by
    change f '' V ⊆ connectedComponentIn W (f (g x)) at hFU'
    rwa [heq] at hFU'
  have gr (z : ℝ) (hz : z ∈ V) : g (f z) = z := (first_unique
    (hF (f z) (hFU ⟨z,hz,rfl⟩)) ((hF' z hz).reverse hC hI hEfix hBfix)).2
  have surj : g '' U = V := subset_antisymm hGV fun z hz => ⟨f z,hFU ⟨z,hz,rfl⟩,gr z hz⟩
  refine ⟨n,g,hF,surj,?_⟩
  intro hself
  have hmaps : MapsTo g U U := fun z hz => hself.ge (hGV ⟨z,hz,rfl⟩)
  have inv (z : ℝ) (hz : z ∈ U) : g (g z) = z :=
    (first_unique (hF (g z) (hmaps hz)) (hrev z hz)).2
  obtain ⟨z,hz,hgz⟩ := interval_involution_has_fixed (isConnected_connectedComponentIn_iff.mpr hx)
    g.continuous.continuousOn hmaps inv
  have hzW : z ∈ W := connectedComponentIn_subset W x hz
  exact (hF z hz).ne_within hC hI hCfree hEfix hFix hFS (hES hzW.1) hgz.symm

#print axioms component_pairing
end RegularPolygonJordan.Return
-- END ReturnPairing
