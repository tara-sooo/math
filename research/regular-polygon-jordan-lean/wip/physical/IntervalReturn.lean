import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Function
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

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
  obtain ⟨N,_,hf,hn⟩ := Metric.finite_cover_balls_of_compact hK (e := r/2) (half_pos hr)
  have near (i : ℕ) : ∃ c ∈ N, dist (g i x) c < r/2 := by
    simpa only [mem_iUnion,Metric.mem_ball] using hn (hc i)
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

