import CurvedDudeney.TaggedProjection
import CurvedDudeney.Delta.Visibility

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Delta
open Set
open scoped BigOperators

/-- Saturated residual points cannot lie on a selected carrier, and any
point neither selected nor residual is unmarked in both placements. -/
theorem unmarked_off_saturation {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (p : IntrinsicPoint D)
    (hs : ¬ Beta.Selected F p) (hr : p ∉ F.residual) :
    ¬ Beta.Marked I p := by
  intro hm
  have hseed : p ∈ F.seed := (S.seedsExact p).2 ⟨hm, hs⟩
  exact hr (F.seedIncluded hseed)

theorem off_saturation_not_actualMark {D : Three} {I : Incidence D}
    {F : Skeleton I} (J : IncidenceGeometry I) (S : Beta.SkeletonCertificate F)
    (p : IntrinsicPoint D) (c : Placement)
    (hs : ¬ Beta.Selected F p) (hr : p ∉ F.residual) :
    ¬ ActualMark D c (physical c p) := by
  intro hm
  exact unmarked_off_saturation S p hs hr ⟨c, (J.markExact c p).2 hm⟩

/-- Saturation propagates to every nonselected actual contact, not just
ordinary points. This is the closure used in the finite-gap argument. -/
theorem residual_contact_closed {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) {p q : IntrinsicPoint D}
    (hp : p ∈ F.residual) (h : Beta.ResidualContact F p q) :
    q ∈ F.residual := by
  obtain ⟨a, ha, hpath⟩ := (S.residualExact p).1 hp
  exact (S.residualExact q).2 ⟨a, ha, hpath.tail h⟩

theorem residual_not_selected {D : Three} {I : Incidence D} {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (p : IntrinsicPoint D)
    (hp : p ∈ F.residual) : ¬ Beta.Selected F p := by
  obtain ⟨a, ha, hpath⟩ := (S.residualExact p).1 hp
  induction hpath with
  | refl => exact ((S.seedsExact a).1 ha).2
  | tail _ h _ => exact h.2.1

/-- All genuine passes are actual interior triples; retained flat angles
and virtual sites are not counted by this inclusion. -/
theorem genuinePass_subset_triples {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (J : IncidenceGeometry I) (P : RetainedProvenance B G O) (c : Placement) :
    G.genuinePass c ⊆ J.triples c := by
  intro x hx
  exact (J.tripleExact c x).2 ((P.genuinePassExact c x).1 hx).1

theorem genuinePass_card_le {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (J : IncidenceGeometry I) (P : RetainedProvenance B G O) (c : Placement) :
    (G.genuinePass c).card ≤ I.interiorTriples c := by
  rw [J.tripleCountExact]
  exact Finset.card_le_card (genuinePass_subset_triples J P c)

/-- The incidence budget alone gives three; score cancellation below
is needed to exclude the last case. -/
theorem genuinePass_total_le_three {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (J : IncidenceGeometry I) (P : RetainedProvenance B G O) :
    (G.genuinePass .source).card + (G.genuinePass .target).card ≤ 3 := by
  have ht := genuinePass_card_le J P .source
  have hs := genuinePass_card_le J P .target
  have h1 := I.sourceTriples
  have h2 := I.targetTriples
  omega

/-- Angle units pi/6, as in R3 section 3.1. -/
def angleScore (x : ℝ) : ℤ :=
  if x = 2 ∨ x = 8 then 1 else if x = 4 ∨ x = 10 then -1 else 0

private theorem score_of_exchange (x y : ℝ)
    (hp : (x = 2 ∨ x = 8) ↔ (y = 4 ∨ y = 10))
    (hn : (x = 4 ∨ x = 10) ↔ (y = 2 ∨ y = 8)) :
    angleScore x + angleScore y = 0 := by
  have hd : ¬ ((x = 2 ∨ x = 8) ∧ (x = 4 ∨ x = 10)) := by
    rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> linarith
  by_cases hxp : x = 2 ∨ x = 8
  · have hxn : ¬ (x = 4 ∨ x = 10) := fun h => hd ⟨hxp,h⟩
    have hyn := hp.mp hxp
    have hyp : ¬ (y = 2 ∨ y = 8) := fun h => hxn (hn.mpr h)
    unfold angleScore
    rw [if_pos hxp, if_neg hyp, if_pos hyn]
    decide
  · by_cases hxn : x = 4 ∨ x = 10
    · have hyp := hn.mp hxn
      unfold angleScore
      rw [if_neg hxp, if_pos hxn, if_pos hyp]
      decide
    · have hyp : ¬ (y = 2 ∨ y = 8) := fun h => hxn (hn.mpr h)
      have hyn : ¬ (y = 4 ∨ y = 10) := fun h => hxp (hp.mpr h)
      unfold angleScore
      rw [if_neg hxp, if_neg hxn, if_neg hyp, if_neg hyn]
      decide

theorem angleScore_pair_six (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : x + y = 6) : angleScore x + angleScore y = 0 := by
  apply score_of_exchange
  · constructor
    · rintro (h' | h')
      · left; linarith
      · exfalso; linarith
    · rintro (h' | h')
      · left; linarith
      · exfalso; linarith
  · constructor
    · rintro (h' | h')
      · left; linarith
      · exfalso; linarith
    · rintro (h' | h')
      · left; linarith
      · exfalso; linarith

theorem angleScore_pair_twelve (x y : ℝ) (_hx : 0 < x) (_hy : 0 < y)
    (h : x + y = 12) : angleScore x + angleScore y = 0 := by
  apply score_of_exchange
  · constructor
    · rintro (h' | h')
      · right; linarith
      · left; linarith
    · rintro (h' | h')
      · right; linarith
      · left; linarith
  · constructor
    · rintro (h' | h')
      · right; linarith
      · left; linarith
    · rintro (h' | h')
      · right; linarith
      · left; linarith

/-- The final arithmetic step for the pass bound. The score estimates
are local-geometric obligations, not an assumption of the desired bound. -/
theorem pass_bound_of_scores (ft fs qt qs : ℕ) (T S : ℤ)
    (ht : ft ≤ qt) (hs : fs ≤ qs) (hqt : qt ≤ 1) (hqs : qs ≤ 2)
    (equalScore : T = S)
    (tri : ft = qt → qt = 1 → T = 3)
    (sq : fs = qs → qs = 2 → S ≤ 2) : ft + fs ≤ 2 := by
  by_contra hn
  have h1 : ft = qt := by omega
  have h2 : fs = qs := by omega
  have h3 : qt = 1 := by omega
  have h4 : qs = 2 := by omega
  have a := tri h1 h3
  have b := sq h2 h4
  omega

/-- At an artificial site a retained angle cannot be pi. In particular
the angle-pi class is retained at actual sites, distinct from passes
which are omitted owners on selected carriers. -/
theorem flat_corner_actual {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O) (c : Placement) (e : Fin G.edgeCount)
    (h : P.angle e = Real.pi) :
    P.artificial c (G.site c e true) = false := by
  cases hA : P.artificial c (G.site c e true) with
  | false => rfl
  | true => exact False.elim (P.virtualNonflat c e hA h)

/-- Use the actual one-owner cycle and one source leaf per owner to
discharge the reachability premise of the first-round rank lemma. -/
theorem rank_visible_from_actual {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : RetainedProvenance B G O)
    (rank : (c : Placement) → Fin (G.siteCount c) → ℕ)
    (zeroAlongEdge : ∀ c i,
      rank c (G.site c i false) = 0 ↔ rank c (G.site c i true) = 0)
    (zeroAcross : ∀ i b,
      rank .source (G.site .source i b) = 0 ↔ rank .target (G.site .target i b) = 0)
    (sourceLeaf : ∀ i : Fin 3, ∃ e, G.owner e = i ∧
      O.twin (.source,e) = (.source,e))
    (allTreeDirections : (∀ c i b, rank c (G.site c i b) = 0) →
      Zeta.DirectionControl Zeta.realCyclotomic G)
    (rawProjection : ∀ h : Zeta.DirectionControl Zeta.realCyclotomic G,
      Nonempty (ProjectionProvenance P Zeta.realCyclotomic h)) :
    ∃ (e : Occurrence G) (b : Bool), O.twin e = e ∧
      0 < rank e.1 (G.site e.1 e.2 b) := by
  have hreach : ∀ i, ∃ j,
      O.twin (.source,j) = (.source,j) ∧
      Relation.ReflTransGen (fun a b : Fin G.edgeCount => G.next a = b) j i := by
    intro i
    obtain ⟨e, he, hf⟩ := sourceLeaf (G.owner i)
    exact ⟨e, hf, P.oneOwnerCycle e i he⟩
  exact rank_visible_of_projection G O Zeta.realCyclotomic rank P.siteCorner
    zeroAlongEdge zeroAcross hreach allTreeDirections (fun h => by
      obtain ⟨A⟩ := rawProjection h
      exact projection_contradiction_certified Zeta.realCyclotomic_obstruction A)

end CurvedDudeney.Delta
