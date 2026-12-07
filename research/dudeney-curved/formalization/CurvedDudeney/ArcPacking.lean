import CurvedDudeney.Beta.RoundTwoFinite
import CurvedDudeney.StraightClosure
import CurvedDudeney.Alpha.Extraction

/-! General compact arc and Jordan curve lemmas. The historical Beta
namespace is retained for source compatibility; this module has no
dependency on Beta.EnumerationFree, RoundTwo or Gamma. -/
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/-- A subarc with both ends of its containing arc fills that arc.
This uses only the compact interval chart. -/
theorem arc_eq_of_contained_endpoints (a b : Arc)
    (hsub : a.carrier ⊆ b.carrier) (hs : b.start ∈ a.carrier)
    (ht : b.finish ∈ a.carrier) : a.carrier = b.carrier := by
  obtain ⟨l, r, _, he⟩ := arc_interval_of_containment b a hsub
  rw [he] at hs ht
  obtain ⟨s, hs, hse⟩ := hs
  obtain ⟨t, ht, hte⟩ := ht
  have hs0 : s = parameterZero := b.injective hse
  have ht1 : t = parameterOne := b.injective hte
  have hl : l = parameterZero := le_antisymm (hs0 ▸ hs.1) (parameterZero_le l)
  have hr : r = parameterOne := le_antisymm (parameter_le_one r) (ht1 ▸ ht.2)
  rw [he, hl, hr]
  apply Set.Subset.antisymm
  · rintro x ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · rintro x ⟨u, rfl⟩
    exact ⟨u, ⟨parameterZero_le u, parameter_le_one u⟩, rfl⟩

/-- The open part is dense in the entire actual compact arc. -/
theorem closure_arcOpen (a : Arc) : closure (arcOpen a) = a.carrier := by
  have hc := (Alpha.arc_upstream a).isArc.isClosed
  apply Subset.antisymm (closure_minimal (fun _ h => h.1) hc)
  intro x hx
  by_cases hs : x = a.start
  · exact hs.symm ▸ (Alpha.arc_upstream a).left_mem_closure_diff
  by_cases ht : x = a.finish
  · exact ht.symm ▸ (Alpha.arc_upstream a).right_mem_closure_diff
  exact subset_closure ⟨hx, by simpa only [mem_insert_iff, mem_singleton_iff, not_or] using And.intro hs ht⟩

/-- A connected subset avoiding the two cuts is on one side of a
two-arc cover. The open ambient complements need only be disjoint
relative to the subset. -/
theorem preconnected_avoids_two_cuts {C A B T : Set Plane} {p q : Plane}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = C)
    (hmeet : A ∩ B = {p, q}) (hT : IsPreconnected T)
    (hsub : T ⊆ C) (havoid : ∀ x ∈ T, x ∉ ({p, q} : Set Plane)) :
    T ⊆ A ∨ T ⊆ B := by
  have hdis (x : Plane) (hx : x ∈ T) : ¬ (x ∈ A ∧ x ∈ B) :=
    fun h => havoid x hx (hmeet ▸ h)
  by_cases h : T ⊆ A
  · exact Or.inl h
  · right
    by_contra hn
    obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp h
    obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hn
    have hcov : T ⊆ Aᶜ ∪ Bᶜ := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inr (fun hzB => hdis z hz ⟨hzA, hzB⟩)
      · exact Or.inl hzA
    obtain ⟨z, hz, hzA, hzB⟩ :=
      hT Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hcov ⟨x, hx, hxA⟩ ⟨y, hy, hyB⟩
    have h := hsub hz
    rw [← hcover] at h
    exact h.elim hzA hzB

/-- Any actual subarc of a Jordan circle is one of the two closed
arcs determined by its endpoints. Its open part is relatively open. -/
theorem arcOpen_relative_jordan {C : Set Plane} (hC : IsJordanCurve C)
    (a : Arc) (hsub : a.carrier ⊆ C) :
    ∃ U : Set Plane, IsOpen U ∧ arcOpen a = C ∩ U := by
  obtain ⟨A, B, hA, hB, hcov, hmeet⟩ :=
    (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs
      (hsub (arcEnd_mem a false)) (hsub (arcEnd_mem a true))
      (Alpha.arc_start_ne_finish a)
  change A ∩ B = {a.start, a.finish} at hmeet
  have hs := preconnected_avoids_two_cuts hA.isArc.isClosed hB.isArc.isClosed
    hcov hmeet (Alpha.arc_upstream a).isPreconnected_diff
    (fun _ h => hsub h.1) (fun _ h => h.2)
  have cover (X : Set Plane) (hX : Schoenflies.IsArcBetween X a.start a.finish)
      (hh : arcOpen a ⊆ X) : a.carrier = X := by
    obtain ⟨b, hb, hbs, hbt⟩ := Alpha.arc_of_upstream hX
    have hcl := closure_minimal hh hX.isArc.isClosed
    rw [closure_arcOpen] at hcl
    have he := arc_eq_of_contained_endpoints a b (hb.symm ▸ hcl)
      (hbs.symm ▸ arcEnd_mem a false) (hbt.symm ▸ arcEnd_mem a true)
    exact he.trans hb
  rcases hs with hs | hs
  · have he := cover A hA hs
    refine ⟨Bᶜ, hB.isArc.isClosed.isOpen_compl, ?_⟩
    rw [arcOpen, he, ← hmeet, ← hcov]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
    tauto
  · have he := cover B hB hs
    refine ⟨Aᶜ, hA.isArc.isClosed.isOpen_compl, ?_⟩
    rw [arcOpen, he, ← hmeet, ← hcov]
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_union, mem_compl_iff]
    tauto

/-- An increasing self-isometry on a compact ordered arc fixes every
point. A monotone nonstationary orbit would give a uniformly separated
sequence inside a compact interval chart. -/
theorem increasing_arc_isometry_fixed_independent (a : Arc)
    (f : Plane ≃ᵢ Plane) (g : ArcParameter → ArcParameter)
    (hg : StrictMono g) (ha : ∀ t, f (a.point t) = a.point (g t)) :
    ∀ x ∈ a.carrier, f x = x := by
  -- Nested prefixes are compact; a strict inclusion of congruent compact
  -- sets is ruled out by the separated-points lemma.
  have compact_no_strict (K : Set Plane) (hc : IsCompact K)
      (F : Plane ≃ᵢ Plane) (hsub : F '' K ⊆ K) : F '' K = K := by
    apply Subset.antisymm hsub
    intro x hx
    by_contra hn
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
      (hc.image F.continuous).isClosed.isOpen_compl x hn
    let u : ℕ → Plane := Nat.rec x (fun _ y => F y)
    have hu (n : ℕ) : u n ∈ K := by
      induction n with
      | zero => exact hx
      | succ n ih => exact hsub ⟨u n, ih, rfl⟩
    have hsep : ∀ i j : ℕ, i < j → δ ≤ dist (u i) (u j) := by
      intro i
      induction i with
      | zero =>
        intro j hj
        cases j with
        | zero => omega
        | succ j =>
          by_contra! hlt
          exact (hb (show u (j+1) ∈ Metric.ball x δ by
            rw [Metric.mem_ball, dist_comm]; exact hlt)) ⟨u j, hu j, rfl⟩
      | succ i ih =>
        intro j hj
        cases j with
        | zero => omega
        | succ j =>
          change δ ≤ dist (F (u i)) (F (u j))
          rw [F.dist_eq]
          exact ih j (by omega)
    have hsep' (i j : ℕ) (hne : i ≠ j) : δ ≤ dist (u i) (u j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep i j h
      · rw [dist_comm]
        exact hsep j i h
    letI : Finite ℕ := finite_of_separated_points K hc u hu δ hδ hsep'
    exact not_finite ℕ
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  rw [ha]
  congr 1
  by_contra hn
  -- Use the forward orbit when t increases; use a compact suffix when
  -- it decreases. Strict order of g makes the corresponding image proper.
  rcases lt_or_gt_of_ne (Ne.symm hn) with h | h
  · let K := a.point '' Set.Ici t
    have hc : IsCompact K := isClosed_Ici.isCompact.image a.continuous
    have hsub : f '' K ⊆ K := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g s, h.le.trans (hg.monotone hs), (ha s).symm⟩
    have he := compact_no_strict K hc f hsub
    have hm : a.point t ∈ f '' K := he.symm ▸ (show a.point t ∈ K from ⟨t, Set.mem_Ici.mpr le_rfl, rfl⟩)
    obtain ⟨_, ⟨s, hs, rfl⟩, hf⟩ := hm
    have heq := a.injective ((ha s).symm.trans hf)
    have hle : g t ≤ g s := hg.monotone (show t ≤ s from hs)
    rw [heq] at hle
    exact (not_lt_of_ge hle) h
  · let K := a.point '' Set.Iic t
    have hc : IsCompact K := isClosed_Iic.isCompact.image a.continuous
    have hsub : f '' K ⊆ K := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨g s, (hg.monotone hs).trans h.le, (ha s).symm⟩
    have he := compact_no_strict K hc f hsub
    have hm : a.point t ∈ f '' K := he.symm ▸ (show a.point t ∈ K from ⟨t, Set.mem_Iic.mpr le_rfl, rfl⟩)
    obtain ⟨_, ⟨s, hs, rfl⟩, hf⟩ := hm
    have heq := a.injective ((ha s).symm.trans hf)
    have hle : g s ≤ g t := hg.monotone (show s ≤ t from hs)
    rw [heq] at hle
    exact (not_lt_of_ge hle) h

/-- Self-isometries of arbitrary compact arcs square to the identity on
the arc. This independent version does not import Gamma or RoundTwo. -/
theorem arc_self_isometry_square_independent (a : Arc) (f : Plane ≃ᵢ Plane)
    (hf : f '' a.carrier = a.carrier) :
    ∀ x ∈ a.carrier, f (f x) = x := by
  have hm : Set.range (fun t => f (a.point t)) ⊆ a.carrier := by
    rintro _ ⟨t, rfl⟩
    rw [← hf]
    exact ⟨a.point t, ⟨t, rfl⟩, rfl⟩
  let u := parameterMap a (fun t => f (a.point t)) hm
  have hu (t : ArcParameter) : a.point (u t) = f (a.point t) :=
    parameterMap_actual _ _ _ _
  have hui := parameterMap_injective a _ hm (f.injective.comp a.injective)
  have huc := parameterMap_continuous a _ hm (f.continuous.comp a.continuous)
  have hmono : StrictMono (fun t => u (u t)) := by
    rcases parameter_order u huc hui with h | h
    · exact fun _ _ hst => h (h hst)
    · exact fun _ _ hst => h (h hst)
  exact increasing_arc_isometry_fixed_independent a (f.trans f)
    (fun t => u (u t)) hmono (by
      intro t
      change f (f (a.point t)) = a.point (u (u t))
      rw [hu, hu])

/-- Endpoints and open parts are intrinsic to the carrier, not to the
orientation or parametrization of the chosen arc. -/
theorem arcOpen_eq_of_carrier_eq (a b : Arc) (h : a.carrier = b.carrier) :
    arcOpen a = arcOpen b := by
  let u := parameterMap b a.point h.le
  have hu (t : ArcParameter) : b.point (u t) = a.point t :=
    parameterMap_actual _ _ _ _
  have hs : Function.Surjective u := by
    intro t
    have ht : b.point t ∈ a.carrier := h.symm ▸ (show b.point t ∈ b.carrier from ⟨t, rfl⟩)
    obtain ⟨s, he⟩ := ht
    exact ⟨s, b.injective ((hu s).trans he)⟩
  have ho := parameter_order u (parameterMap_continuous b a.point h.le a.continuous)
    (parameterMap_injective b a.point h.le a.injective)
  rcases parameter_endpoints_of_surjective u hs ho with he | he
  · have h0 := hu parameterZero
    have h1 := hu parameterOne
    rw [he.1] at h0
    rw [he.2] at h1
    change b.start = a.start at h0
    change b.finish = a.finish at h1
    rw [arcOpen, arcOpen, h, h0, h1]
  · have h0 := hu parameterZero
    have h1 := hu parameterOne
    rw [he.1] at h0
    rw [he.2] at h1
    change b.finish = a.start at h0
    change b.start = a.finish at h1
    rw [arcOpen, arcOpen, h, ← h0, ← h1, Set.pair_comm]

/-- Coordinate intervals for arbitrary compact subarcs, including the
exact open part. -/
theorem arc_interval_open_of_containment (a b : Arc) (h : b.carrier ⊆ a.carrier) :
    ∃ l r : ArcParameter, l < r ∧ b.carrier = a.point '' Icc l r ∧
      arcOpen b = a.point '' Ioo l r := by
  obtain ⟨l, r, hlr, he⟩ := arc_interval_of_containment a b h
  have hc : b.carrier = (intervalSubarc a l r hlr).carrier := by
    rw [intervalSubarc_carrier, he]
  exact ⟨l, r, hlr, he, (arcOpen_eq_of_carrier_eq _ _ hc).trans
    (intervalSubarc_open a l r hlr)⟩

/-- Interior disjointness is exactly the interval-separation condition
needed by compact-chart packing. -/
theorem disjoint_arc_intervals {σ : Type*} (a : Arc) (A : σ → Arc)
    (lo hi : σ → ArcParameter) (hp : ∀ i, lo i < hi i)
    (hopen : ∀ i, arcOpen (A i) = a.point '' Ioo (lo i) (hi i))
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j))) :
    ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i := by
  intro i j hne
  by_contra! hn
  let s := max (lo i) (lo j)
  let t := min (hi i) (hi j)
  have hst : s < t := lt_min
    (max_lt_iff.mpr ⟨hp i, hn.1⟩) (max_lt_iff.mpr ⟨hn.2, hp j⟩)
  have hst' : (s : ℝ) < (t : ℝ) := hst
  let u : ArcParameter := ⟨((s : ℝ) + (t : ℝ))/2,
    ⟨by linarith [s.property.1, t.property.1],
     by linarith [s.property.2, t.property.2]⟩⟩
  have hsu : s < u := by change (s : ℝ) < ((s : ℝ)+(t : ℝ))/2; linarith
  have hut : u < t := by change ((s : ℝ)+(t : ℝ))/2 < (t : ℝ); linarith
  have hui : a.point u ∈ arcOpen (A i) := by
    rw [hopen i]
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hsu, hut.trans_le (min_le_left _ _)⟩, rfl⟩
  have huj : a.point u ∈ arcOpen (A j) := by
    rw [hopen j]
    exact ⟨u, ⟨(le_max_right _ _).trans_lt hsu, hut.trans_le (min_le_right _ _)⟩, rfl⟩
  exact Set.disjoint_left.mp (hd i j hne) hui huj

/-- In a single chart, arbitrary pairwise interior-disjoint arcs with a
positive lower bound on a witnessed diameter form a finite family. -/
theorem finite_large_arcs_in_chart {σ : Type*} (a : Arc) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ a.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hsize : ∀ i, ∃ x ∈ (A i).carrier, ∃ y ∈ (A i).carrier, δ ≤ dist x y) :
    Finite σ := by
  classical
  choose lo hi hp hc hopen using fun i => arc_interval_open_of_containment a (A i) (hsub i)
  have hsep := disjoint_arc_intervals a A lo hi hp hopen hd
  have hall : Set.univ ⊆ {i | ∃ s t : ArcParameter,
      lo i ≤ s ∧ s ≤ hi i ∧ lo i ≤ t ∧ t ≤ hi i ∧ δ ≤ dist (a.point s) (a.point t)} := by
    intro i _
    obtain ⟨x, hx, y, hy, hxy⟩ := hsize i
    rw [hc i] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨s, t, hs.1, hs.2, ht.1, ht.2, hxy⟩
  exact Set.finite_univ_iff.mp ((finite_large_interval_images a lo hi hsep δ hδ).subset hall)

/-- If every member of a disjoint family contains the same point, a
single chart suffices to prove finiteness (including arc endpoints). -/
theorem finite_arcs_at_point_in_chart {σ : Type*} (a : Arc) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ a.carrier)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (x : Plane) (hx : ∀ i, x ∈ (A i).carrier) : Finite σ := by
  classical
  by_cases he : Nonempty σ
  · obtain ⟨i⟩ := he
    obtain ⟨t, ht⟩ := hsub i (hx i)
    choose lo hi hp hc hopen using fun i => arc_interval_open_of_containment a (A i) (hsub i)
    have hsep := disjoint_arc_intervals a A lo hi hp hopen hd
    have hfinite := finite_intervals_at_mark
      (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ))
      (fun i => hp i) (fun i j hij => hsep i j hij) (t : ℝ)
    have hall : Set.univ ⊆ {i | (lo i : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (hi i : ℝ)} := by
      intro j _
      have hj := hx j
      rw [hc j] at hj
      obtain ⟨u, hu, heq⟩ := hj
      have hut := a.injective (heq.trans ht.symm)
      exact hut ▸ hu
    exact Set.finite_univ_iff.mp (hfinite.subset hall)
  · letI : IsEmpty σ := not_nonempty_iff.mp he
    infer_instance

/-- Globalization to an arbitrary Jordan curve. An arc not contained in
one of the two compact charts must contain one of the two chart cuts in
its open part. Each cut belongs to at most one disjoint open arc.
This argument works without a rectifiable parametrization. -/
theorem finite_arc_family_of_chart_finite {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc)
    (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (hlocal : ∀ a : Arc, {i | (A i).carrier ⊆ a.carrier}.Finite) :
    Finite σ := by
  classical
  by_cases he : Nonempty σ
  · obtain ⟨i⟩ := he
    let p := (A i).start
    let q := (A i).finish
    obtain ⟨P, Q, hP, hQ, hcov, hmeet⟩ :=
      (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs
        (hsub i (arcEnd_mem (A i) false)) (hsub i (arcEnd_mem (A i) true))
        (Alpha.arc_start_ne_finish (A i))
    obtain ⟨b, hb, _, _⟩ := Alpha.arc_of_upstream hP
    obtain ⟨d, hd', _, _⟩ := Alpha.arc_of_upstream hQ
    have hp : {j | p ∈ arcOpen (A j)}.Finite := by
      apply Set.Subsingleton.finite
      intro j hj k hk
      by_contra hn
      exact Set.disjoint_left.mp (hd j k hn) hj hk
    have hq : {j | q ∈ arcOpen (A j)}.Finite := by
      apply Set.Subsingleton.finite
      intro j hj k hk
      by_contra hn
      exact Set.disjoint_left.mp (hd j k hn) hj hk
    have hfin := ((hlocal b).union (hlocal d)).union (hp.union hq)
    apply Set.finite_univ_iff.mp
    apply hfin.subset
    intro j _
    by_cases hpj : p ∈ arcOpen (A j)
    · exact Or.inr (Or.inl hpj)
    by_cases hqj : q ∈ arcOpen (A j)
    · exact Or.inr (Or.inr hqj)
    have hav : ∀ x ∈ arcOpen (A j), x ∉ ({p,q} : Set Plane) := by
      intro x hx h
      simp only [mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h
      · exact hpj (h ▸ hx)
      · exact hqj (h ▸ hx)
    have hside := preconnected_avoids_two_cuts hP.isArc.isClosed hQ.isArc.isClosed
      hcov hmeet (Alpha.arc_upstream (A j)).isPreconnected_diff
      (fun _ h => hsub j h.1) hav
    left
    rcases hside with h | h
    · left
      change (A j).carrier ⊆ b.carrier
      rw [hb, ← closure_arcOpen]
      exact closure_minimal h hP.isArc.isClosed
    · right
      change (A j).carrier ⊆ d.carrier
      rw [hd', ← closure_arcOpen]
      exact closure_minimal h hQ.isArc.isClosed
  · letI : IsEmpty σ := not_nonempty_iff.mp he
    infer_instance

/-- Global diameter packing for disjoint open arcs of a Jordan curve,
with no assumption on the length, tangent, or measure of the curve. -/
theorem finite_large_arcs_in_jordan {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc) (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (δ : ℝ) (hδ : 0 < δ)
    (hsize : ∀ i, ∃ x ∈ (A i).carrier, ∃ y ∈ (A i).carrier, δ ≤ dist x y) :
    Finite σ := by
  apply finite_arc_family_of_chart_finite hC A hsub hd
  intro a
  let W := {i | (A i).carrier ⊆ a.carrier}
  change Finite W
  exact finite_large_arcs_in_chart a (fun i : W => A i.val)
    (fun i => i.property) (fun i j h => hd i.val j.val (fun he => h (Subtype.ext he)))
    δ hδ (fun i => hsize i.val)

/-- Finitely many interior-disjoint compact arcs meet a marked point
on an arbitrary Jordan curve, even at their endpoints. -/
theorem finite_arcs_at_point_in_jordan {σ : Type*} {C : Set Plane}
    (hC : IsJordanCurve C) (A : σ → Arc) (hsub : ∀ i, (A i).carrier ⊆ C)
    (hd : ∀ i j, i ≠ j → Disjoint (arcOpen (A i)) (arcOpen (A j)))
    (x : Plane) (hx : ∀ i, x ∈ (A i).carrier) : Finite σ := by
  apply finite_arc_family_of_chart_finite hC A hsub hd
  intro a
  let W := {i | (A i).carrier ⊆ a.carrier}
  change Finite W
  exact finite_arcs_at_point_in_chart a (fun i : W => A i.val)
    (fun i => i.property) (fun i j h => hd i.val j.val (fun he => h (Subtype.ext he)))
    x (fun i => hx i.val)

/-- A closed subarc with both ends in K and its interior outside K is
exactly one connected component of the relative complement. -/
theorem arcOpen_is_component {C K : Set Plane} (hC : IsJordanCurve C)
    (a : Arc) (hsub : a.carrier ⊆ C) (hs : a.start ∈ K) (ht : a.finish ∈ K)
    (hmiss : Disjoint (arcOpen a) K) {x : Plane} (hx : x ∈ arcOpen a) :
    arcOpen a = connectedComponentIn (C \ K) x := by
  have hUsub : arcOpen a ⊆ C \ K := fun _ h =>
    ⟨hsub h.1, fun hk => Set.disjoint_left.mp hmiss h hk⟩
  have hleft := (Alpha.arc_upstream a).isPreconnected_diff.subset_connectedComponentIn hx hUsub
  apply Subset.antisymm hleft
  let T := connectedComponentIn (C \ K) x
  have hT : T ⊆ C \ K := connectedComponentIn_subset _ _
  obtain ⟨U, hU, he⟩ := arcOpen_relative_jordan hC a hsub
  have hcov : T ⊆ U ∪ a.carrierᶜ := by
    intro y hy
    by_cases hyA : y ∈ a.carrier
    · left
      have hyOpen : y ∈ arcOpen a := by
        refine ⟨hyA, ?_⟩
        intro h
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with h | h
        · exact (hT hy).2 (h.symm ▸ hs)
        · exact (hT hy).2 (h.symm ▸ ht)
      rw [he] at hyOpen
      exact hyOpen.2
    · exact Or.inr hyA
  intro y hy
  by_contra hn
  have hyU : y ∉ U := by
    intro h
    apply hn
    change y ∈ arcOpen a
    rw [he]
    exact ⟨(hT hy).1, h⟩
  have hyA : y ∈ a.carrierᶜ := (hcov hy).resolve_left hyU
  have hxU : x ∈ U := (he ▸ hx).2
  obtain ⟨z, hz, hzU, hzA⟩ :=
    (isPreconnected_connectedComponentIn (F := C \ K) (x := x))
      U a.carrierᶜ hU (Alpha.arc_upstream a).isArc.isClosed.isOpen_compl hcov
      ⟨x, hleft hx, hxU⟩ ⟨y, hy, hyA⟩
  have hzOpen : z ∈ arcOpen a := by
    rw [he]
    exact ⟨(hT hz).1, hzU⟩
  exact hzA hzOpen.1

/-- The actual bounded complementary interval in one compact chart,
not a chosen fitted arc. Its endpoints are members of the closed K. -/
theorem gap_arc_in_chart {K : Set Plane} (hK : IsClosed K) (b : Arc)
    (hs : b.start ∈ K) (ht : b.finish ∈ K) {x : Plane}
    (hx : x ∈ b.carrier) (hxK : x ∉ K) :
    ∃ a : Arc, a.carrier ⊆ b.carrier ∧ a.start ∈ K ∧ a.finish ∈ K ∧
      x ∈ arcOpen a ∧ Disjoint (arcOpen a) K := by
  let L : Set ℝ := Subtype.val '' (b.point ⁻¹' K)
  have hLc : IsCompact L :=
    (hK.preimage b.continuous).isCompact.image continuous_subtype_val
  have hLsub : L ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    exact t.property
  have hcoord (t : ArcParameter) : (t : ℝ) ∈ L ↔ b.point t ∈ K := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hst : s = t := Subtype.ext he
      exact hst ▸ hs
    · intro h
      exact ⟨t, h, rfl⟩
  have h0 : (0 : ℝ) ∈ L := ⟨parameterZero, hs, rfl⟩
  have h1 : (1 : ℝ) ∈ L := ⟨parameterOne, ht, rfl⟩
  obtain ⟨t, rfl⟩ := hx
  have htL : (t : ℝ) ∉ L := fun h => hxK ((hcoord t).mp h)
  have hlt : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => htL (h ▸ h0))
  have htr : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => htL (h.symm ▸ h1))
  obtain ⟨g, hg⟩ := intervalGap_exists hLc h0 h1 hlt htr htL
  let l : ArcParameter := ⟨g.lo, hLsub g.lo_mem⟩
  let r : ArcParameter := ⟨g.hi, hLsub g.hi_mem⟩
  let a := intervalSubarc b l r g.proper
  refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
  · change (intervalSubarc b l r g.proper).carrier ⊆ b.carrier
    rw [intervalSubarc_carrier]
    rintro _ ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · change (intervalSubarc b l r g.proper).start ∈ K
    rw [intervalSubarc_start]
    exact (hcoord l).mp g.lo_mem
  · change (intervalSubarc b l r g.proper).finish ∈ K
    rw [intervalSubarc_finish]
    exact (hcoord r).mp g.hi_mem
  · change b.point t ∈ arcOpen (intervalSubarc b l r g.proper)
    rw [intervalSubarc_open]
    exact ⟨t, hg, rfl⟩
  · apply Set.disjoint_left.mpr
    intro y hy hyK
    change y ∈ arcOpen (intervalSubarc b l r g.proper) at hy
    rw [intervalSubarc_open] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact g.empty_inside (u : ℝ) hu ((hcoord u).mpr hyK)

/-- Every gap of a closed subset with at least two points on an
arbitrary Jordan circle is the interior of an actual compact arc. -/
theorem jordan_gap_actual_arc {C K : Set Plane} (hC : IsJordanCurve C)
    (hK : IsClosed K) (hsub : K ⊆ C) {p q : Plane}
    (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q) {x : Plane} (hx : x ∈ C \ K) :
    ∃ a : Arc, a.carrier ⊆ C ∧ a.start ∈ K ∧ a.finish ∈ K ∧
      arcOpen a = connectedComponentIn (C \ K) x := by
  obtain ⟨A, B, hA, hB, hc, _⟩ :=
    (Alpha.jordanCurve_iff_upstream.mp hC).two_arcs (hsub hp) (hsub hq) hpq
  have hcover : x ∈ A ∪ B := hc.symm ▸ hx.1
  have make (P : Set Plane) (hP : Schoenflies.IsArcBetween P p q)
      (hPc : P ⊆ C) (hxP : x ∈ P) :
      ∃ a : Arc, a.carrier ⊆ C ∧ a.start ∈ K ∧ a.finish ∈ K ∧
        arcOpen a = connectedComponentIn (C \ K) x := by
    obtain ⟨b, hb, hbs, hbt⟩ := Alpha.arc_of_upstream hP
    obtain ⟨a, hab, has, hat, hxA, hmiss⟩ :=
      gap_arc_in_chart hK b (hbs.symm ▸ hp) (hbt.symm ▸ hq) (hb.symm ▸ hxP) hx.2
    have haC : a.carrier ⊆ C := hab.trans (hb.symm ▸ hPc)
    exact ⟨a, haC, has, hat, arcOpen_is_component hC a haC has hat hmiss hxA⟩
  rcases hcover with h | h
  · exact make A hA (fun _ h => hc ▸ Or.inl h) h
  · exact make B hB (fun _ h => hc ▸ Or.inr h) h

/-- The image of an arc under a prescribed global isometry, with the
actual parameter and endpoints. -/
def isometryArc (f : Plane ≃ᵢ Plane) (a : Arc) : Arc where
  point := f ∘ a.point
  continuous := f.continuous.comp a.continuous
  injective := f.injective.comp a.injective

theorem isometryArc_carrier (f : Plane ≃ᵢ Plane) (a : Arc) :
    (isometryArc f a).carrier = f '' a.carrier := by
  exact Set.range_comp f a.point

theorem isometryArc_open (f : Plane ≃ᵢ Plane) (a : Arc) :
    arcOpen (isometryArc f a) = f '' arcOpen a := by
  rw [arcOpen, isometryArc_carrier]
  change f '' a.carrier \ {f a.start, f a.finish} = f '' (a.carrier \ {a.start, a.finish})
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    intro h
    apply hn
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    exact h.imp (congrArg f) (congrArg f)
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    intro h
    apply hn
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    exact h.imp (fun he => f.injective he) (fun he => f.injective he)


end CurvedDudeney.Beta
