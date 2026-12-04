import CurvedDudeney.Alpha.Budget
import CurvedDudeney.StraightClosure

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set
open scoped Classical

private theorem triangle_not_interior_bottom (p : Plane) (hp : p 1 = 0) :
    p ∉ interior triangle := by
  intro hi
  let f : ℝ → Plane := fun t => p - t • Schoenflies.Plane.mk 0 1
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior triangle) := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior triangle := by simpa [f] using hi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have ht : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  have hmem : f (ε/2) ∈ triangle := interior_subset (hball ht)
  have hneg : 0 ≤ f (ε/2) 1 := hmem.1
  simp [f,PiLp.sub_apply,PiLp.smul_apply,hp] at hneg
  linarith

private theorem triangle_not_interior_side (p : Plane) (hp : p 1 = Real.sqrt 3 * p 0) :
    p ∉ interior triangle := by
  intro hi
  let f : ℝ → Plane := fun t => p + t • Schoenflies.Plane.mk 0 1
  have hf : Continuous f := by unfold f; fun_prop
  have ho : IsOpen (f ⁻¹' interior triangle) := isOpen_interior.preimage hf
  have h0 : (0 : ℝ) ∈ f ⁻¹' interior triangle := by simpa [f] using hi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have ht : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  have hmem : f (ε/2) ∈ triangle := interior_subset (hball ht)
  have hneg : f (ε/2) 1 ≤ Real.sqrt 3 * f (ε/2) 0 := hmem.2.1
  simp [f,PiLp.add_apply,PiLp.smul_apply,hp] at hneg
  linarith

theorem triangleCorner_frontier_general (i : Fin 3) :
    triangleCorner i ∈ frontier triangle := by
  refine ⟨subset_closure (triangleCorner_mem i),?_⟩
  fin_cases i
  · exact triangle_not_interior_bottom _ (by simp [triangleCorner])
  · exact triangle_not_interior_bottom _ (by simp [triangleCorner])
  · exact triangle_not_interior_side _ (by simp [triangleCorner])

theorem triangleCorner_frontier (_D : Three) (i : Fin 3) :
    triangleCorner i ∈ frontier triangle :=
  triangleCorner_frontier_general i

/-- Since there are exactly three pieces, each original corner has just
one owner, and the three owners are all different. -/
theorem triangleCorners_unique (D : Three) :
    ∃ o : Fin 3 ≃ Fin 3, ∀ i j, triangleCorner i ∈ D.pieces j ↔ j = o i := by
  have hcov (i : Fin 3) : ∃ j, triangleCorner i ∈ D.pieces j :=
    mem_iUnion.mp (D.sourceCover.ge (triangleCorner_mem i))
  choose o ho using hcov
  have hinj : Function.Injective o := by
    intro i j h
    by_contra hn
    exact distinct_corners_distinct_owners D hn (ho i) (by rw [h]; exact ho j)
  have hsurj := Finite.surjective_of_injective hinj
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective o ⟨hinj,hsurj⟩
  refine ⟨e,?_⟩
  intro i j
  constructor
  · intro hij
    obtain ⟨k,hk⟩ := hsurj j
    by_cases hik : i = k
    · subst k
      exact hk.symm
    · exact (distinct_corners_distinct_owners D hik hij (by rw [← hk]; exact ho k)).elim
  · intro h
    change j = o i at h
    subst j
    exact ho i

theorem triangleCorner_not_junction (D : Three) (i : Fin 3) :
    ¬ ExteriorJunction D .source (triangleCorner i) := by
  intro h
  obtain ⟨o,ho⟩ := triangleCorners_unique D
  have hs : actualOwners D .source (triangleCorner i) ⊆ {o i} := by
    intro j hj
    rw [Finset.mem_singleton]
    exact (ho i j).mp ((actualOwners_at_outer h.1 j).mp hj)
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  have hh := h.2
  omega

/-- A connected subarc of the outer boundary with no junction points has
a single actual owner. The proof uses a finite closed cover. -/
theorem outer_arc_one_owner {D : Three} {c : Placement} {A : Set Plane}
    (hA : IsConnected A) (hs : A ⊆ frontier (outerRegion c))
    (hn : ∀ x ∈ A, ¬ ExteriorJunction D c x) :
    ∃ i, A ⊆ D.placed c i := by
  obtain ⟨x,hx⟩ := hA.nonempty
  have hxX : x ∈ outerRegion c :=
    (outerClosed D c).closure_eq.le (frontier_subset_closure (hs hx))
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((placedCover D c).ge hxX)
  let B : Set Plane := ⋃ j : {j : Fin 3 // j ≠ i}, D.placed c j.val
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun j => placedClosed D c j.val
  have hcov : A ⊆ D.placed c i ∪ B := by
    intro y hy
    have hyX : y ∈ outerRegion c :=
      (outerClosed D c).closure_eq.le (frontier_subset_closure (hs hy))
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((placedCover D c).ge hyX)
    by_cases he : j = i
    · subst j
      exact Or.inl hj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  refine ⟨i,?_⟩
  intro y hy
  by_contra hny
  have hyB := (hcov hy).resolve_left hny
  obtain ⟨z,hz,hzi,hzB⟩ := isPreconnected_closed_iff.mp hA.isPreconnected
    (D.placed c i) B (placedClosed D c i) hBc hcov ⟨x,hx,hi⟩ ⟨y,hy,hyB⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzB
  have hoi := (actualOwners_at_outer (hs hz) i).mpr hzi
  have hoj := (actualOwners_at_outer (hs hz) j.val).mpr hj
  have hsub : ({i,j.val} : Finset (Fin 3)) ⊆ actualOwners D c z := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hoi
    · exact hoj
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair j.property.symm] at hc
  exact hn z hz ⟨hs hz,hc⟩

/-- Two interior second-cut endpoints would leave only the two first-cut
points as exterior junctions. The two intervening connected outer arcs
cannot carry three different corner owners. -/
theorem sourceTriples_le_one (D : Three) (T : TwoCuts triangle (D.placed .source)) :
    (actualTripleFinset (D := D) (c := .source) T).card ≤ 1 := by
  classical
  by_contra hn
  have hc := actualTripleFinset_card_le_two (D := D) (c := .source) T
  have hc' : (actualTripleFinset (D := D) (c := .source) T).card = 2 := by omega
  have hsub : actualTripleFinset (D := D) (c := .source) T ⊆ secondEndpoints T := by
    rw [actualTripleFinset_eq (D := D) (c := .source) T]
    exact Finset.filter_subset _ _
  have he : actualTripleFinset (D := D) (c := .source) T = secondEndpoints T :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc',secondEndpoints_card])
  have hF : outerSecondEndpoints (D := D) (c := .source) T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : x ∈ secondEndpoints T ∧ x ∈ frontier triangle := by
      simpa only [outerSecondEndpoints,Finset.mem_filter,outerRegion] using hx
    have htr := (actualTripleFinset_exact (D := D) (c := .source) T x).mp (he.ge hx'.1)
    exact hx'.2.2 htr.1
  have hJ : actualJunctionFinset (D := D) (c := .source) T = firstEndpoints T := by
    rw [actualJunctionFinset_eq (D := D) (c := .source) T,hF,Finset.union_empty]
    rfl
  let p := T.first.cut.arc.start
  let q := T.first.cut.arc.finish
  have hC := (jordanPieceTopology _ (outerRegion_jordan D .source)).2.2.2.2
  obtain ⟨A,B,hA,hB,hcov,_⟩ := (jordanCurve_iff_upstream.mp hC).two_arcs
    T.first.cut.startOn T.first.cut.finishOn (arc_start_ne_finish T.first.cut.arc)
  let U := A \ {p,q}
  let V := B \ {p,q}
  have hU : IsConnected U := hA.isConnected_diff
  have hV : IsConnected V := hB.isConnected_diff
  have hUs : U ⊆ frontier triangle := sdiff_subset.trans (subset_union_left.trans hcov.le)
  have hVs : V ⊆ frontier triangle := sdiff_subset.trans (subset_union_right.trans hcov.le)
  have hnot (S : Set Plane) (hS : S ⊆ ({p,q} : Set Plane)ᶜ) (x : Plane) (hx : x ∈ S) :
      ¬ ExteriorJunction D .source x := by
    intro hj
    have hmem := (actualJunctionFinset_exact (D := D) (c := .source) T x).mpr hj
    rw [hJ] at hmem
    exact hS hx (by simpa only [firstEndpoints,Finset.mem_insert,Finset.mem_singleton,
      mem_insert_iff,mem_singleton_iff] using hmem)
  obtain ⟨i,hi⟩ := outer_arc_one_owner (D := D) (c := .source) hU hUs (hnot U (sdiff_subset_compl A {p,q}))
  obtain ⟨j,hj⟩ := outer_arc_one_owner (D := D) (c := .source) hV hVs (hnot V (sdiff_subset_compl B {p,q}))
  have hcorner (k : Fin 3) : triangleCorner k ∈ U ∪ V := by
    have hz := triangleCorner_frontier D k
    have hne : triangleCorner k ∉ ({p,q} : Set Plane) := by
      intro h
      have hm : triangleCorner k ∈ firstEndpoints T := by
        simpa only [firstEndpoints,Finset.mem_insert,Finset.mem_singleton,
          mem_insert_iff,mem_singleton_iff] using h
      exact triangleCorner_not_junction D k ((actualJunctionFinset_exact (D := D) (c := .source) T _).mp (hJ.ge hm))
    rcases hcov.ge hz with ha | hb
    · exact Or.inl ⟨ha,hne⟩
    · exact Or.inr ⟨hb,hne⟩
  let f : Fin 3 → Bool := fun k => if triangleCorner k ∈ U then false else true
  have hinj : Function.Injective f := by
    intro k l heq
    by_contra hkl
    by_cases hk : triangleCorner k ∈ U <;> by_cases hl : triangleCorner l ∈ U
    · exact distinct_corners_distinct_owners D hkl (hi hk) (hi hl)
    · simp [f,hk,hl] at heq
    · simp [f,hk,hl] at heq
    · exact distinct_corners_distinct_owners D hkl
        (hj ((hcorner k).resolve_left hk)) (hj ((hcorner l).resolve_left hl))
  have hcard := Fintype.card_le_of_injective f hinj
  norm_num at hcard

/-- Actual finite data for both placements, with the true endpoint budget.
No SectorFamily is postulated in this construction. -/
def actualIncidence (D : Three)
    (S : TwoCuts triangle (D.placed .source))
    (T : TwoCuts (square equalAreaSide) (D.placed .target)) : Incidence D where
  source := S
  target := T
  marks c i := match c with
    | .source => actualMarkFinset (D := D) (c := .source) S i
    | .target => actualMarkFinset (D := D) (c := .target) T i
  portCount c := match c with
    | .source => actualPortCount (D := D) (c := .source) S
    | .target => actualPortCount (D := D) (c := .target) T
  interiorTriples c := match c with
    | .source => (actualTripleFinset (D := D) (c := .source) S).card
    | .target => (actualTripleFinset (D := D) (c := .target) T).card
  budget c := by
    cases c
    · exact actualIncidence_budget (D := D) (c := .source) S
    · exact actualIncidence_budget (D := D) (c := .target) T
  sourceTriples := sourceTriples_le_one D S
  targetTriples := actualTripleFinset_card_le_two (D := D) (c := .target) T

theorem actualIncidence_cutExtraction : CutExtraction := by
  intro D
  obtain ⟨S⟩ := actualTwoCuts D .source
  obtain ⟨T⟩ := actualTwoCuts D .target
  exact ⟨actualIncidence D S T⟩

/-- All non-sector fields of the geometric incidence certificate come
from the actual cuts. The only explicit remaining input is the local
sector theorem, not a preconstructed incidence record. -/
def actualIncidenceGeometry_of_sectors (D : Three)
    (S : TwoCuts triangle (D.placed .source))
    (T : TwoCuts (square equalAreaSide) (D.placed .target))
    (sectors : ∀ c x, (actualOwners D c x).Nonempty →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → Nonempty (SectorFamily D c x r)) :
    IncidenceGeometry (actualIncidence D S T) where
  junctions c := match c with
    | .source => actualJunctionFinset (D := D) (c := .source) S
    | .target => actualJunctionFinset (D := D) (c := .target) T
  triples c := match c with
    | .source => actualTripleFinset (D := D) (c := .source) S
    | .target => actualTripleFinset (D := D) (c := .target) T
  junctionExact c x := by
    cases c
    · exact actualJunctionFinset_exact (D := D) (c := .source) S x
    · exact actualJunctionFinset_exact (D := D) (c := .target) T x
  tripleExact c x := by
    cases c
    · exact actualTripleFinset_exact (D := D) (c := .source) S x
    · exact actualTripleFinset_exact (D := D) (c := .target) T x
  portExact c := by cases c <;> rfl
  tripleCountExact c := by cases c <;> rfl
  markedBoundary c i := by
    cases c
    · exact actualMarkFinset_boundary (D := D) (c := .source) S i
    · exact actualMarkFinset_boundary (D := D) (c := .target) T i
  markExact c p := by
    cases c
    · exact actualMarkFinset_exact (D := D) (c := .source) S p
    · exact actualMarkFinset_exact (D := D) (c := .target) T p
  actualBoundary := Alpha.actualBoundary
  allPlacedBoundary := Alpha.allPlacedBoundary
  localUnique := localUnique_of_markExact (by
    intro c p
    cases c
    · exact actualMarkFinset_exact (D := D) (c := .source) S p
    · exact actualMarkFinset_exact (D := D) (c := .target) T p)
  sectors := sectors

/-- Only the actual coherent local-sector theorem remains as an explicit
input; the cuts and all incidence fields are constructed here. -/
theorem certifiedCutExtraction_of_sectors (H : LocalSectorConstruction) :
    CertifiedCutExtraction := by
  intro D
  obtain ⟨S⟩ := actualTwoCuts D .source
  obtain ⟨T⟩ := actualTwoCuts D .target
  exact ⟨actualIncidence D S T, ⟨actualIncidenceGeometry_of_sectors D S T (H D)⟩⟩

#print axioms sourceTriples_le_one
#print axioms actualIncidence_cutExtraction
#print axioms actualIncidenceGeometry_of_sectors

end CurvedDudeney.Alpha
