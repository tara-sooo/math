import Mathlib
import GeometricCells

/-! Finite support-line extraction for E10's actual sign arrangement.
No noncollinearity assumption on the input triangles. We use finite
exposed vertex sets (not necessarily facets), so repeated vertices are
harmless. Degenerate input hulls are pruned by the verified E10 lemma. -/
namespace DudeneyReflections.A.Round11.Frontier
open Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A nonzero real linear functional is onto, by scaling one nonzero value. -/
theorem real_functional_surjective (L : Plane →L[ℝ] ℝ) (h : L ≠ 0) :
    Function.Surjective L := by
  classical
  have hex : ∃ z : Plane, L z ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    ext z
    exact hn z
  obtain ⟨z,hz⟩ := hex
  intro a
  refine ⟨(a / L z) • z,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz]

/-- A level set is convex, so it contains the convex hull of any
vertex set on that level. -/
theorem hull_in_level (T : Finset Plane) (L : Plane →L[ℝ] ℝ) (a : ℝ)
    (h : ∀ v ∈ T, L v = a) :
    convexHull ℝ (T : Set Plane) ⊆ {x | L x = a} := by
  apply convexHull_min
  · exact h
  · exact (convex_singleton a).linear_preimage L.toLinearMap

/-- Equality in a supporting functional forces a convex combination
to use only the vertices on the exposed level. -/
theorem hull_exposed_vertices (T : Finset Plane) (x : Plane)
    (L : Plane →L[ℝ] ℝ) (hx : x ∈ convexHull ℝ (T : Set Plane))
    (hs : ∀ v ∈ T, L v ≤ L x) :
    x ∈ convexHull ℝ (↑(T.filter (fun v => L v = L x)) : Set Plane) := by
  classical
  obtain ⟨w,hw,hsum,hcomb⟩ := Finset.mem_convexHull'.mp hx
  have hmap : ∑ v ∈ T, w v * L v = L x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hcomb
  have hz : ∑ v ∈ T, w v * (L x - L v) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul,hmap,sub_self]
  have hn : ∀ v ∈ T, 0 ≤ w v * (L x - L v) :=
    fun v hv => mul_nonneg (hw v hv) (sub_nonneg.mpr (hs v hv))
  have hwzero : ∀ v ∈ T, L v ≠ L x → w v = 0 := by
    intro v hv hne
    have hle : w v * (L x-L v) ≤ ∑ u ∈ T, w u * (L x-L u) :=
      Finset.single_le_sum hn hv
    rw [hz] at hle
    have hpos : 0 < L x - L v := sub_pos.mpr (lt_of_le_of_ne (hs v hv) hne)
    by_contra h0
    exact (not_lt_of_ge hle) (mul_pos (lt_of_le_of_ne (hw v hv) (Ne.symm h0)) hpos)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w,fun v hv => hw v (Finset.mem_filter.mp hv).1,?_,?_⟩
  · rw [Finset.sum_filter,← hsum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : L v = L x
    · simp [h]
    · simp [h,hwzero v hv h]
  · calc
      (∑ v ∈ T.filter (fun v => L v = L x), w v • v) =
          ∑ v ∈ T, w v • v := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases h : L v = L x
        · simp [h]
        · simp [h,hwzero v hv h]
      _ = x := hcomb

/-- For a full-dimensional finite hull, every frontier point lies
in the hull of a finite subset that is contained in a real affine line.
The line itself may depend on the point at this stage. -/
theorem finite_hull_frontier_face (T : Finset Plane)
    (hpos : (interior (convexHull ℝ (T : Set Plane))).Nonempty)
    {x : Plane} (hx : x ∈ frontier (convexHull ℝ (T : Set Plane))) :
    ∃ S : Finset Plane, S ⊆ T ∧
      x ∈ convexHull ℝ (S : Set Plane) ∧
      ∃ (L : Plane →L[ℝ] ℝ) (a : ℝ),
        Function.Surjective L ∧ ∀ v ∈ S, L v = a := by
  classical
  have hc : IsClosed (convexHull ℝ (T : Set Plane)) :=
    (T.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hx' : x ∈ convexHull ℝ (T : Set Plane) := by
    simpa only [hc.closure_eq] using hx.1
  obtain ⟨L,hL,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ (T : Set Plane)) hx.2 hpos
  let S := T.filter (fun v => L v = L x)
  refine ⟨S,Finset.filter_subset _ _,?_,L,L x,real_functional_surjective L hL,?_⟩
  · exact hull_exposed_vertices T x L hx' (fun v hv => hs v (subset_convexHull ℝ _ hv))
  · intro v hv
    exact (Finset.mem_filter.mp hv).2

/-- All finite hulls of subsets of a fixed finite vertex set admit
a SINGLE finite family of lines covering every full-dimensional hull's frontier.
The index is a subtype of the powerset, so no arbitrary point-indexed
choice of separating hyperplanes enters the arrangement. -/
theorem finite_vertex_support_lines (T : Finset Plane) :
    ∃ (I : Type) (_ : Fintype I) (L : I → Plane →L[ℝ] ℝ) (a : I → ℝ),
      (∀ i, Function.Surjective (L i)) ∧
      ∀ S : Finset Plane, S ⊆ T →
        (interior (convexHull ℝ (S : Set Plane))).Nonempty →
        frontier (convexHull ℝ (S : Set Plane)) ⊆ ⋃ i, {x | L i x = a i} := by
  classical
  let good : Finset Plane → Prop := fun S =>
    ∃ (L : Plane →L[ℝ] ℝ) (a : ℝ),
      Function.Surjective L ∧ ∀ v ∈ S, L v = a
  let G : Finset (Finset Plane) := T.powerset.filter good
  let I := {S : Finset Plane // S ∈ G}
  have hg : ∀ i : I, good i.1 := fun i => (Finset.mem_filter.mp i.2).2
  choose L a hs hlevel using hg
  refine ⟨I,inferInstance,L,a,hs,?_⟩
  intro S hST hp x hx
  obtain ⟨U,hUS,hxU,hU⟩ := finite_hull_frontier_face S hp hx
  have hUG : U ∈ G :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUS.trans hST),hU⟩
  let i : I := ⟨U,hUG⟩
  exact mem_iUnion.mpr ⟨i,hull_in_level U (L i) (a i) (hlevel i) hxU⟩

/-- A frontier point of a finite closed union belongs to some constituent
frontier. We use only this inclusion, not equality (internal seams). -/
theorem frontier_finite_closed_union {I : Type*} [Fintype I]
    (C : I → Set Plane) (hc : ∀ i, IsClosed (C i)) :
    frontier (⋃ i,C i) ⊆ ⋃ i,frontier (C i) := by
  intro x hx
  have hclosed : IsClosed (⋃ i,C i) := isClosed_iUnion_of_finite hc
  have hx' : x ∈ ⋃ i,C i := by
    simpa only [hclosed.closure_eq] using hx.1
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  refine mem_iUnion.mpr ⟨i,subset_closure hi,?_⟩
  intro h
  exact hx.2 (interior_mono (subset_iUnion C i) h)

/-- The actual finite triangle union shape in E's AreaBridge is
covered by the same finite support lines for every owner. Empty-interior
triangles are omitted using the previously verified E10 pruning lemma,
which relies on regular closure, not an assumed nondegeneracy. -/
theorem triangle_union_frontier_lines {J : Type*} [Fintype J]
    (P : J → Set Plane) (T : J → Finset (Fin 3 → Plane))
    (hP : ∀ j, P j = ⋃ t ∈ T j, convexHull ℝ (range t))
    (hreg : ∀ j, closure (interior (P j)) = P j) :
    ∃ (I : Type) (_ : Fintype I) (L : I → Plane →L[ℝ] ℝ) (a : I → ℝ),
      (∀ i, Function.Surjective (L i)) ∧
      ∀ j, frontier (P j) ⊆ ⋃ i, {x | L i x = a i} := by
  classical
  let V : Finset Plane := Finset.univ.biUnion
    (fun j : J => (T j).biUnion (fun t => Finset.univ.image t))
  obtain ⟨I,hI,L,a,hL,hfront⟩ := finite_vertex_support_lines V
  let _ : Fintype I := hI
  refine ⟨I,hI,L,a,hL,?_⟩
  intro j
  let C : {t // t ∈ T j} → Set Plane := fun t => convexHull ℝ (range t.1)
  have hc : ∀ t, IsClosed (C t) := fun t =>
    ((Set.finite_range t.1).isCompact_convexHull ℝ).isClosed
  have hcover : (⋃ t,C t)=P j := by
    rw [hP j]
    ext x
    simp only [mem_iUnion,C]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t.1,t.2,ht⟩
    · rintro ⟨t,ht,hx⟩
      exact ⟨⟨t,ht⟩,hx⟩
  have hprune := DudeneyReflections.E.Round10.prune_closed_empty_cells
    (P j) C (hreg j) hc hcover
  rw [← hprune]
  apply (frontier_finite_closed_union (fun t : {t // (interior (C t)).Nonempty} => C t.1)
    (fun t => hc t.1)).trans
  apply iUnion_subset
  intro t
  have he : (↑(Finset.univ.image t.1.1) : Set Plane) = range t.1.1 := by
    ext x
    simp
  have hsub : Finset.univ.image t.1.1 ⊆ V := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    exact Finset.mem_biUnion.mpr ⟨t.1.1,t.1.2,hx⟩
  have hh := hfront (Finset.univ.image t.1.1) hsub
    (by rw [he]; exact t.2)
  rw [he] at hh
  exact hh


/-- Direct bridge from the finite-triangle material definition to the
verified E10 finite sign arrangement. No frontier-line hypothesis is
left in this statement. The finite cells are not yet an edge mesh. -/
theorem triangle_arrangement_owner_cover {J : Type*} [Fintype J]
    (K : Set Plane) (P : J → Set Plane) (T : J → Finset (Fin 3 → Plane))
    (hP : ∀ j, P j = ⋃ t ∈ T j, convexHull ℝ (range t))
    (hreg : ∀ j, closure (interior (P j)) = P j)
    (hc : IsCompact K) (hK : Convex ℝ K) (hkreg : closure (interior K) = K)
    (hcover : (⋃ j, P j) = K)
    (hdis : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    ∃ (I : Type) (_ : Fintype I) (L : I → Plane →L[ℝ] ℝ) (a : I → ℝ),
      (∀ i, Function.Surjective (L i)) ∧
      ∃ label : {s : I → Bool //
          (interior (DudeneyReflections.E.Round10.signCell K L a s)).Nonempty} → J,
        ∀ j, (⋃ s : {s : {s : I → Bool //
          (interior (DudeneyReflections.E.Round10.signCell K L a s)).Nonempty} //
          label s = j}, DudeneyReflections.E.Round10.signCell K L a s.1.1) = P j := by
  obtain ⟨I,hI,L,a,hL,hline⟩ := triangle_union_frontier_lines P T hP hreg
  exact ⟨I,hI,L,a,hL,
    @DudeneyReflections.E.Round10.sign_arrangement_owner_cover I J hI
      K P L a hc hK hkreg hL hreg hcover hdis hline⟩

#print axioms triangle_arrangement_owner_cover
#print axioms real_functional_surjective
#print axioms hull_in_level
#print axioms hull_exposed_vertices
#print axioms finite_hull_frontier_face
#print axioms finite_vertex_support_lines
#print axioms frontier_finite_closed_union
#print axioms triangle_union_frontier_lines
end DudeneyReflections.A.Round11.Frontier
