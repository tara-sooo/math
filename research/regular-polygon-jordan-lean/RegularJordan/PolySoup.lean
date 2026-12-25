import RegularJordan.PolyLinear

/-!
# Regular points of an arbitrary finite segment soup

No matching subdivision, generic-position assumption, or irredundancy of
the segment list is needed. Collinear overlaps and degenerate segments
are harmless; the exceptional set is precisely controlled by the finite
endpoint and distinct-support intersection sets.
-/
noncomputable section
open Set Metric Schoenflies
namespace CurvedJ3.PolyReplace

theorem two_support_inter_finite {a b c d : Plane}
    (h : Plane.line a b ≠ Plane.line c d) :
    (Plane.line a b ∩ Plane.line c d).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra hne
  apply h
  simp only [mem_inter_iff,Plane.line_eq_affineSpan,SetLike.mem_coe] at hx hy
  rw [Plane.line_eq_affineSpan,Plane.line_eq_affineSpan]
  exact congrArg SetLike.coe ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 hne))

theorem segment_in_support (a b : Plane) : segment ℝ a b ⊆ Plane.line a b := by
  rw [segment_eq_image_lineMap]
  rintro x ⟨t,_,rfl⟩
  exact Plane.lineMap_mem_line _ _ _

theorem finite_soup_regular {E : Type*} [Finite E] (a b : E→Plane) :
    ∃ V : Set Plane, V.Finite ∧ ∀ x∈(⋃ e, segment ℝ (a e) (b e)) \ V,
      ∃ r > 0, ∃ l : Plane →ₗ[ℝ] ℝ, ∀ y ∈ ball x r,
        y ∈ (⋃ e, segment ℝ (a e) (b e)) ↔ l y = l x := by
  classical
  let L e := Plane.line (a e) (b e)
  let bad (p : E×E) : Set Plane := if L p.1=L p.2 then ∅ else L p.1 ∩ L p.2
  let V := (range a ∪ range b) ∪ ⋃ p, bad p
  have hb (p : E×E) : (bad p).Finite := by
    by_cases same : L p.1=L p.2
    · simp [bad,same]
    · simpa only [bad,if_neg same] using two_support_inter_finite same
  refine ⟨V,((finite_range a).union (finite_range b)).union (finite_iUnion hb),?_⟩
  intro x hx
  obtain ⟨e,he⟩ := mem_iUnion.mp hx.1
  have ha : a e ≠ x := fun h => hx.2 (Or.inl (Or.inl ⟨e,h⟩))
  have hb' : b e ≠ x := fun h => hx.2 (Or.inl (Or.inr ⟨e,h⟩))
  have hab : a e ≠ b e := by
    intro h
    have h' : x=b e := by simpa [h] using he
    exact hb' h'.symm
  have hc := mem_openSegment_of_ne_left_right ha hb' he
  have hxe : x∈L e := segment_in_support _ _ he
  have same (j : E) (hj : x∈segment ℝ (a j) (b j)) : L j=L e := by
    by_contra h
    apply hx.2
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨(j,e),?_⟩
    change x ∈ (if L j=L e then ∅ else L j∩L e)
    rw [if_neg h]
    exact ⟨segment_in_support _ _ hj,hxe⟩
  let other := ⋃ j : {j : E // x∉segment ℝ (a j) (b j)}, segment ℝ (a j.1) (b j.1)
  have hother : IsClosed other := isClosed_iUnion_of_finite fun _ => (isCompact_segment _ _).isClosed
  have hxother : x∉other := by
    intro ho; obtain ⟨j,hj⟩ := mem_iUnion.mp ho; exact j.property hj
  obtain ⟨t,ht,hxt⟩ := (openSegment_eq_image_lineMap (𝕜:=ℝ) (a e) (b e)) ▸ hc
  have hxc : Plane.lineCoord (a e) (b e) x ∈ Ioo (0:ℝ) 1 := by
    rw [← hxt,Plane.lineCoord_lineMap hab]; exact ht
  let U := otherᶜ ∩ (Plane.lineCoord (a e) (b e) ⁻¹' Ioo 0 1)
  have hU : IsOpen U := hother.isOpen_compl.inter
    (isOpen_Ioo.preimage (Plane.continuous_lineCoord _ _))
  obtain ⟨r,hr,hU'⟩ := Metric.isOpen_iff.mp hU x ⟨hxother,hxc⟩
  let l := lineFunctional (b e-a e)
  have hxL : l x = l (a e) := (mem_line_functional hab).mp hxe
  refine ⟨r,hr,l,?_⟩
  intro y hy
  have hUy := hU' hy
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    by_cases hs : x∈segment ℝ (a j) (b j)
    · have hL : y∈L e := (same j hs) ▸ (segment_in_support _ _ hj)
      exact ((mem_line_functional hab).mp hL).trans hxL.symm
    · exact (hUy.1 (mem_iUnion.mpr ⟨⟨j,hs⟩,hj⟩)).elim
  · intro h
    have hl := (mem_line_functional hab).mpr (h.trans hxL)
    apply mem_iUnion.mpr
    refine ⟨e,?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨Plane.lineCoord (a e) (b e) y,⟨hUy.2.1.le,hUy.2.2.le⟩,Plane.lineMap_lineCoord hl⟩

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.finite_soup_regular
