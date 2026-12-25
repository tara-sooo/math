import Schoenflies.Line
import Schoenflies.PolyPath
import Mathlib.Topology.Baire.Lemmas

/-! # Ordinary points of a concrete finite straight-edge drawing

After every polygonal path has been broken at its finitely many corners,
all nondistinguished points of the drawing actually have a ball in which
the graph is a whole straight line. This is proved from compactness of
the other segments and the explicit continuous longitudinal coordinate,
not assumed as a local straightness hypothesis of the dissection.
-/
noncomputable section
open Set Metric Schoenflies
namespace CurvedJ3.PolyReplace

/-- The real linear functional defining a line of direction `d`. -/
def lineFunctional (d : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := Schoenflies.Plane.det d
  map_add' x y := by simp only [Plane.det,PiLp.add_apply]; ring
  map_smul' t x := by simp only [Plane.det,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem mem_line_functional {a b x : Plane} (h : a ≠ b) :
    x ∈ Plane.line a b ↔ lineFunctional (b-a) x = lineFunctional (b-a) a := by
  rw [Plane.mem_line_iff_det_eq_zero h]
  change lineFunctional (b-a) (x-a) = 0 ↔ _
  rw [map_sub,sub_eq_zero]

/-- A single finite primitive segment containing `x` in its open part
and no other segment through `x` gives the actual linear neighborhood
used to prove the two-sided coverage test. -/
theorem finite_segments_local_line {E : Type*} [Finite E] (a b : E → Plane)
    (e : E) (hab : a e ≠ b e) {x : Plane} (hx : x ∈ openSegment ℝ (a e) (b e))
    (hh : ∀ j, j ≠ e → x ∉ segment ℝ (a j) (b j)) :
    ∃ r > 0, ∀ y ∈ ball x r, y ∈ ⋃ j, segment ℝ (a j) (b j) ↔
      lineFunctional (b e-a e) y = lineFunctional (b e-a e) x := by
  let A := a e
  let B := b e
  let other := ⋃ j : {j : E // j ≠ e}, segment ℝ (a j.val) (b j.val)
  have hother : IsClosed other := isClosed_iUnion_of_finite fun _ => (isCompact_segment _ _).isClosed
  have hxother : x ∉ other := by
    rintro ho
    obtain ⟨j,hj⟩ := mem_iUnion.mp ho
    exact hh j j.property hj
  obtain ⟨t,ht,hxt⟩ := (openSegment_eq_image_lineMap (𝕜:=ℝ) (a e) (b e)) ▸ hx
  have hxL : x ∈ Plane.line A B := ⟨_,hxt⟩
  have hxc : Plane.lineCoord A B x ∈ Ioo (0:ℝ) 1 := by
    rw [← hxt,Plane.lineCoord_lineMap hab]; exact ht
  let U := otherᶜ ∩ (Plane.lineCoord A B ⁻¹' Ioo 0 1)
  have hU : IsOpen U := hother.isOpen_compl.inter (isOpen_Ioo.preimage (Plane.continuous_lineCoord A B))
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU x ⟨hxother,hxc⟩
  refine ⟨r,hr,?_⟩
  intro y hy
  have hU' := hB hy
  have hv : lineFunctional (B-A) x = lineFunctional (B-A) A := (mem_line_functional hab).mp hxL
  constructor
  · intro hg
    obtain ⟨j,hj⟩ := mem_iUnion.mp hg
    by_cases hh' : j=e
    · subst j
      rw [segment_eq_image_lineMap] at hj
      obtain ⟨v,_,hv'⟩ := hj
      exact ((mem_line_functional hab).mp ⟨v,hv'⟩).trans hv.symm
    · exact (hU'.1 (mem_iUnion.mpr ⟨⟨j,hh'⟩,hj⟩)).elim
  · intro h
    have hl : y ∈ Plane.line A B := (mem_line_functional hab).mpr (h.trans hv)
    apply mem_iUnion.mpr
    refine ⟨e,?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨Plane.lineCoord A B y,⟨hU'.2.1.le,hU'.2.2.le⟩,Plane.lineMap_lineCoord hl⟩

/-- When the finite graph is obtained as the union of the closed disks'
frontiers, its complement is dense. No area-zero assumption or
rectifiability proof is needed. -/
theorem dense_off_closed_frontiers {X I : Type*} [TopologicalSpace X] [BaireSpace X]
    [Countable I] (A : I → Set X) (hc : ∀ i, IsClosed (A i)) :
    Dense (⋃ i, frontier (A i))ᶜ := by
  rw [compl_iUnion]
  exact dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc i)))

end CurvedJ3.PolyReplace
#print axioms CurvedJ3.PolyReplace.finite_segments_local_line
#print axioms CurvedJ3.PolyReplace.dense_off_closed_frontiers
