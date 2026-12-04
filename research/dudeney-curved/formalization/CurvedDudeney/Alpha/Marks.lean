import CurvedDudeney.Alpha.Extraction
import CurvedDudeney.Alpha.Contacts
import CurvedDudeney.Eta

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set
open scoped BigOperators

/-- The convex topology bridge already verified in the fixed base is
used here only for the two outer polygons, not for a dissection theorem. -/
theorem outerRegion_convex (c : Placement) : Convex ℝ (outerRegion c) := by
  cases c
  · change Convex ℝ triangle
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    change 0 ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 * x 0 ∧
      x 1 ≤ Real.sqrt 3 * (2 - x 0) at hx
    change 0 ≤ y 1 ∧ y 1 ≤ Real.sqrt 3 * y 0 ∧
      y 1 ≤ Real.sqrt 3 * (2 - y 0) at hy
    change 0 ≤ (a • x + b • y) 1 ∧
      (a • x + b • y) 1 ≤ Real.sqrt 3 * (a • x + b • y) 0 ∧
      (a • x + b • y) 1 ≤ Real.sqrt 3 * (2 - (a • x + b • y) 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_, ?_⟩
    · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx.2.1),
        mul_nonneg hb (sub_nonneg.mpr hy.2.1)]
    · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx.2.2),
        mul_nonneg hb (sub_nonneg.mpr hy.2.2),
        congrArg (fun t : ℝ => 2 * Real.sqrt 3 * t) hab]
  · change Convex ℝ (square equalAreaSide)
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    change 0 ≤ x 0 ∧ x 0 ≤ equalAreaSide ∧ 0 ≤ x 1 ∧ x 1 ≤ equalAreaSide at hx
    change 0 ≤ y 0 ∧ y 0 ≤ equalAreaSide ∧ 0 ≤ y 1 ∧ y 1 ≤ equalAreaSide at hy
    change 0 ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 0 ≤ equalAreaSide ∧
      0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ equalAreaSide
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_,
      add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), ?_⟩
    · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx.2.1),
        mul_nonneg hb (sub_nonneg.mpr hy.2.1),
        congrArg (fun t : ℝ => equalAreaSide * t) hab]
    · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hx.2.2.2),
        mul_nonneg hb (sub_nonneg.mpr hy.2.2.2),
        congrArg (fun t : ℝ => equalAreaSide * t) hab]

theorem outerRegion_jordan (D : Three) (c : Placement) :
    IsJordanPiece (outerRegion c) := by
  have hc : IsCompact (outerRegion c) := by
    rw [← placedCover D c]
    exact isCompact_iUnion fun i => (jordanPieceTopology _ (placedJordan D c i)).1
  have hn : (interior (outerRegion c)).Nonempty :=
    ((jordanPieceTopology _ (placedJordan D c 0)).2.1).mono
      (interior_mono (placedSubset D c 0))
  exact Eta.convexJordan _ (outerRegion_convex c) hc hn

/-- Both cut certificates are built from the same given dissection. -/
theorem actualTwoCuts (D : Three) (c : Placement) :
    Nonempty (TwoCuts (outerRegion c) (D.placed c)) :=
  twoCuts_of_partition (outerRegion_jordan D c) (placedJordan D c)
    (placedCover D c) (placedDisjoint D c)

private theorem plane_eq_mk {x : Plane} {a b : ℝ}
    (h0 : x 0 = a) (h1 : x 1 = b) : x = Schoenflies.Plane.mk a b := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem finite_outerCorners (c : Placement) : {x | OuterCorner c x}.Finite := by
  cases c
  · refine (((Set.finite_singleton (Schoenflies.Plane.mk 1 (Real.sqrt 3))).insert
      (Schoenflies.Plane.mk 2 0)).insert (Schoenflies.Plane.mk 0 0)).subset ?_
    intro x hx
    change (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 0) ∨
      (x 0 = 1 ∧ x 1 = Real.sqrt 3) at hx
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hx with h | h | h
    · exact Or.inl (plane_eq_mk h.1 h.2)
    · exact Or.inr (Or.inl (plane_eq_mk h.1 h.2))
    · exact Or.inr (Or.inr (plane_eq_mk h.1 h.2))
  · let s := equalAreaSide
    refine ((((Set.finite_singleton (Schoenflies.Plane.mk s s)).insert
      (Schoenflies.Plane.mk s 0)).insert (Schoenflies.Plane.mk 0 s)).insert
      (Schoenflies.Plane.mk 0 0)).subset ?_
    intro x hx
    change (x 0 = 0 ∨ x 0 = s) ∧ (x 1 = 0 ∨ x 1 = s) at hx
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hx with ⟨h0 | h0,h1 | h1⟩
    · exact Or.inl (plane_eq_mk h0 h1)
    · exact Or.inr (Or.inl (plane_eq_mk h0 h1))
    · exact Or.inr (Or.inr (Or.inl (plane_eq_mk h0 h1)))
    · exact Or.inr (Or.inr (Or.inr (plane_eq_mk h0 h1)))

theorem finite_actualMarks {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) : {x | ActualMark D c x}.Finite := by
  exact (finite_outerCorners c).union
    ((finite_exteriorJunctions T).union (finite_interiorTriples T))

/-- Exact intrinsic pullback of the finite physical mark set. -/
def intrinsicMarkSet (D : Three) (c : Placement) (i : Fin 3) : Set Plane :=
  frontier (D.pieces i) ∩
    (match c with
     | .source => {x | ActualMark D c x}
     | .target => D.motion i ⁻¹' {x | ActualMark D c x})

theorem finite_intrinsicMarkSet {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (i : Fin 3) :
    (intrinsicMarkSet D c i).Finite := by
  have hf := finite_actualMarks T
  cases c
  · exact hf.subset inter_subset_right
  · exact (hf.preimage (D.motion i).injective.injOn).subset inter_subset_right

def actualMarkFinset {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (i : Fin 3) : Finset Plane :=
  (finite_intrinsicMarkSet T i).toFinset

theorem actualMarkFinset_boundary {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (i : Fin 3) :
    (↑(actualMarkFinset T i) : Set Plane) ⊆ frontier (D.pieces i) := by
  intro x hx
  have hm := (Set.Finite.mem_toFinset (finite_intrinsicMarkSet T i)).mp hx
  exact hm.1

theorem actualMarkFinset_exact {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (p : IntrinsicPoint D) :
    p.point ∈ actualMarkFinset T p.owner ↔ ActualMark D c (physical c p) := by
  rw [actualMarkFinset, Set.Finite.mem_toFinset]
  cases c <;> exact and_iff_right p.onBoundary

def actualJunctionFinset {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) : Finset Plane :=
  (finite_exteriorJunctions T).toFinset

def actualTripleFinset {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) : Finset Plane :=
  (finite_interiorTriples T).toFinset

theorem actualJunctionFinset_exact {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (x : Plane) :
    x ∈ actualJunctionFinset T ↔ ExteriorJunction D c x :=
  Set.Finite.mem_toFinset _

theorem actualTripleFinset_exact {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) (x : Plane) :
    x ∈ actualTripleFinset T ↔ InteriorTriple D c x :=
  Set.Finite.mem_toFinset _

theorem actualTripleFinset_card_le_two {D : Three} {c : Placement}
    (T : TwoCuts (outerRegion c) (D.placed c)) :
    (actualTripleFinset T).card ≤ 2 := by
  classical
  have h : actualTripleFinset T ⊆ {T.second.cut.arc.start,T.second.cut.arc.finish} := by
    intro x hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      interiorTriple_mem_second_endpoints T ((actualTripleFinset_exact T x).mp hx)
  have hcard := Finset.card_le_card h
  exact hcard.trans Finset.card_le_two

#print axioms actualTwoCuts
#print axioms actualMarkFinset_exact
#print axioms actualTripleFinset_card_le_two

end CurvedDudeney.Alpha
