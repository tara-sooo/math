import CurvedDudeney.Alpha.Disk
import CurvedDudeney.Eta

/-! Exact count refinements of actual Jordan dissections. No polygonal or
boundary-measure assumption is used. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan
open Set CurvedDudeney

/-- Any two closed Jordan pieces of the plane are carried onto each other by a
single ambient homeomorphism. The particular homeomorphism need not be rigid. -/
theorem ambientEquivalence {A B : Set Plane} (a : IsJordanPiece A) (b : IsJordanPiece B) :
    ∃ H : Plane ≃ₜ Plane, H '' A = B := by
  obtain ⟨C, hC, rfl⟩ := a
  obtain ⟨D, hD, rfl⟩ := b
  obtain ⟨eC⟩ := (Alpha.jordanCurve_iff_upstream.mp hC).modelCurve_homeomorph
  obtain ⟨eD⟩ := (Alpha.jordanCurve_iff_upstream.mp hD).modelCurve_homeomorph
  let e := eC.symm.trans eD
  obtain ⟨H, hH⟩ := Alpha.extend_boundary hC hD e
  have E : H '' C = D := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show H x = (e ⟨x, hx⟩ : Plane) from hH ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hp
      let z := e.symm ⟨p, hp⟩
      refine ⟨z, z.property, (hH z).trans ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  exact ⟨H, by rw [image_union, Alpha.homeomorph_image_inside, E]⟩

private theorem smallPoint {x : ℝ} (hx : x ^ 2 < 1) :
    Eta.point x 0 ∈ interior Alpha.unitDisk := by
  apply interior_mono Metric.ball_subset_closedBall (s := Metric.ball (0 : Plane) 1)
  rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right]
  have h := EuclideanSpace.real_norm_sq_eq (Eta.point x 0)
  rw [Fin.sum_univ_two] at h
  simp only [Eta.point_zero, Eta.point_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h
  nlinarith

/-- An arbitrary given closed Jordan disk can be cut in two, with exact union
and disjoint ambient interiors. The reference cut is a Euclidean diameter;
only its homeomorphic image inside the given piece is used. -/
theorem splitJordan {A : Set Plane} (hA : IsJordanPiece A) :
    ∃ B C : Set Plane, IsJordanPiece B ∧ IsJordanPiece C ∧ B ∪ C = A ∧
      Disjoint (interior B) (interior C) := by
  let B := Alpha.unitDisk ∩ Eta.lo 1 0 0
  let C := Alpha.unitDisk ∩ Eta.hi 1 0 0
  have hB : IsJordanPiece B := by
    apply Eta.convexJordan _ ((convex_closedBall (0 : Plane) 1).inter (Eta.lo_convex _ _ _))
      ((isCompact_closedBall _ _).inter_right (Eta.lo_closed _ _ _))
    refine ⟨Eta.point (-(1/2)) 0, ?_⟩
    rw [interior_inter]
    exact ⟨smallPoint (by norm_num), Eta.lo_interior _ _ _ _ (by norm_num [Eta.lin])⟩
  have hC : IsJordanPiece C := by
    apply Eta.convexJordan _ ((convex_closedBall (0 : Plane) 1).inter (Eta.hi_convex _ _ _))
      ((isCompact_closedBall _ _).inter_right (Eta.hi_closed _ _ _))
    refine ⟨Eta.point (1/2) 0, ?_⟩
    rw [interior_inter]
    exact ⟨smallPoint (by norm_num), Eta.hi_interior _ _ _ _ (by norm_num [Eta.lin])⟩
  have hU : B ∪ C = Alpha.unitDisk := by
    ext p
    change (_ ∧ Eta.lin 1 0 p ≤ 0) ∨ (_ ∧ 0 ≤ Eta.lin 1 0 p) ↔ _
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_total (Eta.lin 1 0 p) 0).imp (fun t => ⟨h, t⟩) (fun t => ⟨h, t⟩)⟩
  have hD : Disjoint (interior B) (interior C) :=
    (Eta.opposite_interiors 1 0 0 (Or.inl one_ne_zero)).mono
      (interior_mono inter_subset_right) (interior_mono inter_subset_right)
  obtain ⟨H, hH⟩ := ambientEquivalence Alpha.unitDisk_piece hA
  refine ⟨H '' B, H '' C, Alpha.jordanPiece_image H hB, Alpha.jordanPiece_image H hC,
    by rw [← image_union, hU, hH], ?_⟩
  rw [← H.image_interior, ← H.image_interior]
  exact (Set.disjoint_image_iff H.injective).mpr hD

#print axioms splitJordan
end RegularJordan
