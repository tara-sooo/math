import RegularJordan.JordanReduction
import RegularJordan.SideScales
import RegularJordan.FrameArea
import JordanDissection.PolygonalVolume

/-! Actual equal-area Euclidean regular hosts supply the concrete side
inequalities used by the triangular residual tables, including arbitrary
centers and starting radius vectors. No old piece area appears. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UnitFrames
open Set MeasureTheory JordanDissection.PolygonalCoordinates
open scoped ENNReal

theorem frame_of_host (c u : ℂ) (n : ℕ) : coords '' host c u n = frame c u n := by
  rw [host,coords_convexHull,← Set.range_comp]
  rfl

theorem host_volume (c u : ℂ) (n : ℕ) :
    volume (host c u n) = ENNReal.ofReal (‖u‖^2)*volume (normalized n) := by
  rw [← volume_coords_image (host c u n),frame_of_host,frame_volume]

theorem from_actual_34 (c u d v : ℂ) (hu : u≠0) (hv : v≠0)
    (eq : EqualPositiveArea (host c u 3) (host d v 4)) :
    side v 4 < side u 3 ∧ side u 3 < 2*side v 4 := by
  have hvv := eq.2
  rw [host_volume,host_volume,area3,area4,
    ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)] at hvv
  apply triangle_square_scales hu hv
  have h := congrArg ENNReal.toReal hvv
  rwa [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (by nlinarith [hpos])),
       ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (by norm_num))] at h

theorem from_actual_36 (c u d v : ℂ) (hu : u≠0) (hv : v≠0)
    (eq : EqualPositiveArea (host c u 3) (host d v 6)) : 2*side v 6 < side u 3 := by
  have hvv := eq.2
  rw [host_volume,host_volume,area3] at hvv
  have strict := ENNReal.mul_lt_mul_left
    ((ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hv))).ne') ENNReal.ofReal_ne_top hex_area_gt
  rw [mul_comm (ENNReal.ofReal h),mul_comm (volume (normalized 6)),← hvv,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)] at strict
  apply triangle_hex_scales hu hv
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (sq_nonneg _) hpos.le)).mp strict

#print axioms from_actual_34
#print axioms from_actual_36
end RegularJordan.UnitFrames
