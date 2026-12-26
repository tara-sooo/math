import RegularJordan.HexArea
import PortedPolygonal.Chunk001

/-! Only areas of the actual **convex hosts** occur. Reuse the upstream
unit right triangle, square volume and determinant calculations instead
of an area additivity assumption for old wild-curved pieces. -/
set_option autoImplicit false
noncomputable section
namespace RegularJordan.UnitFrames
open Set MeasureTheory PolygonDissection.ProblemArea
open scoped ENNReal

def aff (c u v : P) : P →ᵃ[ℝ] P :=
  (AffineEquiv.constVAdd ℝ P c).toAffineMap.comp (linearColumns u v).toAffineMap

theorem aff_apply (c u v z : P) :
    aff c u v z = c + (z.1*u.1+z.2*v.1,z.1*u.2+z.2*v.2) := rfl

theorem aff_volume (c u v : P) (S : Set P) :
    volume ((aff c u v) '' S) =
      ENNReal.ofReal |u.1*v.2-v.1*u.2| * volume S := by
  letI : Measure.IsAddHaarMeasure (volume : Measure P) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  have he : (aff c u v) '' S =
      (fun p : P => c+p) '' ((linearColumns u v) '' S) := by rw [image_image]; rfl
  rw [he,image_add_left,measure_preimage_add,Measure.addHaar_image_linearMap,det_columns]

theorem frame_image (c u : ℂ) (n : ℕ) :
    frame c u n = aff (xy c) (xy u) (-u.im,u.re) '' normalized n := by
  rw [normalized,AffineMap.image_convexHull,← Set.range_comp]
  unfold frame
  congr 1
  apply congrArg Set.range
  funext i
  apply Prod.ext <;> simp [aff_apply,base,xy,Complex.mul_re,Complex.mul_im] <;> ring

theorem frame_volume (c u : ℂ) (n : ℕ) :
    volume (frame c u n) = ENNReal.ofReal (‖u‖^2) * volume (normalized n) := by
  rw [frame_image,aff_volume]
  have det : u.re*u.re-(-u.im)*u.im = ‖u‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  change ENNReal.ofReal |u.re*u.re-(-u.im)*u.im| * _ = _
  rw [det,abs_of_nonneg (sq_nonneg _)]

theorem normalized3_hull :
    normalized 3=convexHull ℝ ({(1,0),(-1/2,h/2),(-1/2,-h/2)}:Set P) := by
  rw [normalized,points3]
  congr 1
  ext z
  simp
  tauto

theorem triangular_volume (p q r : P) :
    volume (convexHull ℝ ({p,q,r} : Set P)) = ENNReal.ofReal
      (|(q-p).1*(r-p).2-(r-p).1*(q-p).2| / 2) := by
  have he : aff p (q-p) (r-p) '' unitRight = convexHull ℝ ({p,q,r} : Set P) := by
    rw [← unitRight_hull,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
    have hp : aff p (q-p) (r-p) (0,0) = p := by
      apply Prod.ext <;> simp [aff_apply]
    have hq : aff p (q-p) (r-p) (1,0) = q := by
      apply Prod.ext <;> simp [aff_apply]
    have hr : aff p (q-p) (r-p) (0,1) = r := by
      apply Prod.ext <;> simp [aff_apply]
    rw [hp,hq,hr]
  have hu : volume unitRight=ENNReal.ofReal (1/2:ℝ) := by
    simpa only [area,planeVolume_eq_volume] using unitRight_volume
  rw [← he,aff_volume,hu,← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

theorem area3 : volume (normalized 3) = ENNReal.ofReal (3*h/4) := by
  rw [normalized3_hull,triangular_volume]
  congr 1
  dsimp
  rw [abs_of_nonneg (by nlinarith [hpos])]
  ring

theorem normalized4_hull :
    normalized 4 = convexHull ℝ ({(1,0),(0,1),(-1,0),(0,-1)} : Set P) := by
  rw [normalized,points4]
  congr 1
  ext z
  simp
  tauto

theorem unit_square_hull : PolygonDissection.ProblemStatement.square 1 =
    convexHull ℝ ({(0,0),(1,0),(1,1),(0,1)} : Set P) := by
  have he : ({(0,0),(1,0),(1,1),(0,1)} : Set P) =
      ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ) := by
    ext ⟨x,y⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_prod,Prod.mk.injEq]
    tauto
  rw [he,convexHull_prod,convexHull_pair,segment_eq_Icc (by norm_num : (0:ℝ)≤1)]
  ext p
  change (0≤p.1 ∧ p.1≤1 ∧ 0≤p.2 ∧ p.2≤1) ↔ (0≤p.1 ∧ p.1≤1) ∧ 0≤p.2 ∧ p.2≤1
  tauto

theorem area4 : volume (normalized 4) = ENNReal.ofReal 2 := by
  have he : aff (1,0) (-1,1) (-1,-1) '' PolygonDissection.ProblemStatement.square 1 =
      normalized 4 := by
    rw [unit_square_hull,AffineMap.image_convexHull,normalized4_hull]
    congr 1
    norm_num [aff_apply,image_insert_eq,image_singleton]
  have hu : volume (PolygonDissection.ProblemStatement.square 1)=ENNReal.ofReal (1:ℝ) := by
    simpa only [area,planeVolume_eq_volume,one_pow] using square_volume 1 (by norm_num)
  rw [← he,aff_volume,hu]
  norm_num

#print axioms frame_volume
#print axioms area3
#print axioms area4
end RegularJordan.UnitFrames
