import CurvedDudeney.Eta.EnumerationFree.Geometry
import CurvedDudeney.Alpha.Incidence

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Eta
open Set

theorem plane_dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]

theorem nonneg_eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x^2=y^2) : x=y := by
  have hz : (x-y)*(x+y)=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hz with h | h <;> linarith

theorem nonneg_le_of_sq_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x^2 ≤ y^2) : x ≤ y := by
  by_contra! H
  have hz := mul_pos (sub_pos.mpr H) (show 0<x+y by linarith)
  nlinarith only [he,hz]

/-- All three vertex charts use the two length-two edges of the original
triangle, in a fixed order. The same quadratic form describes each chart. -/
def cornerChart (k : Fin 3) (u v : ℝ) : Plane :=
  if k.val=0 then point (2*u+v) (h*v)
  else if k.val=1 then point (2-2*u-v) (h*v)
  else point (1-u+v) (h*(1-u-v))

@[simp] theorem cornerChart_origin (k : Fin 3) :
    cornerChart k 0 0 = Alpha.triangleCorner k := by
  ext j
  fin_cases k <;> fin_cases j <;> norm_num [cornerChart, Alpha.triangleCorner, h]

theorem cornerChart_mem (k : Fin 3) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ 1) :
    cornerChart k u v ∈ triangle := by
  have h0 := mul_nonneg (Real.sqrt_nonneg 3) hu
  have h1 := mul_nonneg (Real.sqrt_nonneg 3) hv
  have h2 := mul_nonneg (Real.sqrt_nonneg 3) (show 0 ≤ 1-u-v by linarith)
  fin_cases k <;> norm_num [cornerChart,triangle,h]
  all_goals repeat' apply And.intro
  all_goals nlinarith only [hu,hv,hs,h0,h1,h2]

theorem cornerChart_surj (k : Fin 3) (p : Plane) (hp : p∈triangle) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p=cornerChart k u v := by
  change 0 ≤ p 1 ∧ p 1 ≤ h*p 0 ∧ p 1 ≤ h*(2-p 0) at hp
  let w := p 1/h
  have hwh : h*w=p 1 := by
    dsimp [w]
    rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt h_pos)]
  have hw : 0 ≤ w := div_nonneg hp.1 h_pos.le
  have hwl : w ≤ p 0 := (div_le_iff₀ h_pos).mpr (by linarith only [hp.2.1])
  have hwr : w ≤ 2-p 0 := (div_le_iff₀ h_pos).mpr (by linarith only [hp.2.2])
  fin_cases k
  · refine ⟨(p 0-w)/2,w,by linarith,hw,by linarith,?_⟩
    ext j
    fin_cases j
    · norm_num [cornerChart]
      ring
    · simpa [cornerChart] using hwh.symm
  · refine ⟨(2-p 0-w)/2,w,by linarith,hw,by linarith,?_⟩
    ext j
    fin_cases j
    · norm_num [cornerChart]
      ring
    · simpa [cornerChart] using hwh.symm
  · refine ⟨(2-p 0-w)/2,(p 0-w)/2,by linarith,by linarith,by linarith,?_⟩
    ext j
    fin_cases j
    · norm_num [cornerChart]
      ring
    · have hw' : 1-(2-p 0-w)/2-(p 0-w)/2=w := by ring
      simpa [cornerChart,hw'] using hwh.symm

theorem cornerChart_dist_sq (k : Fin 3) (u v s t : ℝ) :
    dist (cornerChart k u v) (cornerChart k s t)^2 =
      4*((u-s)^2+(u-s)*(v-t)+(v-t)^2) := by
  rw [plane_dist_sq]
  have h1 := congrArg (fun z : ℝ => z*(v-t)^2) h_sq
  have h2 := congrArg (fun z : ℝ => z*((u-s)+(v-t))^2) h_sq
  fin_cases k <;> norm_num [cornerChart] <;> nlinarith only [h1,h2]

theorem cornerChart_origin_dist_sq (k : Fin 3) (u v : ℝ) :
    dist (Alpha.triangleCorner k) (cornerChart k u v)^2 =
      4*(u^2+u*v+v^2) := by
  have he := cornerChart_dist_sq k 0 0 u v
  rw [cornerChart_origin] at he
  nlinarith only [he]

theorem cornerChart_ray_dist (k : Fin 3) (r : ℝ) (hr : 0 ≤ r) :
    dist (Alpha.triangleCorner k) (cornerChart k r 0)=2*r ∧
      dist (Alpha.triangleCorner k) (cornerChart k 0 r)=2*r := by
  constructor
  · apply nonneg_eq_of_sq_eq dist_nonneg (by positivity)
    nlinarith only [cornerChart_origin_dist_sq k r 0]
  · apply nonneg_eq_of_sq_eq dist_nonneg (by positivity)
    nlinarith only [cornerChart_origin_dist_sq k 0 r]

/-- The sixty-degree cone estimate is obtained directly from the
positive barycentric coordinates. This avoids invoking angle branches,
trigonometric inverses or any boundary regularity. -/
theorem triangle_corner_cone (k : Fin 3) {p q : Plane}
    (hp : p∈triangle) (hq : q∈triangle) :
    dist p q ^ 2 ≤ dist (Alpha.triangleCorner k) p ^ 2 +
      dist (Alpha.triangleCorner k) q ^ 2 -
      dist (Alpha.triangleCorner k) p * dist (Alpha.triangleCorner k) q := by
  obtain ⟨u,v,hu,hv,_,rfl⟩ := cornerChart_surj k p hp
  obtain ⟨s,t,hs,ht,_,rfl⟩ := cornerChart_surj k q hq
  have hp' : dist (Alpha.triangleCorner k) (cornerChart k u v) ≤ 2*(u+v) := by
    apply nonneg_le_of_sq_le dist_nonneg (by positivity)
    nlinarith only [cornerChart_origin_dist_sq k u v,mul_nonneg hu hv]
  have hq' : dist (Alpha.triangleCorner k) (cornerChart k s t) ≤ 2*(s+t) := by
    apply nonneg_le_of_sq_le dist_nonneg (by positivity)
    nlinarith only [cornerChart_origin_dist_sq k s t,mul_nonneg hs ht]
  have hm := mul_le_mul hp' hq' dist_nonneg (show 0 ≤ 2*(u+v) by positivity)
  nlinarith only [hm,cornerChart_dist_sq k u v s t,
    cornerChart_origin_dist_sq k u v,cornerChart_origin_dist_sq k s t,
    mul_nonneg hu hs,mul_nonneg hv ht]

theorem square_diameter_eq_second {s : ℝ} {p q : Plane}
    (hp : p∈square s) (hq : q∈square s)
    (he : dist p q ^ 2=2*s^2) :
    (p 1=0 ∧ q 1=s) ∨ (p 1=s ∧ q 1=0) := by
  change 0 ≤ p 0 ∧ p 0 ≤ s ∧ 0 ≤ p 1 ∧ p 1 ≤ s at hp
  change 0 ≤ q 0 ∧ q 0 ≤ s ∧ 0 ≤ q 1 ∧ q 1 ≤ s at hq
  have h0 : (p 0-q 0)^2 ≤ s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s-(p 0-q 0) by linarith [hp.1, hp.2.1, hq.1, hq.2.1])
      (show 0 ≤ s+(p 0-q 0) by linarith [hp.1, hp.2.1, hq.1, hq.2.1])]
  have h1 : (p 1-q 1)^2 ≤ s^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s-(p 1-q 1) by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2])
      (show 0 ≤ s+(p 1-q 1) by linarith [hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2])]
  rw [plane_dist_sq] at he
  exact interval_diameter_eq hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2 (by linarith)

theorem interval_diagonal_projection {s x y z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ s)
    (hxy : (x=0 ∧ y=s) ∨ (x=s ∧ y=0)) :
    (y-z)^2=(x-y)^2+(x-z)^2-2*s*|x-z| := by
  rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring

theorem plane_dist_le_l1 (p z : Plane) :
    dist p z ≤ |p 0-z 0|+|p 1-z 1| := by
  apply nonneg_le_of_sq_le dist_nonneg (by positivity)
  nlinarith only [plane_dist_sq p z, sq_abs (p 0-z 0),sq_abs (p 1-z 1),
    mul_nonneg (abs_nonneg (p 0-z 0)) (abs_nonneg (p 1-z 1))]

/-- Projection onto the diagonal from its corner: the coordinate
absolute-value sum dominates the Euclidean length. -/
theorem square_diagonal_projection {s : ℝ} (hs : 0<s) {p q z : Plane}
    (hp : p∈square s) (hq : q∈square s) (hz : z∈square s)
    (hd : dist p q ^ 2=2*s^2) :
    dist q z ^ 2 ≤ dist p q ^ 2+dist p z ^ 2-2*s*dist p z := by
  have h0 := square_diameter_eq_first hp hq hd
  have h1 := square_diameter_eq_second hp hq hd
  change 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s at hz
  have ha := interval_diagonal_projection hz.1 hz.2.1 h0
  have hb := interval_diagonal_projection hz.2.2.1 hz.2.2.2 h1
  have hl := mul_le_mul_of_nonneg_left (plane_dist_le_l1 p z)
    (show 0 ≤ 2*s by positivity)
  nlinarith only [plane_dist_sq p q,plane_dist_sq p z,plane_dist_sq q z,ha,hb,hl]

/-- A unique closed owner of a vertex contains a whole relative
neighborhood in the triangle, by finite closedness and exact coverage. -/
theorem triangle_tip_owner_neighborhood (D : Three) (k i : Fin 3)
    (ho : ∀ j, Alpha.triangleCorner k ∈ D.pieces j ↔ j=i) :
    ∃ r : ℝ, 0<r ∧ triangle ∩ Metric.ball (Alpha.triangleCorner k) r ⊆ D.pieces i := by
  let B : Set Plane := ⋃ j : {j : Fin 3 // j≠i}, D.pieces j.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => Alpha.placedClosed D .source j.val
  have htip : Alpha.triangleCorner k ∈ Bᶜ := by
    intro hmem
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    exact j.property ((ho j.val).mp hj)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl _ htip
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (D.sourceCover.ge hz.1)
  by_cases hji : j=i
  · simpa [hji] using hj
  · exact False.elim ((hball hz.2) (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩))

theorem placed_source_subset_triangle (D : Three) (i : Fin 3) :
    D.pieces i ⊆ triangle := by
  intro p hp
  exact D.sourceCover.le (mem_iUnion.mpr ⟨i,hp⟩)

theorem motion_piece_mem_square (D : Three) (i : Fin 3) {p : Plane}
    (hp : p∈D.pieces i) : D.motion i p∈square equalAreaSide :=
  D.targetCover.le (mem_iUnion.mpr ⟨i,⟨p,hp,rfl⟩⟩)

/-- The coincident-apex case, using actual points on both short source
side rays; arbitrary Jordan boundaries are allowed. -/
theorem coincident_tip_diagonal_impossible (D : Three) (k i : Fin 3)
    (ho : ∀ j, Alpha.triangleCorner k∈D.pieces j ↔ j=i)
    {q : Plane} (hq : q∈D.pieces i)
    (hd : dist (D.motion i (Alpha.triangleCorner k)) (D.motion i q)^2 =
      2*equalAreaSide^2) : False := by
  obtain ⟨u,v,hu,hv,hs,hqchart⟩ := cornerChart_surj k q (placed_source_subset_triangle D i hq)
  obtain ⟨ρ,hρ,hball⟩ := triangle_tip_owner_neighborhood D k i ho
  let r : ℝ := min (ρ/4) (1/2)
  have hr : 0<r := lt_min (by positivity) (by norm_num)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hrρ : 2*r<ρ := by
    have he : r ≤ ρ/4 := min_le_left _ _
    linarith
  obtain ⟨ha,hb⟩ := cornerChart_ray_dist k r hr.le
  have hpa : cornerChart k r 0∈D.pieces i := by
    apply hball
    refine ⟨cornerChart_mem k r 0 hr.le (by norm_num) (by linarith),?_⟩
    rw [Metric.mem_ball,dist_comm,ha]
    exact hrρ
  have hpb : cornerChart k 0 r∈D.pieces i := by
    apply hball
    refine ⟨cornerChart_mem k 0 r (by norm_num) hr.le (by linarith),?_⟩
    rw [Metric.mem_ball,dist_comm,hb]
    exact hrρ
  have hop := (ho i).mpr rfl
  have ha' := square_diagonal_projection (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
    (motion_piece_mem_square D i hop) (motion_piece_mem_square D i hq)
    (motion_piece_mem_square D i hpa) hd
  have hb' := square_diagonal_projection (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
    (motion_piece_mem_square D i hop) (motion_piece_mem_square D i hq)
    (motion_piece_mem_square D i hpb) hd
  simp only [(D.motion i).isometry.dist_eq] at ha' hb' hd
  rw [ha,hqchart] at ha'
  rw [hb,hqchart] at hb'
  rw [hqchart] at hd
  change dist (cornerChart k u v) (cornerChart k r 0) ^ 2 ≤
    dist (Alpha.triangleCorner k) (cornerChart k u v) ^ 2 + (2*r)^2 - 2*equalAreaSide*(2*r) at ha'
  change dist (cornerChart k u v) (cornerChart k 0 r) ^ 2 ≤
    dist (Alpha.triangleCorner k) (cornerChart k u v) ^ 2 + (2*r)^2 - 2*equalAreaSide*(2*r) at hb'
  have hleft : equalAreaSide ≤ 2*u+v := by
    by_contra! H
    nlinarith only [ha',cornerChart_origin_dist_sq k u v,cornerChart_dist_sq k u v r 0,
      mul_pos hr (sub_pos.mpr H)]
  have hright : equalAreaSide ≤ u+2*v := by
    by_contra! H
    nlinarith only [hb',cornerChart_origin_dist_sq k u v,cornerChart_dist_sq k u v 0 r,
      mul_pos hr (sub_pos.mpr H)]
  exact coincident_apex_barycentric_impossible u v hu hv hs hleft hright
    (by linarith only [hd,cornerChart_origin_dist_sq k u v])

/-- R4 §3.3: no actual owner can contain opposite square vertices.
The noncoincident and both coincident cases are proved separately. -/
theorem noOppositeSquareCorners : NoOppositeSquareCorners := by
  intro D i p q hp hq hd
  change p∈D.motion i '' D.pieces i at hp
  change q∈D.motion i '' D.pieces i at hq
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  obtain ⟨e,he⟩ := Alpha.triangleCorners_unique D
  let k := e.symm i
  have ho : ∀ j, Alpha.triangleCorner k∈D.pieces j ↔ j=i := by
    intro j
    simpa [k] using he k j
  have hop := (ho i).mpr rfl
  by_cases hpo : Alpha.triangleCorner k=p
  · subst p
    exact coincident_tip_diagonal_impossible D k i ho hq hd
  by_cases hqo : Alpha.triangleCorner k=q
  · subst q
    exact coincident_tip_diagonal_impossible D k i ho hp (by rw [dist_comm]; exact hd)
  have hcone := triangle_corner_cone k (placed_source_subset_triangle D i hp)
    (placed_source_subset_triangle D i hq)
  apply square_diameter_cone_impossible
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
    (motion_piece_mem_square D i hop) (motion_piece_mem_square D i hp)
    (motion_piece_mem_square D i hq)
    (fun h => hpo ((D.motion i).injective h))
    (fun h => hqo ((D.motion i).injective h)) hd
  simpa only [(D.motion i).isometry.dist_eq] using hcone

#print axioms noOppositeSquareCorners
#print axioms coincident_tip_diagonal_impossible

end CurvedDudeney.Eta
