import CurvedDudeney.Alpha.ActualSide

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

/-- A different actual owner branch, disjoint from both of the owner's
truncated germs off the vertex, cannot exit on the open circular arc
selected by the actual interior. -/
theorem firstExit_actual_side_no_other {D : Three} {c : Placement} {x : Plane}
    {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r)
    {a : Arc} (ha : a.start = x) (haB : a.carrier ⊆ frontier (D.placed c j))
    (T : FirstExit a r)
    (hA : arcPrefix a T.parameter ∩ arcPrefix G.incoming E.parameter ⊆ {x})
    (hB : arcPrefix a T.parameter ∩ arcPrefix G.outgoing F.parameter ⊆ {x})
    {A B : Set Plane} (hAB : Schoenflies.IsCutPair (Metric.sphere x r) E.point F.point A B)
    {e : ℝ} (he : 0 < e)
    (hside : interior (D.placed c i) ∩ Metric.ball x e =
      Schoenflies.inside (A ∪
        (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter)) ∩
          Metric.ball x e) :
    T.point ∉ A := by
  obtain ⟨hC,hI⟩ := ball_circle_geometry x E.radius_pos
  obtain ⟨hP,hin⟩ := firstExit_pair_crosscut G E F
  have hE : E.point ∈ Metric.sphere x r := by
    have hd := E.distance
    rw [G.incomingStart] at hd
    exact Metric.mem_sphere.mpr hd
  have hF : F.point ∈ Metric.sphere x r := by
    have hd := F.distance
    rw [G.outgoingStart] at hd
    exact Metric.mem_sphere.mpr hd
  have hT : T.point ∈ Metric.sphere x r := by
    rw [← ha]
    exact Metric.mem_sphere.mpr T.distance
  have hQ := firstExit_prefix_arc T
  rw [ha] at hQ
  have hQin : arcPrefix a T.parameter \ {x,T.point} ⊆ Schoenflies.inside (Metric.sphere x r) := by
    rw [hI]
    rintro y ⟨hy,hn⟩
    have hd := firstExit_prefix_dist_le T hy
    rw [ha] at hd
    apply Metric.mem_ball.mpr (lt_of_le_of_ne hd ?_)
    intro h
    apply hn
    exact Or.inr (firstExit_prefix_sphere_unique T hy (ha.symm ▸ h))
  have hQP : arcPrefix a T.parameter ∩
      (arcPrefix G.incoming E.parameter ∪ arcPrefix G.outgoing F.parameter) ⊆ {x} := by
    rintro y ⟨hy,hy'⟩
    exact hy'.elim (fun h => hA ⟨hy,h⟩) (fun h => hB ⟨hy,h⟩)
  have hQout : Disjoint (arcPrefix a T.parameter) (interior (D.placed c i)) := by
    rw [disjoint_comm]
    exact (interior_disjoint_closed
      (jordanPieceTopology _ (placedJordan D c j)).2.2.2.1 (placedDisjoint D c hij)).mono_right
        (fun _ hy => frontierPlacedSubset D c j (haB (image_subset_range _ _ hy)))
  have hzB := crosscut_other_exit hC hP hE hF (by rw [hI]; exact hin) hAB
    hQ hT hQin hQP hQout he hside
  intro hzA
  have hzpair := hAB.inter_eq.le ⟨hzA,hzB⟩
  have hz' : T.point = E.point ∨ T.point = F.point := by simpa using hzpair
  have hnx : T.point ≠ x := by rw [← ha]; exact firstExit_ne_start T
  rcases hz' with hz' | hz'
  · exact hnx (hA ⟨⟨T.parameter,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩,
      ⟨E.parameter,⟨unitInterval.nonneg',le_rfl⟩,hz'.symm⟩⟩)
  · exact hnx (hB ⟨⟨T.parameter,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩,
      ⟨F.parameter,⟨unitInterval.nonneg',le_rfl⟩,hz'.symm⟩⟩)

/-- Interior-side equality is an intrinsic topological statement, not
a numerical angle convention. -/
def ActualSideAt (K A P : Set Plane) (x : Plane) : Prop :=
  ∃ e : ℝ, 0 < e ∧ interior K ∩ Metric.ball x e =
    Schoenflies.inside (A ∪ P) ∩ Metric.ball x e

theorem motion_image_ball (g : Plane ≃ᵢ Plane) (x : Plane) (r : ℝ) :
    g '' Metric.ball x r = Metric.ball (g x) r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact Metric.mem_ball.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_ball.mp hz)
  · intro hy
    obtain ⟨z,rfl⟩ := g.surjective y
    refine ⟨z,Metric.mem_ball.mpr ?_,rfl⟩
    rw [← g.isometry.dist_eq z x]
    exact Metric.mem_ball.mp hy

theorem motion_image_sphere (g : Plane ≃ᵢ Plane) (x : Plane) (r : ℝ) :
    g '' Metric.sphere x r = Metric.sphere (g x) r := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact Metric.mem_sphere.mpr (by rw [g.isometry.dist_eq]; exact Metric.mem_sphere.mp hz)
  · intro hy
    obtain ⟨z,rfl⟩ := g.surjective y
    refine ⟨z,Metric.mem_sphere.mpr ?_,rfl⟩
    rw [← g.isometry.dist_eq z x]
    exact Metric.mem_sphere.mp hy

/-- Transport the actual selected crosscut side under every plane
isometry, including reflections. -/
theorem actualSideAt_motion (g : Plane ≃ᵢ Plane) {K A P : Set Plane} {x : Plane}
    (h : ActualSideAt K A P x) :
    ActualSideAt (g '' K) (g '' A) (g '' P) (g x) := by
  obtain ⟨e,he,hs⟩ := h
  refine ⟨e,he,?_⟩
  let H := g.toHomeomorph
  have h' := congrArg (fun S : Set Plane => H '' S) hs
  rw [image_inter H.injective,image_inter H.injective,H.image_interior,inside_image,image_union] at h'
  change interior (g '' K) ∩ g '' Metric.ball x e =
    Schoenflies.inside (g '' A ∪ g '' P) ∩ g '' Metric.ball x e at h'
  rwa [motion_image_ball] at h'

/-- Cut-pair data and the actual interior label are transported together. -/
theorem actual_cut_pair_motion (g : Plane ≃ᵢ Plane)
    {K A B P : Set Plane} {x p q : Plane} {r : ℝ}
    (hAB : Schoenflies.IsCutPair (Metric.sphere x r) p q A B)
    (h : ActualSideAt K A P x) :
    Schoenflies.IsCutPair (Metric.sphere (g x) r) (g p) (g q) (g '' A) (g '' B) ∧
      ActualSideAt (g '' K) (g '' A) (g '' P) (g x) := by
  refine ⟨?_,actualSideAt_motion g h⟩
  let H := g.toHomeomorph
  have hpair : Schoenflies.IsCutPair (H '' Metric.sphere x r) (H p) (H q) (H '' A) (H '' B) := by
    refine ⟨arcBetween_image H hAB.fst,arcBetween_image H hAB.snd,?_,?_⟩
    · rw [← image_union,hAB.union_eq]
    · rw [← image_inter H.injective,hAB.inter_eq,image_pair]
  change Schoenflies.IsCutPair (g '' Metric.sphere x r) (g p) (g q) (g '' A) (g '' B) at hpair
  rwa [motion_image_sphere] at hpair

/-- First exit parameters and entire prefixes commute with isometries.
Define the elementary map here to avoid any higher-role import. -/
def motionArc (g : Plane ≃ᵢ Plane) (a : Arc) : Arc where
  point := g ∘ a.point
  continuous := g.continuous.comp a.continuous
  injective := g.injective.comp a.injective

def motionFirstExit (g : Plane ≃ᵢ Plane) {a : Arc} {r : ℝ} (E : FirstExit a r) :
    FirstExit (motionArc g a) r where
  parameter := E.parameter
  radius_pos := E.radius_pos
  distance := by
    change dist (g (a.point E.parameter)) (g a.start) = r
    rw [g.isometry.dist_eq,E.distance]
  earlier := by
    intro t ht
    change dist (g (a.point t)) (g a.start) < r
    rw [g.isometry.dist_eq]
    exact E.earlier t ht

theorem motionFirstExit_point (g : Plane ≃ᵢ Plane) {a : Arc} {r : ℝ} (E : FirstExit a r) :
    (motionFirstExit g E).point = g E.point := rfl

theorem motionFirstExit_prefix (g : Plane ≃ᵢ Plane) {a : Arc} {r : ℝ} (E : FirstExit a r) :
    arcPrefix (motionArc g a) (motionFirstExit g E).parameter = g '' arcPrefix a E.parameter := by
  unfold arcPrefix motionFirstExit motionArc
  rw [image_comp]

/-- Normalized displacement vectors give the same full-turn angle at
all positive radii. The ordered vectors must represent the same side. -/
theorem ray_angle_radius_invariant {x y v w : Plane} {r s u t : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hu : 0 < u) (hu' : u < 2 * Real.pi) (ht : 0 < t) (ht' : t < 2 * Real.pi)
    (hc : exitDot x (x + r • v) (x + r • w) = r^2 * Real.cos u)
    (hd : exitDet x (x + r • v) (x + r • w) = r^2 * Real.sin u)
    (hc' : exitDot y (y + s • v) (y + s • w) = s^2 * Real.cos t)
    (hd' : exitDet y (y + s • v) (y + s • w) = s^2 * Real.sin t) :
    u = t := by
  have dot (z : Plane) (a : ℝ) :
      exitDot z (z + a • v) (z + a • w) = a^2 * (v 0 * w 0 + v 1 * w 1) := by
    simp only [exitDot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have det (z : Plane) (a : ℝ) :
      exitDet z (z + a • v) (z + a • w) = a^2 * (v 0 * w 1 - v 1 * w 0) := by
    simp only [exitDet,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [dot] at hc hc'
  rw [det] at hd hd'
  have h1 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hc
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hs)) hc'
  have h3 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)) hd
  have h4 := mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hs)) hd'
  exact exitAngle_unique hu hu' ht ht' (h1.symm.trans h2) (h3.symm.trans h4)

/-- Actual straight first-exit vectors are proportional to their common
segment displacement; there is no tangent or derivative premise. -/
theorem straightSegment_firstExit_vector {x y : Plane} (hne : x ≠ y)
    {r : ℝ} (E : FirstExit (straightSegmentArc x y hne) r) :
    E.point = x + r • ((dist y x)⁻¹ • (y-x)) := by
  have hstart : (straightSegmentArc x y hne).start = x := by
    change x + (0 : ℝ) • (y-x) = x
    simp
  have hd : dist y x ≠ 0 := ne_of_gt (dist_pos.mpr hne.symm)
  have hpoint : E.point = x + (E.parameter : ℝ) • (y-x) := rfl
  have he := E.distance
  change dist E.point (straightSegmentArc x y hne).start = r at he
  rw [hpoint,hstart,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg E.parameter.property.1,← dist_eq_norm] at he
  have hp : (E.parameter : ℝ) = r * (dist y x)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hd).mpr
    exact he
  rw [hpoint,hp,mul_smul]

/-- Nonflatness of an ordered angle follows from noncollinear rays. -/
theorem nonflat_exit_angle {x p q : Plane} {r u : ℝ}
    (hdet : exitDet x p q ≠ 0)
    (hs : exitDet x p q = r^2 * Real.sin u) : u ≠ Real.pi := by
  intro h
  apply hdet
  rw [hs,h,Real.sin_pi,mul_zero]

end CurvedDudeney.Alpha
