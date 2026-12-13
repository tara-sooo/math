import CurvedDudeney.Direct.ExteriorArm

/-!
Recover the signed normal from one right-angle sample. The orthogonal
foot and the two points of the edge lie on one line. Pythagoras forces
the foot to coincide with the observed junction.
-/
set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Direct.Carrier
open Set Beta

private theorem side_metric (i : Fin 3) :
    ∃ w : Plane → ℝ, ∀ p q, Eta.heightBary p i = 0 → Eta.heightBary q i = 0 →
      dist p q ^ 2 = (w p - w q)^2 := by
  fin_cases i
  · refine ⟨fun p => 2 * p 0, fun p q hp hq => ?_⟩
    norm_num [Eta.heightBary] at hp hq
    have e : p 1 - q 1 = -(Eta.h * (p 0 - q 0)) := by linarith
    rw [Eta.plane_dist_sq, e, neg_sq, mul_pow, Eta.h_sq]
    ring
  · refine ⟨fun p => 2 * p 0, fun p q hp hq => ?_⟩
    norm_num [Eta.heightBary] at hp hq
    have e : p 1 - q 1 = Eta.h * (p 0 - q 0) := by linarith
    rw [Eta.plane_dist_sq, e, mul_pow, Eta.h_sq]
    ring
  · refine ⟨fun p => p 0, fun p q hp hq => ?_⟩
    norm_num [Eta.heightBary] at hp hq
    simp [Eta.plane_dist_sq, hp, hq]

theorem inward_normal {p q x : Plane} {i : Fin 3} {r : ℝ}
    (hp : Eta.heightBary p i = 0) (hq : Eta.heightBary q i = 0)
    (hx : x ∈ triangle) (hr : 0 < r)
    (base : dist q p = r) (arm : dist x p = r) (right : dist x q ^ 2 = 2*r^2) :
    x = Eta.sideNormal i p r := by
  let d := Eta.heightBary x i
  let z := Eta.sideNormal i x (-d)
  have hz : Eta.heightBary z i = 0 := by simp [z, d, Eta.sideNormal_heightBary]
  have proj : x = Eta.sideNormal i z d := by
    apply Eta.heightBary_injective
    funext j
    rw [Eta.sideNormal_heightBary]
    unfold z
    rw [Eta.sideNormal_heightBary]
    split <;> ring
  have a := Eta.sideNormal_perpendicular i z p d hz hp
  have b := Eta.sideNormal_perpendicular i z q d hz hq
  rw [← proj, arm] at a
  rw [← proj, right] at b
  obtain ⟨w, metric⟩ := side_metric i
  have e := metric q p hq hp
  rw [base] at e
  have zero : (w z - w p) * (w q - w p) = 0 := by
    rw [metric z p hz hp] at a
    rw [metric z q hz hq] at b
    nlinarith only [a, b, e]
  have ne : w q - w p ≠ 0 := by
    intro same
    rw [same] at e
    nlinarith only [e, sq_pos_of_pos hr]
  have eq := (mul_eq_zero.mp zero).resolve_right ne
  have foot : z = p := by
    have h := metric z p hz hp
    rw [eq] at h
    exact dist_eq_zero.mp (Eta.nonneg_eq_of_sq_eq dist_nonneg le_rfl h)
  rw [foot, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at a
  have len : d = r := Eta.nonneg_eq_of_sq_eq (Eta.heightBary_nonneg hx i) hr.le a.symm
  exact proj.trans (by rw [foot, len])

variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {J : IncidenceGeometry I} {S : SkeletonCertificate F}
  {u a : Occ F} {s : ℝ} {k : ℕ} {f : ℝ → Plane}

theorem Trace.normal_at_arrival (tr : Trace J S u s k a f) (src : a.1 = false)
    (arr : Arrival D (len u.2) (owner a) f) :
    ∃ (l : Fin 3) (r : ℝ), Eta.heightBary (f 0) l = 0 ∧ 0 < r ∧
      f r = Eta.sideNormal l (f 0) r := by
  obtain ⟨l, r, q, hr, hp, hq, base, right⟩ := tr.exterior_arm src arr
  have arm : dist (f r) (f 0) = r := by
    rw [tr.metric.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr.1]
  exact ⟨l, r, hp, hr.1, inward_normal hp hq (interior_subset (arr.inside r hr)) hr.1
    base arm right⟩

end CurvedDudeney.Direct.Carrier
