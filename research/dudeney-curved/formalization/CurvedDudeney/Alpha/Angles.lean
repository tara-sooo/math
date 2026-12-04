import CurvedDudeney.Alpha.Local
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

def exitDot (x p q : Plane) : ℝ :=
  (p 0 - x 0) * (q 0 - x 0) + (p 1 - x 1) * (q 1 - x 1)

def exitDet (x p q : Plane) : ℝ :=
  (p 0 - x 0) * (q 1 - x 1) - (p 1 - x 1) * (q 0 - x 0)

theorem dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]

theorem exitDot_distance (x p q : Plane) :
    2 * exitDot x p q = dist p x ^ 2 + dist q x ^ 2 - dist p q ^ 2 := by
  rw [dist_sq_coords,dist_sq_coords,dist_sq_coords]
  unfold exitDot
  ring

/-- Every pair of distinct first-exit points on the same positive-radius
circle determines a strictly positive oriented angle less than one turn.
There is no tangent or limiting-angle hypothesis. -/
theorem exitAngle_exists {x p q : Plane} {r : ℝ} (hr : 0 < r)
    (hp : dist p x = r) (hq : dist q x = r) (hne : p ≠ q) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧
      exitDot x p q = r^2 * Real.cos θ ∧
      exitDet x p q = r^2 * Real.sin θ := by
  let z : ℂ := ⟨exitDot x p q,exitDet x p q⟩
  have hp' : (p 0 - x 0)^2 + (p 1 - x 1)^2 = r^2 := by
    rw [← dist_sq_coords,hp]
  have hq' : (q 0 - x 0)^2 + (q 1 - x 1)^2 = r^2 := by
    rw [← dist_sq_coords,hq]
  have hzsq : ‖z‖^2 = (r^2)^2 := by
    rw [Complex.sq_norm]
    change (exitDot x p q) * (exitDot x p q) +
      (exitDet x p q) * (exitDet x p q) = (r^2)^2
    calc
      _ = ((p 0 - x 0)^2 + (p 1 - x 1)^2) *
          ((q 0 - x 0)^2 + (q 1 - x 1)^2) := by
            unfold exitDot exitDet
            ring
      _ = _ := by rw [hp',hq']; ring
  have hz : ‖z‖ = r^2 := by
    apply le_antisymm
    · by_contra! h
      nlinarith only [hzsq, mul_pos (sub_pos.mpr h)
        (show 0 < ‖z‖ + r^2 by positivity)]
    · by_contra! h
      nlinarith only [hzsq, mul_pos (sub_pos.mpr h)
        (show 0 < r^2 + ‖z‖ by positivity)]
  have hc : r^2 * Real.cos z.arg = exitDot x p q := by
    rw [← hz]
    exact Complex.norm_mul_cos_arg z
  have hs : r^2 * Real.sin z.arg = exitDet x p q := by
    rw [← hz]
    exact Complex.norm_mul_sin_arg z
  have harg : z.arg ≠ 0 := by
    intro h
    rw [h,Real.cos_zero,mul_one] at hc
    have hd := exitDot_distance x p q
    rw [hp,hq,← hc] at hd
    have hpos := dist_pos.mpr hne
    nlinarith only [hd,sq_pos_of_pos hpos]
  rcases lt_or_gt_of_ne harg with hn | hn
  · refine ⟨z.arg + 2 * Real.pi, ?_, ?_, ?_, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z,Real.pi_pos]
    · linarith
    · rw [Real.cos_add_two_pi]; exact hc.symm
    · rw [Real.sin_add_two_pi]; exact hs.symm
  · exact ⟨z.arg,hn,by linarith [Complex.arg_le_pi z,Real.pi_pos],hc.symm,hs.symm⟩

/-- The first-exit angle exists for any two actual disjoint boundary germs
whose first exits are defined and distinct. This does not select the
positive boundary traversal of the piece. -/
theorem localSector_of_exits {D : Three} {c : Placement} {x : Plane} {i : Fin 3}
    {r : ℝ} (G : BoundaryGerms D c x i)
    (E : FirstExit G.incoming r) (F : FirstExit G.outgoing r)
    (hne : E.point ≠ F.point) :
    Nonempty (LocalSector D c x i r) := by
  have he : dist E.point x = r := (congrArg (dist E.point) G.incomingStart.symm).trans E.distance
  have hf : dist F.point x = r := (congrArg (dist F.point) G.outgoingStart.symm).trans F.distance
  obtain ⟨θ,hθ,hθ',hc,hs⟩ := exitAngle_exists E.radius_pos hf he hne.symm
  exact ⟨⟨G,E,F,θ,hθ,hθ',hc,hs⟩⟩

theorem motion_exitDot (g : Plane ≃ᵢ Plane) (x p q : Plane) :
    exitDot (g x) (g p) (g q) = exitDot x p q := by
  have h := exitDot_distance (g x) (g p) (g q)
  rw [g.isometry.dist_eq,g.isometry.dist_eq,g.isometry.dist_eq] at h
  linarith [exitDot_distance x p q]

def basisVec (j : Fin 2) : Plane := EuclideanSpace.single j 1

private theorem basis_decompose (v : Plane) :
    v = v 0 • basisVec 0 + v 1 • basisVec 1 := by
  ext j
  fin_cases j <;> simp [basisVec]

def motionDet (g : Plane ≃ᵢ Plane) : ℝ :=
  exitDet (g 0) (g (basisVec 0)) (g (basisVec 1))

theorem motionDet_sign (g : Plane ≃ᵢ Plane) :
    motionDet g = 1 ∨ motionDet g = -1 := by
  let L := g.toRealLinearIsometryEquiv
  have hnorm (v : Plane) :
      (L v 0)^2 + (L v 1)^2 = (v 0)^2 + (v 1)^2 := by
    have h := congrArg (fun x : ℝ => x^2) (L.norm_map v)
    change ‖L v‖ ^ 2 = ‖v‖ ^ 2 at h
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two,Fin.sum_univ_two] at h
    exact h
  have h0 := hnorm (basisVec 0)
  have h1 := hnorm (basisVec 1)
  have h2 := hnorm (basisVec 0 + basisVec 1)
  simp [basisVec] at h0 h1 h2
  have hdot : L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 0 +
      L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 1 = 0 := by
    nlinarith only [h0,h1,h2]
  have hsq : (L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 0)^2 = 1 := by
    calc
      _ = ((L (EuclideanSpace.single 0 1) 0)^2 + (L (EuclideanSpace.single 0 1) 1)^2) *
          ((L (EuclideanSpace.single 1 1) 0)^2 + (L (EuclideanSpace.single 1 1) 1)^2) -
          (L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 0 +
            L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 1)^2 := by ring
      _ = 1 := by rw [h0,h1,hdot]; norm_num
  have hd : motionDet g ^ 2 = 1 := by
    simpa [motionDet,exitDet,basisVec,L,IsometryEquiv.toRealLinearIsometryEquiv_apply]
      using hsq
  have h : (motionDet g - 1) * (motionDet g + 1) = 0 := by nlinarith only [hd]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

private theorem motion_coord_diff (g : Plane ≃ᵢ Plane) (x p : Plane) (j : Fin 2) :
    g p j - g x j =
      (p 0 - x 0) * (g (basisVec 0) j - g 0 j) +
      (p 1 - x 1) * (g (basisVec 1) j - g 0 j) := by
  let L := g.toRealLinearIsometryEquiv
  have hL : L (p-x) =
      (p-x) 0 • L (basisVec 0) + (p-x) 1 • L (basisVec 1) := calc
    L (p-x) = L ((p-x) 0 • basisVec 0 + (p-x) 1 • basisVec 1) :=
      congrArg L (basis_decompose (p-x))
    _ = _ := by rw [map_add,map_smul,map_smul]
  rw [map_sub] at hL
  have h := congrArg (fun w : Plane => w j) hL
  simp [L,IsometryEquiv.toRealLinearIsometryEquiv_apply,PiLp.sub_apply] at h
  linarith only [h]

/-- The oriented determinant of the actual exit displacement vectors
transforms by the determinant of the actual rigid motion. -/
theorem motion_exitDet (g : Plane ≃ᵢ Plane) (x p q : Plane) :
    exitDet (g x) (g p) (g q) = motionDet g * exitDet x p q := by
  simp only [motionDet,exitDet]
  rw [motion_coord_diff g x p 0,motion_coord_diff g x p 1,
    motion_coord_diff g x q 0,motion_coord_diff g x q 1]
  ring

theorem motion_reversed_exitDet (g : Plane ≃ᵢ Plane) (x p q : Plane) :
    exitDet (g x) (g q) (g p) = -(motionDet g) * exitDet x p q := by
  rw [motion_exitDet]
  unfold exitDet
  ring

/-- A coincident germ has the same first-exit point at every radius
strictly below the radius on which the two carriers agree. -/
theorem firstExit_sameGerm {a b : Arc} {x : Plane} {r ρ : ℝ}
    (ha : a.start = x) (hb : b.start = x)
    (h : a.carrier ∩ Metric.ball x ρ = b.carrier ∩ Metric.ball x ρ)
    (hr : r < ρ) (E : FirstExit a r) (F : FirstExit b r) :
    E.point = F.point := by
  let A : Set Plane := a.point '' Icc (0 : ↥I) E.parameter
  have hA : IsPreconnected A := isPreconnected_Icc.image _ a.continuous.continuousOn
  have hAx : x ∈ A := ⟨0,⟨le_rfl,unitInterval.nonneg'⟩,ha⟩
  have hAE : E.point ∈ A := ⟨E.parameter,⟨unitInterval.nonneg',le_rfl⟩,rfl⟩
  have hsub : A ⊆ b.carrier := by
    rintro y ⟨t,ht,rfl⟩
    have hd : dist (a.point t) x ≤ r := by
      rw [← ha]
      rcases lt_or_eq_of_le ht.2 with ht' | ht'
      · exact (E.earlier t ht').le
      · rw [ht']; exact E.distance.le
    exact (h.le ⟨⟨t,rfl⟩,Metric.mem_ball.mpr (hd.trans_lt hr)⟩).1
  obtain ⟨s,hs⟩ := hsub hAE
  have hpre : IsPreconnected (b.point ⁻¹' A) :=
    hA.preimage_of_isClosedMap b.injective b.continuous.isClosedMap hsub
  have h0 : (0 : ↥I) ∈ b.point ⁻¹' A := by
    change b.start ∈ A
    rwa [hb]
  have hsA : s ∈ b.point ⁻¹' A := by
    change b.point s ∈ A
    rwa [hs]
  have hsd : dist (b.point s) b.start = r := by
    rw [hs,hb,← ha]
    exact E.distance
  have hFs : F.parameter ≤ s := by
    by_contra! hn
    have hh := F.earlier s hn
    rw [hsd] at hh
    exact (lt_irrefl r hh)
  have hFA : F.point ∈ A := hpre.Icc_subset h0 hsA ⟨unitInterval.nonneg',hFs⟩
  obtain ⟨t,ht,he⟩ := hFA
  have htd : dist (a.point t) a.start = r := by
    rw [he,ha,← hb]
    exact F.distance
  rcases lt_or_eq_of_le ht.2 with ht' | ht'
  · have hh := E.earlier t ht'
    rw [htd] at hh
    exact (lt_irrefl r hh).elim
  · rw [ht'] at he
    exact he

#print axioms exitAngle_exists
#print axioms localSector_of_exits
#print axioms motionDet_sign
#print axioms motion_exitDet
#print axioms motion_reversed_exitDet
#print axioms firstExit_sameGerm

end CurvedDudeney.Alpha
