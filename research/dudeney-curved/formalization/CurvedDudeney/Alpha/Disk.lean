import CurvedDudeney.Alpha
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Alpha
open Set unitInterval

abbrev unitDisk : Set Plane := Metric.closedBall (0 : Plane) 1
abbrev unitBall : Set Plane := Metric.ball (0 : Plane) 1

theorem unitSphere_jordan : IsJordanCurve unitSphere := by
  refine ⟨Subtype.val, continuous_subtype_val, Subtype.val_injective, ?_⟩
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem unitBall_compl : unitBall ⊆ unitSphereᶜ := by
  intro x hx hs
  exact (ne_of_lt (Metric.mem_ball.mp hx)) (Metric.mem_sphere.mp hs)

theorem unitBall_component :
    connectedComponentIn unitSphereᶜ (0 : Plane) = unitBall := by
  have hfr : frontier unitBall ∩ unitSphereᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hx'⟩
    apply hx'
    apply Metric.mem_sphere.mpr
    have hle := Metric.mem_closedBall.mp
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        (frontier_subset_closure hx) : x ∈ unitDisk)
    have hn : x ∉ unitBall := by
      have h := hx
      rw [Metric.isOpen_ball.frontier_eq] at h
      exact h.2
    exact le_antisymm hle (le_of_not_gt (fun h => hn (Metric.mem_ball.mpr h)))
  exact Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint
    Metric.isOpen_ball (convex_ball (0 : Plane) 1).isPreconnected
    unitBall_compl hfr (by simp [unitBall])

theorem unitSphere_inside : jordanInside unitSphere = unitBall := by
  have h0 : (0 : Plane) ∈ Schoenflies.inside unitSphere := by
    refine ⟨unitBall_compl (by simp [unitBall]), ?_⟩
    rw [unitBall_component]
    exact Metric.isBounded_ball
  change Schoenflies.inside unitSphere = unitBall
  rw [← (jordan_separates unitSphere_jordan).connectedComponentIn_eq_inside h0,
    unitBall_component]

theorem unitDisk_piece : IsJordanPiece unitDisk := by
  refine ⟨unitSphere, unitSphere_jordan, ?_⟩
  rw [unitSphere_inside]
  exact Metric.sphere_union_ball.symm

private def sphereInDisk (x : ↥unitSphere) : ↥unitDisk :=
  ⟨x, Metric.sphere_subset_closedBall x.property⟩

private theorem sphere_extension {f : ↥unitSphere → Plane}
    (hf : Continuous f) (hi : Function.Injective f) :
    ∃ H : Plane ≃ₜ Plane, (∀ z : ↥unitSphere, H z = f z) ∧
      H '' unitSphere = range f := by
  let g : ↥unitSphere → ↥(range f) := fun z => ⟨f z, mem_range_self z⟩
  have hgc : Continuous g := hf.subtype_mk _
  have hgi : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  have hgs : Function.Surjective g := by
    rintro ⟨x, z, rfl⟩
    exact ⟨z, rfl⟩
  let e : ↥unitSphere ≃ₜ ↥(range f) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hgc
  obtain ⟨H, hH⟩ := extend_boundary unitSphere_jordan ⟨f, hf, hi, rfl⟩ e
  have he (z : ↥unitSphere) : H z = f z := hH z
  refine ⟨H, he, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (he ⟨z, hz⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.property, he z⟩

/-- The closed-disk parametrization of an actual Jordan piece follows from
the pinned relative Schönflies extension and bounded-region transport. -/
theorem disk_of_piece {A : Set Plane} (h : IsJordanPiece A) : IsJordanDisk A := by
  obtain ⟨C, ⟨f, hf, hi, hr⟩, rfl⟩ := h
  obtain ⟨H, _, he⟩ := sphere_extension hf hi
  have heC : H '' unitSphere = C := he.trans hr
  have hD : H '' unitDisk = C ∪ jordanInside C := by
    rw [show unitDisk = unitSphere ∪ unitBall from Metric.sphere_union_ball.symm,
      ← unitSphere_inside, image_union, homeomorph_image_inside, heC]
  refine ⟨fun z : ↥unitDisk => H z, H.continuous.comp continuous_subtype_val,
    H.injective.comp Subtype.val_injective, ?_⟩
  rw [← hD]
  ext x
  exact ⟨fun ⟨z, hz⟩ => ⟨z, z.property, hz⟩,
    fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩⟩

/-- A continuous global section of the exponential covering would give
two lifts of the same map on the connected real line. -/
theorem no_circle_exp_section (s : C(Circle, ℝ))
    (hs : ∀ z : Circle, Circle.exp (s z) = z) : False := by
  have hcomp : Circle.exp ∘ (fun t : ℝ => s (Circle.exp t)) =
      Circle.exp ∘ (fun t : ℝ => s 1 + t) := by
    funext t
    change Circle.exp (s (Circle.exp t)) = Circle.exp (s 1 + t)
    rw [hs, Circle.exp_add, hs, one_mul]
  have hEq : (fun t : ℝ => s (Circle.exp t)) = (fun t : ℝ => s 1 + t) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      (s.continuous.comp Circle.exp.continuous) (by fun_prop) hcomp 0 (by simp)
  have hh := congrFun hEq (2 * Real.pi)
  simp only [Circle.exp_two_pi] at hh
  linarith [Real.pi_pos]

private abbrev complexPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private def circlePlane (z : Circle) : Plane := complexPlane (z : ℂ)

private theorem norm_circlePlane (z : Circle) : ‖circlePlane z‖ = 1 := by
  rw [circlePlane, complexPlane.norm_map, Circle.norm_coe]

private theorem continuous_circlePlane : Continuous circlePlane :=
  complexPlane.continuous.comp continuous_subtype_val

private def radialDisk (t : ↥I) (z : Circle) : ↥unitDisk := by
  refine ⟨(t : ℝ) • circlePlane z, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1,
    norm_circlePlane, mul_one]
  exact t.property.2

private theorem continuous_radialDisk :
    Continuous (fun tz : ↥I × Circle => radialDisk tz.1 tz.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_circlePlane.comp continuous_snd)).subtype_mk _

private def normalizeCircle (z : ℂ) (hz : z ≠ 0) : Circle := by
  refine ⟨‖z‖⁻¹ • z, ?_⟩
  change dist (‖z‖⁻¹ • z) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

private theorem continuous_normalizeCircle {T : Type*} [TopologicalSpace T]
    {g : T → ℂ} (hg : Continuous g) (hn : ∀ t, g t ≠ 0) :
    Continuous (fun t => normalizeCircle (g t) (hn t)) :=
  ((hg.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hn t))).smul hg).subtype_mk _

/-- The inside of a circle cannot omit a point of the image of a continuous
disk map fixing its boundary. The proof uses the actual exponential covering
and two explicit homotopies avoiding the omitted point. -/
theorem ball_subset_range_of_boundary_fixed
    (f : ↥unitDisk → Plane) (hf : Continuous f)
    (hfix : ∀ x : ↥unitDisk, (x : Plane) ∈ unitSphere → f x = x) :
    unitBall ⊆ range f := by
  intro y hy
  by_contra hm
  have hy' : ‖y‖ < 1 := by
    simpa only [dist_zero_right] using Metric.mem_ball.mp hy
  let u : ↥I × Circle → ℂ := fun tz =>
    complexPlane.symm (f (radialDisk tz.1 tz.2) - y)
  have hu : Continuous u :=
    complexPlane.symm.continuous.comp ((hf.comp continuous_radialDisk).sub continuous_const)
  have hnu (tz : ↥I × Circle) : u tz ≠ 0 := by
    intro h
    apply hm
    refine ⟨radialDisk tz.1 tz.2, sub_eq_zero.mp ?_⟩
    apply complexPlane.symm.injective
    simpa only [map_zero] using h
  let H₁ : C(↥I × Circle, Circle) :=
    ⟨fun tz => normalizeCircle (u tz) (hnu tz), continuous_normalizeCircle hu hnu⟩
  have hconst (z : Circle) : H₁ (0, z) = H₁ (0, 1) := by
    apply Circle.ext
    have hrad : radialDisk 0 z = radialDisk 0 1 := by
      apply Subtype.ext
      change (0 : ℝ) • circlePlane z = (0 : ℝ) • circlePlane 1
      simp
    simp only [H₁, ContinuousMap.coe_mk, normalizeCircle, u, hrad]
  obtain ⟨b, hb⟩ := Circle.exp_surjective (H₁ (0, 1))
  let B : C(Circle, ℝ) := ContinuousMap.const Circle b
  have hb' (z : Circle) : H₁ (0, z) = Circle.exp (B z) :=
    (hconst z).trans hb.symm
  let L₁ := Circle.isCoveringMap_exp.liftHomotopy H₁ B hb'
  let S₁ : C(Circle, ℝ) :=
    ⟨fun z => L₁ (1, z), L₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hs₁ (z : Circle) : Circle.exp (S₁ z) = H₁ (1, z) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H₁ B hb') (1, z)
  let v : ↥I × Circle → ℂ := fun tz =>
    complexPlane.symm (circlePlane tz.2 - (1 - (tz.1 : ℝ)) • y)
  have hv : Continuous v := complexPlane.symm.continuous.comp
    ((continuous_circlePlane.comp continuous_snd).sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
  have hnv (tz : ↥I × Circle) : v tz ≠ 0 := by
    intro h
    have he : circlePlane tz.2 = (1 - (tz.1 : ℝ)) • y := by
      apply sub_eq_zero.mp
      apply complexPlane.symm.injective
      simpa only [map_zero] using h
    have hn : ‖(1 - (tz.1 : ℝ)) • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr tz.1.property.2)]
      calc
        (1 - (tz.1 : ℝ)) * ‖y‖ ≤ 1 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by linarith [tz.1.property.1]) (norm_nonneg y)
        _ < 1 := by simpa only [one_mul] using hy'
    rw [← he, norm_circlePlane] at hn
    exact (lt_irrefl _ hn)
  let H₂ : C(↥I × Circle, Circle) :=
    ⟨fun tz => normalizeCircle (v tz) (hnv tz), continuous_normalizeCircle hv hnv⟩
  have hH₂ (z : Circle) : H₂ (0, z) = H₁ (1, z) := by
    have hz : (radialDisk 1 z : Plane) ∈ unitSphere := by
      change dist ((1 : ℝ) • circlePlane z) 0 = 1
      rw [one_smul, dist_zero_right, norm_circlePlane]
    have hz' := hfix (radialDisk 1 z) hz
    apply Circle.ext
    change ‖v (0,z)‖⁻¹ • v (0,z) = ‖u (1,z)‖⁻¹ • u (1,z)
    have he : v (0,z) = u (1,z) := by
      change complexPlane.symm (circlePlane z - (1 - (0 : ℝ)) • y) =
        complexPlane.symm (f (radialDisk 1 z) - y)
      rw [hz']
      change complexPlane.symm (circlePlane z - (1 - (0 : ℝ)) • y) =
        complexPlane.symm ((1 : ℝ) • circlePlane z - y)
      simp
    rw [he]
  have hstart (z : Circle) : H₂ (0, z) = Circle.exp (S₁ z) :=
    (hH₂ z).trans (hs₁ z).symm
  let L₂ := Circle.isCoveringMap_exp.liftHomotopy H₂ S₁ hstart
  let S₂ : C(Circle, ℝ) :=
    ⟨fun z => L₂ (1, z), L₂.continuous.comp (continuous_const.prodMk continuous_id)⟩
  apply no_circle_exp_section S₂
  intro z
  have hs₂ : Circle.exp (S₂ z) = H₂ (1, z) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H₂ S₁ hstart) (1, z)
  rw [hs₂]
  apply Circle.ext
  change ‖v (1,z)‖⁻¹ • v (1,z) = (z : ℂ)
  have he : v (1,z) = (z : ℂ) := by
    change complexPlane.symm (circlePlane z - (1 - (1 : ℝ)) • y) = (z : ℂ)
    simp [circlePlane]
  rw [he, Circle.norm_coe, inv_one, one_smul]

private theorem range_eq_disk_of_boundary_fixed (f : ↥unitDisk → Plane)
    (hf : Continuous f) (hi : Function.Injective f)
    (hfix : ∀ x : ↥unitDisk, (x : Plane) ∈ unitSphere → f x = x) :
    range f = unitDisk := by
  have hcover := ball_subset_range_of_boundary_fixed f hf hfix
  have hsplit : unitDisk = unitSphere ∪ unitBall := Metric.sphere_union_ball.symm
  let g : ↥unitBall → Plane := fun z => f ⟨z, Metric.ball_subset_closedBall z.property⟩
  have hgc : Continuous g :=
    hf.comp (continuous_subtype_val.subtype_mk _)
  haveI : ConnectedSpace ↥unitBall := isConnected_iff_connectedSpace.mp
    ((convex_ball (0 : Plane) 1).isConnected ⟨0, by simp⟩)
  have hconn : IsConnected (range g) := isConnected_range hgc
  have hsub : range g ⊆ unitSphereᶜ := by
    rintro z ⟨x, rfl⟩ hz
    let w : ↥unitDisk := ⟨g x, Metric.sphere_subset_closedBall hz⟩
    have hw : f w = g x := hfix w hz
    have h := hi hw
    have he : g x = (x : Plane) := congrArg Subtype.val h
    exact unitBall_compl x.property (he ▸ hz)
  have hzero : (0 : Plane) ∈ range g := by
    have hz : (0 : Plane) ∈ unitBall := by simp [unitBall]
    obtain ⟨x, hx⟩ := hcover hz
    have hb : (x : Plane) ∈ unitBall := by
      have hx' : (x : Plane) ∈ unitSphere ∪ unitBall := hsplit.le x.property
      rcases hx' with hs | hb
      · have h0 : (x : Plane) = 0 := (hfix x hs).symm.trans hx
        rw [h0] at hs
        simp [unitSphere] at hs
      · exact hb
    exact ⟨⟨x, hb⟩, hx⟩
  have hinside : range g ⊆ unitBall := by
    exact (hconn.isPreconnected.subset_connectedComponentIn hzero hsub).trans
      unitBall_component.le
  refine subset_antisymm ?_ ?_
  · rintro z ⟨x, rfl⟩
    rcases hsplit.le x.property with hs | hb
    · rw [hfix x hs]
      exact x.property
    · exact Metric.ball_subset_closedBall (hinside ⟨⟨x, hb⟩, rfl⟩)
  · intro z hz
    rcases hsplit.le hz with hs | hb
    · exact ⟨⟨z, hz⟩, hfix ⟨z, hz⟩ hs⟩
    · exact hcover hb

theorem piece_of_disk {A : Set Plane} (h : IsJordanDisk A) : IsJordanPiece A := by
  obtain ⟨f, hf, hi, rfl⟩ := h
  let g : ↥unitSphere → Plane := fun x => f (sphereInDisk x)
  have hgc : Continuous g := hf.comp (continuous_subtype_val.subtype_mk _)
  have hgi : Function.Injective g := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : ↥unitDisk => (z : Plane)) (hi he))
  obtain ⟨H, hH, _⟩ := sphere_extension hgc hgi
  let F : ↥unitDisk → Plane := H.symm ∘ f
  have hFfix (x : ↥unitDisk) (hx : (x : Plane) ∈ unitSphere) : F x = x := by
    have he := hH ⟨(x : Plane), hx⟩
    change H (x : Plane) = f x at he
    change H.symm (f x) = (x : Plane)
    rw [← he, H.symm_apply_apply]
  have hr := range_eq_disk_of_boundary_fixed F (H.symm.continuous.comp hf)
    (H.symm.injective.comp hi) hFfix
  have hE : range f = H '' unitDisk := by
    rw [← hr, ← range_comp]
    apply congrArg range
    funext z
    exact (H.apply_symm_apply (f z)).symm
  rw [hE]
  exact jordanPiece_image H unitDisk_piece

/-- Both definitions in the audited Statement agree for arbitrary Jordan
boundaries, with no differentiability or polygonality premise. -/
theorem diskEquivalence : JordanDiskEquivalence :=
  fun _ => ⟨piece_of_disk, disk_of_piece⟩

#print axioms diskEquivalence
#print axioms ball_subset_range_of_boundary_fixed

end CurvedDudeney.Alpha
