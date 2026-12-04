import CurvedDudeney.RoundTwo

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

/-- The outward ray at an intrinsic slot, computed from the actual two
placed endpoints. No orientation of an artificial polygon is assumed. -/
def slotRay {D : Three} {G : RetainedDiagram D} (e : Occurrence G) (b : Bool) : Plane :=
  G.placedVertex e.1 e.2 (!b) - G.placedVertex e.1 e.2 b

theorem slotRay_nonzero {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) (b : Bool) : slotRay e b ≠ 0 := by
  rcases e with ⟨c,e⟩
  intro h
  have h' := sub_eq_zero.mp h
  cases c <;> cases b
  · exact G.nonzero e (by simpa only [Bool.not_false, (G.coordinates e true).1,
      (G.coordinates e false).1] using h'.symm)
  · exact G.nonzero e (by simpa only [Bool.not_true, (G.coordinates e false).1,
      (G.coordinates e true).1] using h')
  · apply G.nonzero e
    apply (D.motion (G.owner e)).injective
    simpa only [Bool.not_false, (G.coordinates e true).2,
      (G.coordinates e false).2] using h'.symm
  · apply G.nonzero e
    apply (D.motion (G.owner e)).injective
    simpa only [Bool.not_true, (G.coordinates e false).2,
      (G.coordinates e true).2] using h'

theorem slotRay_otherEnd {D : Three} {G : RetainedDiagram D}
    (e : Occurrence G) (b : Bool) : slotRay e (!b) = -slotRay e b := by
  cases b <;> simp [slotRay, neg_sub]

theorem slotRay_overlap {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (e : Occurrence G) (b : Bool) (h : O.twin e ≠ e) :
    slotRay (O.twin e) (if O.flip e then !b else b) = slotRay e b := by
  unfold slotRay
  rw [O.coords e (!b) h, O.coords e b h]
  cases hflip : O.flip e <;> cases b <;> simp [hflip]

theorem motion_sub {D : Three} (i : Fin 3) (v w : Plane) :
    (D.motion i).toRealLinearIsometryEquiv (v-w) = D.motion i v - D.motion i w := by
  rw [map_sub]
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  abel

theorem slotRay_congruence {D : Three} {G : RetainedDiagram D}
    (e : Fin G.edgeCount) (b : Bool) :
    slotRay (G := G) (.target,e) b =
      (D.motion (G.owner e)).toRealLinearIsometryEquiv (slotRay (G := G) (.source,e) b) := by
  simp only [slotRay, (G.coordinates e (!b)).1, (G.coordinates e b).1,
    (G.coordinates e (!b)).2, (G.coordinates e b).2, motion_sub]

/-- A path step preserves the vector length and transports the actual ray,
with inverse motion on target-to-source steps. -/
theorem pathRay_step {D : Three} {G : RetainedDiagram D} {O : Overlap G}
    (P : EdgePath O) (j : ℕ) (b : Bool) (hj : j < P.length) :
    slotRay (P.edge (j+1)) (P.bit (j+1) b) =
      if j % 2 = 0 then
        if (P.edge j).1 = .source then
          (D.motion (G.owner (P.edge j).2)).toRealLinearIsometryEquiv
            (slotRay (P.edge j) (P.bit j b))
        else
          (D.motion (G.owner (P.edge j).2)).toRealLinearIsometryEquiv.symm
            (slotRay (P.edge j) (P.bit j b))
      else slotRay (P.edge j) (P.bit j b) := by
  by_cases he : j % 2 = 0
  · rw [P.step j hj, P.bitStep j b hj, if_pos he, if_pos he, if_pos he]
    rcases h : P.edge j with ⟨c,e⟩
    cases c
    · simpa [congruent, Placement.other] using slotRay_congruence (G := G) e (P.bit j b)
    · simp only [congruent, Placement.other, Prod.mk.1, Prod.mk.2]
      have ht := slotRay_congruence (G := G) e (P.bit j b)
      rw [ht, LinearIsometryEquiv.symm_apply_apply]
  · rw [P.step j hj, P.bitStep j b hj, if_neg he, if_neg he, if_neg he]
    exact slotRay_overlap O (P.edge j) (P.bit j b)
      (P.interiorNotLeaf j (by omega) hj)

/-- Exact scalar lift of a nonzero Euclidean direction. -/
def planeComplex (v : Plane) : ℂ := Complex.orthonormalBasisOneI.repr.symm v

def physicalPhase (v : Plane) : ℝ := (planeComplex v).arg / Real.pi

theorem planeComplex_re (v : Plane) : (planeComplex v).re = v 0 := by
  simp [planeComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]

theorem planeComplex_im (v : Plane) : (planeComplex v).im = v 1 := by
  simp [planeComplex, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]

theorem planeComplex_norm (v : Plane) : ‖planeComplex v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

theorem physicalPhase_coordinates (v : Plane) :
    v 0 = ‖v‖ * Real.cos (physicalPhase v * Real.pi) ∧
    v 1 = ‖v‖ * Real.sin (physicalPhase v * Real.pi) := by
  have h : physicalPhase v * Real.pi = (planeComplex v).arg := by
    unfold physicalPhase
    exact div_mul_cancel₀ _ Real.pi_ne_zero
  rw [h, ← planeComplex_norm v, ← planeComplex_re v, ← planeComplex_im v]
  exact ⟨(Complex.norm_mul_cos_arg _).symm, (Complex.norm_mul_sin_arg _).symm⟩

/-- Equality of unit directions is exactly equality modulo full turns. -/
def FullTurn (x y : ℝ) : Prop := ∃ k : ℤ, y = x + 2 * (k : ℝ)

theorem fullTurn_of_trig (x y : ℝ)
    (hc : Real.cos (x * Real.pi) = Real.cos (y * Real.pi))
    (hs : Real.sin (x * Real.pi) = Real.sin (y * Real.pi)) : FullTurn x y := by
  have h : Real.cos ((y-x) * Real.pi) = 1 := by
    rw [sub_mul, Real.cos_sub, ← hc, ← hs]
    nlinarith [Real.sin_sq_add_cos_sq (x * Real.pi)]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h
  refine ⟨k, ?_⟩
  have he : (y - x - 2 * (k : ℝ)) * Real.pi = 0 := by nlinarith only [hk]
  rcases mul_eq_zero.mp he with he | he
  · linarith
  · exact (Real.pi_ne_zero he).elim

theorem physicalPhase_neg (v : Plane) (hv : v ≠ 0) :
    FullTurn (physicalPhase v + 1) (physicalPhase (-v)) := by
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates v
  obtain ⟨hx',hy'⟩ := physicalPhase_coordinates (-v)
  simp only [norm_neg, PiLp.neg_apply] at hx' hy'
  apply fullTurn_of_trig
  · rw [add_mul, one_mul, Real.cos_add_pi]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    linarith only [hx,hx']
  · rw [add_mul, one_mul, Real.sin_add_pi]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hv)
    linarith only [hy,hy']

theorem FullTurn.rational {x y : ℝ} (h : FullTurn x y) (hx : RationalPhase x) :
    RationalPhase y := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨q,hq⟩ := hx
  refine ⟨q + 2 * (k : ℚ), ?_⟩
  rw [hk,hq]
  push_cast
  ring

theorem physicalPhase_direction (v : Plane) (h : RationalPhase (physicalPhase v)) :
    KDirection realCyclotomic v := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨hx,hy⟩ := physicalPhase_coordinates v
  rw [hq] at hx hy
  let w : Plane := Real.cos ((q : ℝ) * Real.pi) • unitVec 0 +
    Real.sin ((q : ℝ) * Real.pi) • unitVec 1
  have wx : w 0 = Real.cos ((q : ℝ) * Real.pi) := by simp [w, unitVec]
  have wy : w 1 = Real.sin ((q : ℝ) * Real.pi) := by simp [w, unitVec]
  refine ⟨‖v‖, w, ?_, ?_, ?_⟩
  · ext j
    fin_cases j
    · simpa [wx] using hx
    · simpa [wy] using hy
  · intro he
    have h0 : w 0 = 0 := by rw [he]; rfl
    have h1 : w 1 = 0 := by rw [he]; rfl
    rw [wx] at h0
    rw [wy] at h1
    nlinarith [Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)]
  · intro j
    fin_cases j
    · change w 0 ∈ realCyclotomic
      rw [wx]
      exact cos_rat_pi_mem q
    · change w 1 ∈ realCyclotomic
      rw [wy]
      exact sin_rat_pi_mem q

/-- Exterior physical directions are in the cyclotomic field directly
from their row equations. This does not require phase/event data. -/
theorem exterior_direction {c : Placement} {r : ℕ} {v w : Plane}
    (hv : OnExteriorRow c r v) (hw : OnExteriorRow c r w) :
    KDirection realCyclotomic (w-v) := by
  let K := realCyclotomic
  have hdir (a b : ℝ) (ha : a ∈ K) (hb : b ∈ K) (hn : a ≠ 0 ∨ b ≠ 0)
      (t : ℝ) (h0 : (w-v) 0 = t*a) (h1 : (w-v) 1 = t*b) :
      KDirection K (w-v) := by
    let u : Plane := a • unitVec 0 + b • unitVec 1
    have u0 : u 0 = a := by simp [u, unitVec]
    have u1 : u 1 = b := by simp [u, unitVec]
    refine ⟨t,u,?_,?_,?_⟩
    · ext j
      fin_cases j
      · simpa [u0] using h0
      · simpa [u1] using h1
    · intro he
      have z0 : u 0 = 0 := by rw [he]; rfl
      have z1 : u 1 = 0 := by rw [he]; rfl
      rw [u0] at z0
      rw [u1] at z1
      exact hn.elim (fun h => h z0) (fun h => h z1)
    · intro j
      fin_cases j
      · change u 0 ∈ K
        rwa [u0]
      · change u 1 ∈ K
        rwa [u1]
  cases c
  · rcases hv.2 with ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 1 = Real.sqrt 3 * (2 - w 0) := by simpa using hw.2
      apply hdir 1 (-Real.sqrt 3) (by simp [K]) (K.neg_mem sqrt_three_mem_realCyclotomic)
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hv,hw']
    · subst r
      have hw' : w 1 = Real.sqrt 3 * w 0 := by simpa using hw.2
      apply hdir 1 (Real.sqrt 3) (by simp [K]) sqrt_three_mem_realCyclotomic
        (Or.inl one_ne_zero) ((w-v) 0)
      · ring
      · simp only [PiLp.sub_apply]
        nlinarith only [hv,hw']
  · rcases hv.2 with ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩ | ⟨hr,hv⟩
    · subst r
      have hw' : w 1 = 0 := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 0 = equalAreaSide := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hv,hw']) (by ring)
    · subst r
      have hw' : w 1 = equalAreaSide := by simpa using hw.2
      exact hdir 1 0 (by simp [K]) (by simp [K]) (Or.inl one_ne_zero)
        ((w-v) 0) (by ring) (by simp [hv,hw'])
    · subst r
      have hw' : w 0 = 0 := by simpa using hw.2
      exact hdir 0 1 (by simp [K]) (by simp [K]) (Or.inr one_ne_zero)
        ((w-v) 1) (by simp [hv,hw']) (by ring)

end CurvedDudeney.Zeta
