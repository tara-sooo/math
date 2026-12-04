import CurvedDudeney.Delta
import CurvedDudeney.Epsilon
import CurvedDudeney.ProjectionAPI
import CurvedDudeney.Zeta.Phase

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

/-- The event bridge must use the actual two-color edge paths, not arbitrary
pairing data. The general projection contradiction is independent of Events. -/
def EventContradiction (models : List Model) : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I) (W : FiniteWitness D models),
    FiniteResidual F → Events W.pairing → False

theorem finite (models : List Model) (coverage : Delta.Coverage models)
    (claim : FiniteClaim models Admissible) (algebra : EventContradiction models) :
    FiniteCase := by
  intro D I F h
  obtain ⟨W⟩ := coverage D I F h
  exact algebra D I F W h
    (claim W.model W.listed W.cover W.pairing W.admissible W.metric)

/-- The remaining phase bridge is geometric: the equations must arise from
the actual alternating paths in W. The remaining field/diagram bridge
must convert their rationality into actual K-affine and raw-incidence data. -/
theorem eventContradiction_of_bridges (models : List Model)
    (phaseBridge : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (W : FiniteWitness D models), FiniteResidual F → Events W.pairing →
        Nonempty (PhaseEquations W.pairing))
    (projectionBridge : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (W : FiniteWitness D models), FiniteResidual F →
      ∀ Q : PhaseEquations W.pairing, RationalPhase Q.delta →
        (∀ a : ℕ, a < W.model.groups → RationalPhase (Q.phase a)) →
        ∃ K : Subfield ℝ, FieldObstruction K ∧ Nonempty (ActualProjection K W.diagram)) :
    EventContradiction models := by
  intro D I F W hF hE
  obtain ⟨Q⟩ := phaseBridge D I F W hF hE
  obtain ⟨hd, hgroups⟩ := Q.rational W.admissible.1 hE
  obtain ⟨K, hK, ⟨A⟩⟩ := projectionBridge D I F W hF Q hd hgroups
  exact projection_contradiction_diagram K W.diagram hK A


/-- Actual linear columns and actual pass carriers have these rational-angle
representations once the geometric phase-to-direction bridge is supplied. -/
structure RationalDirectionData {D : Three} (G : RetainedDiagram D) where
  motionPhase : Fin 3 → ℚ
  reflection : Fin 3 → Bool
  firstColumn : ∀ i,
    (D.motion i (unitVec 0) - D.motion i 0) 0 =
      Real.cos ((motionPhase i : ℝ) * Real.pi) ∧
    (D.motion i (unitVec 0) - D.motion i 0) 1 =
      Real.sin ((motionPhase i : ℝ) * Real.pi)
  secondColumn : ∀ i,
    (D.motion i (unitVec 1) - D.motion i 0) 0 =
      (if reflection i then 1 else -1) * Real.sin ((motionPhase i : ℝ) * Real.pi) ∧
    (D.motion i (unitVec 1) - D.motion i 0) 1 =
      (if reflection i then -1 else 1) * Real.cos ((motionPhase i : ℝ) * Real.pi)
  pass : ∀ c p, p ∈ G.passCarrier c →
    ∃ (q : ℚ) (t : ℝ),
      (p.2 - p.1) 0 = t * Real.cos ((q : ℝ) * Real.pi) ∧
      (p.2 - p.1) 1 = t * Real.sin ((q : ℝ) * Real.pi)

theorem RationalDirectionData.control {D : Three} {G : RetainedDiagram D}
    (A : RationalDirectionData G) : DirectionControl realCyclotomic G := by
  constructor
  · intro i v hv j
    let L := (D.motion i).toRealLinearIsometryEquiv
    have hL : L v = v 0 • L (unitVec 0) + v 1 • L (unitVec 1) := calc
      L v = L (v 0 • unitVec 0 + v 1 • unitVec 1) := congrArg L (plane_decompose v)
      _ = _ := by rw [map_add, map_smul, map_smul]
    have h := congrArg (fun w : Plane => w j) hL
    simp [L, IsometryEquiv.toRealLinearIsometryEquiv_apply] at h
    have hc := cos_rat_pi_mem (A.motionPhase i)
    have hs := sin_rat_pi_mem (A.motionPhase i)
    have hsign (b : Bool) : (if b then (1 : ℝ) else -1) ∈ realCyclotomic := by
      cases b <;> simp
    have hsign' (b : Bool) : (if b then (-1 : ℝ) else 1) ∈ realCyclotomic := by
      cases b <;> simp
    have hcol0 (a : Fin 2) : (D.motion i (unitVec 0) - D.motion i 0) a ∈ realCyclotomic := by
      fin_cases a
      · change (D.motion i (unitVec 0) - D.motion i 0) 0 ∈ realCyclotomic
        rw [(A.firstColumn i).1]
        exact hc
      · change (D.motion i (unitVec 0) - D.motion i 0) 1 ∈ realCyclotomic
        rw [(A.firstColumn i).2]
        exact hs
    have hcol1 (a : Fin 2) : (D.motion i (unitVec 1) - D.motion i 0) a ∈ realCyclotomic := by
      fin_cases a
      · change (D.motion i (unitVec 1) - D.motion i 0) 0 ∈ realCyclotomic
        rw [(A.secondColumn i).1]
        exact realCyclotomic.mul_mem (hsign _) hs
      · change (D.motion i (unitVec 1) - D.motion i 0) 1 ∈ realCyclotomic
        rw [(A.secondColumn i).2]
        exact realCyclotomic.mul_mem (hsign' _) hc
    change (D.motion i v - D.motion i 0) j =
      v 0 * (D.motion i (unitVec 0) - D.motion i 0) j +
      v 1 * (D.motion i (unitVec 1) - D.motion i 0) j at h
    rw [h]
    exact realCyclotomic.add_mem (realCyclotomic.mul_mem (hv 0) (hcol0 j))
      (realCyclotomic.mul_mem (hv 1) (hcol1 j))
  · intro c p hp
    obtain ⟨q,t,hx,hy⟩ := A.pass c p hp
    let w : Plane := Real.cos ((q : ℝ) * Real.pi) • unitVec 0 +
      Real.sin ((q : ℝ) * Real.pi) • unitVec 1
    have wx : w 0 = Real.cos ((q : ℝ) * Real.pi) := by simp [w, unitVec]
    have wy : w 1 = Real.sin ((q : ℝ) * Real.pi) := by simp [w, unitVec]
    refine ⟨t,w,?_,?_,?_⟩
    · ext j
      fin_cases j
      · simpa [wx] using hx
      · simpa [wy] using hy
    · intro h
      have hx' : w 0 = 0 := by rw [h]; rfl
      have hy' : w 1 = 0 := by rw [h]; rfl
      rw [wx] at hx'
      rw [wy] at hy'
      nlinarith [Real.sin_sq_add_cos_sq ((q : ℝ) * Real.pi)]
    · intro j
      fin_cases j
      · change w 0 ∈ realCyclotomic
        rw [wx]; exact cos_rat_pi_mem q
      · change w 1 ∈ realCyclotomic
        rw [wy]; exact sin_rat_pi_mem q

/-- The event implication with the actual-path adapter and the remaining
phase-to-direction/raw-incidence proof obligations explicitly supplied. -/
theorem eventContradiction_of_actual (models : List Model)
    (phaseData : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (W : FiniteWitness D models), FiniteResidual F → Events W.pairing →
        Nonempty (ActualLeafPhases W))
    (projectionData : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (W : FiniteWitness D models), FiniteResidual F →
        ∀ A : ActualLeafPhases W, RationalPhase A.steps.delta →
          (∀ a : ℕ, a < W.model.groups → RationalPhase (A.phase a)) →
          Nonempty (ActualProjection realCyclotomic W.diagram)) :
    EventContradiction models := by
  intro D I F W hF hE
  obtain ⟨A⟩ := phaseData D I F W hF hE
  obtain ⟨hd,hg⟩ := A.rational hE
  obtain ⟨P⟩ := projectionData D I F W hF A hd hg
  exact projection_contradiction_diagram realCyclotomic W.diagram realCyclotomic_obstruction P

end CurvedDudeney.Zeta
