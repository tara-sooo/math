import CurvedDudeney.Delta
import CurvedDudeney.Epsilon
import CurvedDudeney.Zeta.Projection
import CurvedDudeney.Zeta.Phase
import CurvedDudeney.Zeta.Field

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Zeta

def FieldObstruction (K : Subfield ℝ) : Prop :=
  UnitSquareSide ∉ K ∧ Real.sqrt 3 ∈ K

/-- Direction vector over K, without assuming the length is in K. -/
def KDirection (K : Subfield ℝ) (v : Plane) : Prop :=
  ∃ (t : ℝ) (w : Plane), v = t • w ∧ w ≠ 0 ∧ ∀ i : Fin 2, w i ∈ K

def DirectionControl (K : Subfield ℝ) {D : Three} (G : RetainedDiagram D) : Prop :=
  (∀ (i : Fin 3) (v : Plane), (∀ j : Fin 2, v j ∈ K) →
    ∀ j : Fin 2, (D.motion i v - D.motion i 0) j ∈ K) ∧
  ∀ c p, p ∈ G.passCarrier c → KDirection K (p.2 - p.1)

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

/-- Coordinates in the common similarity with square side one. -/
def normalizedPoint (v : Plane) : Point :=
  (v 0 / equalAreaSide, v 1 / equalAreaSide)

/-- The source occurrence list is computed from intrinsic tags. Coincident
coordinates do not identify tags; every edge ID is included exactly once
in the cycle of its owner. -/
def retainedCycle {D : Three} (G : RetainedDiagram D)
    (forward : Fin 3 → Bool) (i : Fin 3) : List DirectedEdge :=
  ((List.finRange G.edgeCount).filter fun e => G.owner e == i).map fun e =>
    (normalizedPoint (G.placedVertex .source e (!forward i)),
     normalizedPoint (G.placedVertex .source e (forward i)))

/-- Closedness follows from the intrinsic successor permutation; the
coordinates of distinct tags are never required to be distinct. -/
theorem retainedCycle_closed {D : Three} (G : RetainedDiagram D)
    (forward : Fin 3 → Bool) (i : Fin 3) :
    CycleClosed (retainedCycle G forward i) := by
  let es := (List.finRange G.edgeCount).filter fun e => G.owner e == i
  let p (b : Bool) (e : Fin G.edgeCount) :=
    normalizedPoint (G.placedVertex .source e b)
  have hp := (Equiv.Perm.map_finRange_perm G.next).filter (fun e => G.owner e == i)
  have hp' : (es.map G.next).Perm es := by
    simpa only [es, List.filter_map, Function.comp_def, G.sameOwner] using hp
  have hnext (e : Fin G.edgeCount) : p true e = p false (G.next e) := by
    simp only [p, (G.coordinates e true).1, (G.coordinates (G.next e) false).1,
      G.closedCycle]
  have h := hp'.map (p false)
  have hb : (es.map (p true)).Perm (es.map (p false)) := by
    simpa only [List.map_map, Function.comp_def, ← hnext] using h
  cases he : forward i
  · simpa only [CycleClosed, retainedCycle, es, p, he, Bool.not_false, List.map_map,
      Function.comp_def, Prod.fst, Prod.snd] using hb
  · simpa only [CycleClosed, retainedCycle, es, p, he, Bool.not_true, List.map_map,
      Function.comp_def, Prod.fst, Prod.snd] using hb.symm

/-- The coordinate unit vectors used for the actual Euclidean motion. -/
def unitVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem plane_decompose (v : Plane) :
    v = v 0 • unitVec 0 + v 1 • unitVec 1 := by
  ext j
  fin_cases j <;> simp [unitVec]

/-- A genuine isometry is affine (Mazur–Ulam), and the direction-control
premise gives the four entries of its linear part over K. -/
def affineOfMotion (K : Subfield ℝ) (f : Plane ≃ᵢ Plane)
    (hK : ∀ j k : Fin 2, (f (unitVec k) - f 0) j ∈ K) : AffineK K :=
  ⟨⟨(f (unitVec 0) - f 0) 0, hK 0 0⟩,
   ⟨(f (unitVec 1) - f 0) 0, hK 0 1⟩,
   ⟨(f (unitVec 0) - f 0) 1, hK 1 0⟩,
   ⟨(f (unitVec 1) - f 0) 1, hK 1 1⟩,
   (f 0) 0 / equalAreaSide, (f 0) 1 / equalAreaSide⟩

theorem affineOfMotion_actual (K : Subfield ℝ) (f : Plane ≃ᵢ Plane)
    (hK : ∀ j k : Fin 2, (f (unitVec k) - f 0) j ∈ K) (v : Plane) :
    (affineOfMotion K f hK).apply (normalizedPoint v) = normalizedPoint (f v) := by
  let L := f.toRealLinearIsometryEquiv
  have hL : L v = v 0 • L (unitVec 0) + v 1 • L (unitVec 1) := calc
    L v = L (v 0 • unitVec 0 + v 1 • unitVec 1) := congrArg L (plane_decompose v)
    _ = _ := by rw [map_add, map_smul, map_smul]
  have h (j : Fin 2) := congrArg (fun w : Plane => w j) hL
  have h0 := h 0
  have h1 := h 1
  simp [L, IsometryEquiv.toRealLinearIsometryEquiv_apply] at h0 h1
  apply Prod.ext
  · simp only [AffineK.apply, AffineK.lin, affineOfMotion, normalizedPoint]
    field_simp [ne_of_gt equalAreaSide_pos]
    simp only [PiLp.sub_apply]
    nlinarith only [h0]
  · simp only [AffineK.apply, AffineK.lin, affineOfMotion, normalizedPoint]
    field_simp [ne_of_gt equalAreaSide_pos]
    simp only [PiLp.sub_apply]
    nlinarith only [h1]

theorem affineOfMotion_detSign (K : Subfield ℝ) (f : Plane ≃ᵢ Plane)
    (hK : ∀ j k : Fin 2, (f (unitVec k) - f 0) j ∈ K) :
    (affineOfMotion K f hK).determinant = 1 ∨
      (affineOfMotion K f hK).determinant = -1 := by
  let L := f.toRealLinearIsometryEquiv
  have hnorm (v : Plane) :
      (L v 0)^2 + (L v 1)^2 = (v 0)^2 + (v 1)^2 := by
    have h := congrArg (fun x : ℝ => x^2) (L.norm_map v)
    change ‖L v‖ ^ 2 = ‖v‖ ^ 2 at h
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at h
    exact h
  have h0 := hnorm (unitVec 0)
  have h1 := hnorm (unitVec 1)
  have h2 := hnorm (unitVec 0 + unitVec 1)
  simp [unitVec] at h0 h1 h2
  have hdot : L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 0 +
      L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 1 = 0 := by
    nlinarith only [h0, h1, h2]
  have hs : (L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1)^2 = 1 := by
    calc
      _ = ((L (EuclideanSpace.single 0 1) 0)^2 + (L (EuclideanSpace.single 0 1) 1)^2) *
          ((L (EuclideanSpace.single 1 1) 0)^2 + (L (EuclideanSpace.single 1 1) 1)^2) -
          (L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 0 +
            L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 1)^2 := by ring
      _ = 1 := by rw [h0, h1, hdot]; norm_num
  have hd : (affineOfMotion K f hK).determinant ^ 2 = 1 := by
    simpa [AffineK.determinant, affineOfMotion, unitVec, L,
      IsometryEquiv.toRealLinearIsometryEquiv_apply] using hs
  have hh : ((affineOfMotion K f hK).determinant - 1) *
      ((affineOfMotion K f hK).determinant + 1) = 0 := by nlinarith only [hd]
  rcases mul_eq_zero.mp hh with h | h
  · left; linarith
  · right; linarith

/-- The exact geometric inputs still needed from the actual diagram.
The affine maps must represent the actual piece motions, and the rewrite
certificates must come from the raw common incidence subdivision. -/
structure ActualProjection (K : Subfield ℝ) {D : Three} (G : RetainedDiagram D) where
  forward : Fin 3 → Bool
  affine : Fin 3 → AffineK K
  actualMotion : ∀ (i : Fin 3) (v : Plane),
    (affine i).apply (normalizedPoint v) = normalizedPoint (D.motion i v)
  detSign : ∀ i, (affine i).determinant = 1 ∨ (affine i).determinant = -1
  closed : ∀ i, CycleClosed (retainedCycle G forward i)
  rawSource : EdgeRewrite K (joinCycles (retainedCycle G forward))
    (triangleEdges UnitSquareSide)
  rawTarget : EdgeRewrite K (joinCycles fun i =>
    (affine i).transport (retainedCycle G forward i)) squareEdges

/-- Delta's event-independent interface, applied to the actual retained
diagram, with the raw incidence certificates as explicit proof data. -/
theorem projection_contradiction_diagram (K : Subfield ℝ) {D : Three}
    (G : RetainedDiagram D) (hK : FieldObstruction K) (A : ActualProjection K G) :
    False :=
  projection_contradiction_cycles K UnitSquareSide hK.1 hK.2
    (retainedCycle G A.forward) A.affine A.closed A.detSign A.rawSource A.rawTarget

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


theorem realCyclotomic_obstruction : FieldObstruction realCyclotomic :=
  ⟨unitSquareSide_not_mem_realCyclotomic, sqrt_three_mem_realCyclotomic⟩

/-- The four linear coefficients are obtained from the actual isometries,
using just the motion half of DirectionControl. -/
def directionAffine (K : Subfield ℝ) {D : Three} (G : RetainedDiagram D)
    (h : DirectionControl K G) (i : Fin 3) : AffineK K :=
  affineOfMotion K (D.motion i) (fun j k => h.1 i (unitVec k) (by
    intro a
    by_cases ha : a = k
    · simp [unitVec, ha]
    · simp [unitVec, ha]) j)

/-- Handoff to Delta: the only further inputs are the two raw-incidence
rewrite certificates, with genuine flat removals over K. -/
theorem projection_contradiction_of_directionControl (K : Subfield ℝ)
    {D : Three} (G : RetainedDiagram D) (hK : FieldObstruction K)
    (h : DirectionControl K G) (forward : Fin 3 → Bool)
    (hsource : EdgeRewrite K (joinCycles (retainedCycle G forward))
      (triangleEdges UnitSquareSide))
    (htarget : EdgeRewrite K (joinCycles fun i =>
      (directionAffine K G h i).transport (retainedCycle G forward i)) squareEdges) : False :=
  projection_contradiction_cycles K UnitSquareSide hK.1 hK.2
    (retainedCycle G forward) (directionAffine K G h)
    (retainedCycle_closed G forward)
    (fun i => affineOfMotion_detSign K (D.motion i) _)
    hsource htarget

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
