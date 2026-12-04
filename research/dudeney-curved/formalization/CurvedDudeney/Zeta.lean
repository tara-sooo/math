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

end CurvedDudeney.Zeta
