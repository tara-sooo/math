import CurvedDudeney.Delta
import CurvedDudeney.Epsilon
import CurvedDudeney.Zeta.Projection
import CurvedDudeney.Zeta.Phase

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

end CurvedDudeney.Zeta
