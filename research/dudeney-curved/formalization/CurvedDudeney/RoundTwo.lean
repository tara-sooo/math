import CurvedDudeney.Alpha
import CurvedDudeney.Beta
import CurvedDudeney.Gamma.OrderedReturn
import CurvedDudeney.Delta
import CurvedDudeney.SharedChecker
import CurvedDudeney.TaggedProjection
import CurvedDudeney.Zeta
import CurvedDudeney.Eta

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney

/-- No arbitrary Incidence, Skeleton or abstract graph is used by the
second-round infinite branch. -/
def CertifiedCircularity : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ (R : SimpleRay F) (C : Beta.CertifiedCore R),
        CoreGeometry C → C.graph.Circular

def CertifiedTerminal : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ (R : SimpleRay F) (C : Beta.CertifiedCore R),
        CoreGeometry C → C.graph.Circular → False

/-- The actual event bridge retains the phase data and the raw incidence
certificate of the SAME witness. It does not import or assume coverage. -/
def CertifiedPhaseData : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing →
        Nonempty (Zeta.ActualLeafPhases W.witness)

def CertifiedProjectionData : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ (W : CertifiedFiniteWitness F) (A : Zeta.ActualLeafPhases W.witness),
        Zeta.RationalPhase A.steps.delta →
        (∀ a : ℕ, a < W.witness.model.groups → Zeta.RationalPhase (A.phase a)) →
        ∃ h : Zeta.DirectionControl Zeta.realCyclotomic W.witness.diagram,
          Nonempty (ProjectionProvenance W.provenance Zeta.realCyclotomic h)

def CertifiedEventContradiction : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing → False

theorem certifiedEvent_of_bridges (phase : CertifiedPhaseData)
    (projection : CertifiedProjectionData) : CertifiedEventContradiction := by
  intro D I J F S hF W hE
  obtain ⟨A⟩ := phase D I J F S hF W hE
  obtain ⟨hd,hg⟩ := A.rational hE
  obtain ⟨h, ⟨P⟩⟩ := projection D I J F S hF W A hd hg
  exact projection_contradiction_certified Zeta.realCyclotomic_obstruction P

theorem certifiedRay_from_incidence {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I}
    (S : Beta.SkeletonCertificate F) (h : ¬ FiniteResidual F) :
    Nonempty (SimpleRay F) :=
  Beta.infiniteRay_of_local S J.localUnique h

/-- All remaining providers are explicit proof parameters. Alpha's small
piece exclusion and Eta's unconditional upper bound are actual theorems. -/
theorem exclude_three_v2 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction) (core : CertifiedCoreConstruction)
    (circle : CertifiedCircularity) (terminal : CertifiedTerminal)
    (coverage : CertifiedCoverage) (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : Three → False := by
  intro D
  obtain ⟨I, ⟨J⟩⟩ := cut D
  obtain ⟨F, S⟩ := skeleton D I J
  by_cases hF : FiniteResidual F
  · obtain ⟨W⟩ := coverage D I J F S hF
    exact algebra D I J F S hF W
      (claim W.witness.model W.witness.listed W.witness.cover W.witness.pairing
        W.witness.admissible W.witness.metric)
  · obtain ⟨R⟩ := certifiedRay_from_incidence J S hF
    obtain ⟨C, ⟨G⟩⟩ := core D I J F S R
    exact terminal D I J F S R C G (circle D I J F S R C G)

theorem assemble_v2 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction) (core : CertifiedCoreConstruction)
    (circle : CertifiedCircularity) (terminal : CertifiedTerminal)
    (coverage : CertifiedCoverage) (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : MinimumFour := by
  refine ⟨Eta.upper, ?_⟩
  intro k hk hd
  by_cases hs : k < 3
  · exact Alpha.smallExclusion k hs hd
  · have he : k = 3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude_three_v2 cut skeleton core circle terminal coverage claim algebra D

end CurvedDudeney
