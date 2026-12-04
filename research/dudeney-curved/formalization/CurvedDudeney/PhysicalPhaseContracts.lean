import CurvedDudeney.Zeta.RoundTwoImpl

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney

/-- Retain the actual chart throughout. The labels are generated from this
certificate; there is no universal realization claim about arbitrary
abstract ActualLeafPhases. -/
structure PhysicalPhaseCertificate {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : CertifiedFiniteWitness F) where
  orientation : Zeta.OrientedIncidence W
  mixed : Zeta.MixedMotions D
  labels : Zeta.ChartLeafData W mixed
  passPaths : Zeta.PassPathReachability W

def CertifiedPhysicalPhaseData : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : CertifiedFiniteWitness F, Events W.witness.pairing →
        Nonempty (PhysicalPhaseCertificate W)

theorem certifiedPhysicalPhase_of_geometry (H : Zeta.PhaseGeometryProvider)
    (R : Zeta.PassPathProvider) : CertifiedPhysicalPhaseData := by
  intro D I J F S hF W hE
  obtain ⟨O,E⟩ := H D I J F S hF W
  obtain ⟨M⟩ := Zeta.mixedMotions_of_anchor O hE.2.1
  exact ⟨⟨O,M,Zeta.chartLeafData W M E,R D I J F S hF W⟩⟩

theorem PhysicalPhaseCertificate.direction {D : Three} {I : Incidence D}
    {F : Skeleton I} {W : CertifiedFiniteWitness F}
    (A : PhysicalPhaseCertificate W) (hE : Events W.witness.pairing) :
    Zeta.DirectionControl Zeta.realCyclotomic W.witness.diagram := by
  obtain ⟨hd,hg⟩ := (A.labels.toActual A.orientation).rational hE
  exact A.labels.control_of_passPaths hd hg A.passPaths

theorem certifiedEvent_from_physical (phase : CertifiedPhysicalPhaseData)
    (projection : Zeta.ProjectionProvider) : CertifiedEventContradiction := by
  intro D I J F S hF W hE
  obtain ⟨A⟩ := phase D I J F S hF W hE
  obtain ⟨P⟩ := projection W.provenance Zeta.realCyclotomic (A.direction hE)
  exact projection_contradiction_certified Zeta.realCyclotomic_obstruction P

end CurvedDudeney
