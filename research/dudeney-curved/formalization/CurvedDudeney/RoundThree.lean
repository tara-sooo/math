import CurvedDudeney.RoundTwo
import CurvedDudeney.StraightClosure
import CurvedDudeney.Eta.RoundTwoImpl
import CurvedDudeney.PhysicalPhaseContracts

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney

/-- R4 eliminates infinite residual saturation directly. The old
recurrence certificates and circularity are not parameters. -/
theorem finiteResidual_v4 (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal) {D : Three} {I : Incidence D}
    (J : IncidenceGeometry I) {F : Skeleton I} (S : Beta.SkeletonCertificate F) :
    FiniteResidual F := by
  by_contra h
  exact terminal D I J F S (bad D I J F S h)

theorem exclude_three_v4 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverage)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : Three → False := by
  intro D
  obtain ⟨I, ⟨J⟩⟩ := cut D
  obtain ⟨F, S⟩ := skeleton D I J
  have hF := finiteResidual_v4 bad terminal J S
  obtain ⟨W⟩ := coverage D I J F S hF
  exact algebra D I J F S hF W
    (claim W.witness.model W.witness.listed W.witness.cover W.witness.pairing
      W.witness.admissible W.witness.metric)

theorem assemble_v4 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverage)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : MinimumFour := by
  refine ⟨Eta.upper, ?_⟩
  intro k hk hd
  by_cases hs : k < 3
  · exact Alpha.smallExclusion k hs hd
  · have he : k = 3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude_three_v4 cut skeleton bad terminal coverage claim algebra D

theorem assemble_arbitrary_v4 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverage)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) : ArbitraryScaleMinimumFour :=
  assemble_arbitrary (assemble_v4 cut skeleton bad terminal coverage claim algebra)
    Eta.smallScaleRigidity

/-- Preserve the stronger all-finite-piece rigidity as part of the
integrated public result, rather than replacing it by the small-k form. -/
theorem assemble_v4_with_rigidity (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverage)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradiction) :
    MinimumFour ∧ ArbitraryScaleMinimumFour ∧ SquareSideRigidity :=
  ⟨assemble_v4 cut skeleton bad terminal coverage claim algebra,
    assemble_arbitrary_v4 cut skeleton bad terminal coverage claim algebra,
    Eta.squareSideRigidity⟩

/-- Round-three event bridge retains its actual physical chart throughout.
The legacy arbitrary RealizationProvider is NOT a required input. -/
theorem certifiedEvent_v4 (H : Zeta.PhaseGeometryProvider)
    (R : Zeta.PassPathProvider) (P : Zeta.ProjectionProvider) :
    CertifiedEventContradiction :=
  certifiedEvent_from_physical (certifiedPhysicalPhase_of_geometry H R) P

end CurvedDudeney
