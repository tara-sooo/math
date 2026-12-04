import CurvedDudeney.RoundThree
import CurvedDudeney.Zeta.ArcPhase

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney

theorem exclude_three_v5 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverageArcs)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradictionArcs) : Three → False := by
  intro D
  obtain ⟨I, ⟨J⟩⟩ := cut D
  obtain ⟨F, S⟩ := skeleton D I J
  have hF := finiteResidual_v4 bad terminal J S
  obtain ⟨W⟩ := coverage D I J F S hF
  exact algebra D I J F S hF W
    (claim W.witness.model W.witness.listed W.witness.cover W.witness.pairing
      W.witness.admissible W.witness.metric)

theorem assemble_v5 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverageArcs)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradictionArcs) : MinimumFour := by
  refine ⟨Eta.upper, ?_⟩
  intro k hk hd
  by_cases hs : k < 3
  · exact Alpha.smallExclusion k hs hd
  · have he : k = 3 := by omega
    subst k
    obtain ⟨D⟩ := (dissection_iff triangle (square equalAreaSide) 3).mp hd
    exact exclude_three_v5 cut skeleton bad terminal coverage claim algebra D

theorem assemble_arbitrary_v5 (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverageArcs)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradictionArcs) : ArbitraryScaleMinimumFour :=
  assemble_arbitrary (assemble_v5 cut skeleton bad terminal coverage claim algebra)
    Eta.smallScaleRigidity

/-- Preserve the stronger all-finite-piece rigidity as part of the
integrated public result, rather than replacing it by the small-k form. -/
theorem assemble_v5_with_rigidity (cut : CertifiedCutExtraction)
    (skeleton : CertifiedSkeletonConstruction)
    (bad : CertifiedTwoBadFromInfinite)
    (terminal : CertifiedStraightTerminal)
    (coverage : CertifiedCoverageArcs)
    (claim : FiniteClaim sharedModels Admissible)
    (algebra : CertifiedEventContradictionArcs) :
    MinimumFour ∧ ArbitraryScaleMinimumFour ∧ SquareSideRigidity :=
  ⟨assemble_v5 cut skeleton bad terminal coverage claim algebra,
    assemble_arbitrary_v5 cut skeleton bad terminal coverage claim algebra,
    Eta.squareSideRigidity⟩


end CurvedDudeney
