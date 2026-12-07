import CurvedDudeney.CoreCertificates
import CurvedDudeney.Beta.EnumerationFree

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Beta
open Set
open scoped BigOperators

def RankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I) (R : SimpleRay F),
    Nonempty (RecurrentCore R)

def Deliverables : Prop := BuildSkeleton ∧ InfiniteRay ∧ RankReduction

/-- Strengthened scope: only the skeleton actually produced by the
construction, and a ray of that skeleton, enter the recurrence proof. -/
def CertifiedInfiniteRay : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
    SkeletonCertificate F → ¬ FiniteResidual F → Nonempty (SimpleRay F)

def CertifiedRankReduction : Prop :=
  ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
    SkeletonCertificate F → ∀ R : SimpleRay F, Nonempty (CertifiedCore R)

theorem certifiedInfiniteRay_of_local
    (h : ∀ (D : Three) (I : Incidence D), LocalContactUnique I) :
    CertifiedInfiniteRay := by
  intro D I F C hf
  exact infiniteRay_of_local C (h D I) hf

theorem certifiedInfiniteRay_of_orbitConstruction
    (h : ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
      SkeletonCertificate F → Nonempty (OrbitSaturation F)) :
    CertifiedInfiniteRay := by
  intro D I F C hf
  obtain ⟨E⟩ := h D I F C
  exact infiniteRay_of_orbits E hf

/-- Integration adapter without weakening the finite or infinite branch:
all users of the skeleton receive its actual certificate. -/
theorem exclude_three_certified (a : CutExtraction) (b : CertifiedBuildSkeleton)
    (d : ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
      SkeletonCertificate F → FiniteResidual F → False)
    (g : CertifiedInfiniteRay) (r : CertifiedRankReduction)
    (terminal : ∀ (D : Three) (I : Incidence D) (F : Skeleton I)
      (R : SimpleRay F), CertifiedCore R → False) : Three → False := by
  intro D
  obtain ⟨I⟩ := a D
  obtain ⟨F, C⟩ := b D I
  by_cases hf : FiniteResidual F
  · exact d D I F C hf
  · obtain ⟨R⟩ := g D I F C hf
    obtain ⟨G⟩ := r D I F C R
    exact terminal D I F R G

#print axioms ordinaryTransport_unique
#print axioms ordinaryTransport_point
#print axioms walk_repeat
#print axioms finite_range_of_repeat
#print axioms injective_walk_of_infinite
#print axioms finite_seed_union
#print axioms finite_or_hits_exception
#print axioms exceptional_value_of_hit
#print axioms finite_exceptional_values
#print axioms finite_reachable_by_size
#print axioms finite_gap_family
#print axioms infiniteRay_of_orbits
#print axioms finite_initialStates
#print axioms localCover_eq
#print axioms orbitSaturation_of_local
#print axioms infiniteRay_of_local
#print axioms certifiedInfiniteRay_of_local
#print axioms attachment_physical
#print axioms attachment_ordinary
#print axioms rank_count
#print axioms signed_endpoint_cancel
#print axioms signed_rotation_step
#print axioms signed_rotation_reverse
#print axioms circuit_angle_cancel
#print axioms circuit_angle_nonzero_impossible
#print axioms phaseTail_antitone
#print axioms phaseCore_nonempty
#print axioms phaseCore_compact
#print axioms some_phaseCore_nonempty
#print axioms phaseCore_forward
#print axioms phaseCore_backward
#print axioms rankTwo_of_gapCount
#print axioms recurrentCore_of_certificates
#print axioms exclude_three_certified

end CurvedDudeney.Beta
