import CurvedDudeney.Epsilon.EnumerationFree.ActualChart
import CurvedDudeney.Epsilon.EnumerationFree.FirstDecode
import CurvedDudeney.Epsilon.EnumerationFree.SecondWitness
import CurvedDudeney.EnumerationFree.RoundFive

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Epsilon
open EnumerationFree
open scoped BigOperators Matrix Classical

section Chart
variable {D : Three} {I : Incidence D} {F : Skeleton I}
  {W : WholeArcPartition F} {S : SynchronizedIncidence W}
  {E : ExteriorData S} {C : CornerComponents E} {Q : EndpointClasses C}
  {B : StripWords Q} (H : HolonomyData B)

/-- The first exact encoding with actual fixed-polygon geometry and the
tag-level boundary partition as explicit remaining supply. -/
def firstEncodingOfGeometry (R : RationalMotionCoefficients H)
    (J : FirstBoundaryInventory H) (G : RawExteriorGeometry J.paths) :
    ActualCoordinateEncoding H :=
  firstEncodingOfBoundary H (actualChart H R J.paths G) (H.alignment 0)
    (actualChart_step H R J.paths G) (actualChart_tip H R J.paths G) J

theorem first_area_of_geometry (R : RationalMotionCoefficients H)
    (J : FirstBoundaryInventory H) (G : RawExteriorGeometry J.paths) : False :=
  first_area_from_actual_system H (firstEncodingOfGeometry H R J G)

theorem second_area_of_geometry (P : PreservingData H) (A : EndpointCircuitSupply H)
    (paths : ExteriorSidePaths E) (G : RawExteriorGeometry paths)
    (h : IdentityHolonomy H) (hc : Q.c+2=E.m) : False :=
  second_area_of_circuit H P A (directedTangentsOfGeometry H paths G) h paths hc

end Chart

/-- Conditional provider with only actual polygon geometry and the physical boundary inventory left to supply. -/
theorem certifiedFirstArea_of_geometry
    (supply : ∀ A : ActualFiniteInstance, RationalMotionCoefficients A.holonomy →
      ∃ J : FirstBoundaryInventory A.holonomy, Nonempty (RawExteriorGeometry J.paths)) :
    CertifiedFirstArea := by
  intro A R
  obtain ⟨J,⟨G⟩⟩ := supply A R
  exact ⟨firstEncodingOfGeometry A.holonomy R J G⟩

/-- Conditional provider with actual endpoint circuit products and raw exterior geometry. -/
theorem certifiedIdentityArea_of_geometry
    (supply : ∀ A : ActualFiniteInstance, PreservingData A.holonomy →
      ∃ paths : ExteriorSidePaths A.exterior, Nonempty (RawExteriorGeometry paths) ∧
        Nonempty (EndpointCircuitSupply A.holonomy)) : CertifiedIdentityArea := by
  intro A P hc h
  obtain ⟨paths,⟨G⟩,⟨O⟩⟩ := supply A P
  exact ⟨secondEncodingOfCircuit A.holonomy P O
    (directedTangentsOfGeometry A.holonomy paths G) h paths⟩

end CurvedDudeney.Epsilon
