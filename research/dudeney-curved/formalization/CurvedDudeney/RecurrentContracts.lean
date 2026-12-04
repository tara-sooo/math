import CurvedDudeney.IncidenceGeometry
import CurvedDudeney.CoreCertificates

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

/-- The skeleton is produced from the certified incidence, not arbitrary
values of the old Skeleton fields. -/
def CertifiedSkeletonConstruction : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∃ F : Skeleton I, Beta.SkeletonCertificate F

abbrev ArcParameter := ↥(Set.Icc (0 : ℝ) 1)

/-- A material attachment carries its actual increasing or decreasing
parameter interval on the original material arc. -/
structure OrderedAttachment (D : Three) (G : MaterialGraph D)
    (e : Fin G.edgeCount) (b : Bool) where
  lo : ArcParameter
  hi : ArcParameter
  proper : lo < hi
  coordinate : ArcParameter → ArcParameter
  rangeExact : Set.range coordinate = {t | lo ≤ t ∧ t ≤ hi}
  continuous : Continuous coordinate
  order : StrictMono coordinate ∨ StrictAnti coordinate
  actual : ∀ t, (G.attachment e b).point t =
    (G.arc (G.endpoint e b)).arc.point (coordinate t)

/-- Actual determinant of the linear part of the isometry, including reflections. -/
def motionDet (g : Plane ≃ᵢ Plane) : ℝ :=
  let u := g (EuclideanSpace.single 0 1) - g 0
  let v := g (EuclideanSpace.single 1 1) - g 0
  u 0 * v 1 - u 1 * v 0

/-- Additional recurrence obligations beyond the proved abstract rank
calculation. All data refer to the SAME material graph and ray. -/
structure CoreGeometry {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) where
  ordered : ∀ e b, OrderedAttachment D C.graph e b
  positiveOrder : Fin C.graph.vertexCount → Bool
  attachmentOrder : ∀ e, StrictMono (ordered e false).coordinate ∨
    StrictAnti (ordered e false).coordinate
  /-- The sign of matching relative to the two chosen material orders.
  Alpha's positive-boundary order theorem and actual determinant give the equality. -/
  matchingSign : Fin C.graph.edgeCount → Bool
  matchingSignActual : ∀ e,
    (if matchingSign e then (1 : ℝ) else -1) =
      -(motionDet (C.graph.transport e)) *
      (if positiveOrder (C.graph.endpoint e false) then 1 else -1) *
      (if positiveOrder (C.graph.endpoint e true) then 1 else -1)
  matchOrdered : ∀ e t u,
    C.graph.transport e ((C.graph.attachment e false).point t) =
      (C.graph.attachment e true).point u →
    ∀ t' u', C.graph.transport e ((C.graph.attachment e false).point t') =
      (C.graph.attachment e true).point u' →
      (if matchingSign e then
        ((ordered e false).coordinate t < (ordered e false).coordinate t' ↔
          (ordered e true).coordinate u < (ordered e true).coordinate u')
       else
        ((ordered e false).coordinate t < (ordered e false).coordinate t' ↔
          (ordered e true).coordinate u' < (ordered e true).coordinate u))
  /-- The gap pairing is along adjacent intervals of the true partitions.
  No gap may be paired at an unrelated equal-coordinate point. -/
  gapAdjacent : ∀ f : Beta.EndpointFlag C.graph,
    let g := C.circuits.gapMate f
    Beta.flagPoint C.graph f = Beta.flagPoint C.graph g ∧
      Beta.flagVertex C.graph f = Beta.flagVertex C.graph g ∧
      ((C.graph.color f.1 ≠ C.graph.color g.1) ∨
        (f.1, f.2.1) ≠ (g.1, g.2.1))
  /-- Internal gap representatives charge actual marked owner occurrences.
  The charge and injectivity must be obtained from the local incidence. -/
  gapCharge : Beta.EndpointFlag C.graph → Placement × IntrinsicPoint D
  gapChargeActual : ∀ f ∈ C.circuits.gapRepresentative,
    C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 →
      (gapCharge f).1 = C.graph.color f.1 ∧
      (gapCharge f).2.owner = (C.graph.arc (Beta.flagVertex C.graph f)).owner ∧
      (gapCharge f).2.point = Beta.flagPoint C.graph f
  gapChargeMarked : ∀ f ∈ C.circuits.gapRepresentative,
    C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 →
      (gapCharge f).2.point ∈ I.marks (gapCharge f).1 (gapCharge f).2.owner
  gapChargeInjective : ∀ f g,
    f ∈ C.circuits.gapRepresentative → g ∈ C.circuits.gapRepresentative →
    C.graph.color f.1 = C.graph.color (C.circuits.gapMate f).1 →
    C.graph.color g.1 = C.graph.color (C.circuits.gapMate g).1 →
    gapCharge f = gapCharge g → f = g

def CertifiedCoreConstruction : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ∀ R : SimpleRay F, ∃ C : Beta.CertifiedCore R, Nonempty (CoreGeometry C)

end CurvedDudeney
