import CurvedDudeney.RecurrentContracts
import CurvedDudeney.Gamma

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.Gamma
open Set

/-- Each interval in a two-partition is an actual ordered subarc of the
same root material arc, with the common cut parameter. -/
structure OrderedSplit (whole : Arc) (parts : Bool → Arc) where
  cut : ArcParameter
  interiorCut : (0 : ℝ) < cut.val ∧ cut.val < 1
  parameter : Bool → ArcParameter → ArcParameter
  order : ∀ b, StrictMono (parameter b) ∨ StrictAnti (parameter b)
  rangeExact : ∀ b, Set.range (parameter b) =
    (if b then {t | cut ≤ t} else {t | t ≤ cut})
  actual : ∀ b t, (parts b).point t = whole.point (parameter b t)

/-- This return is tied to Beta's strengthened certificate and original
ray. The first-return condition uses both owner and phase, not a fitted
abstract exchange. -/
structure OrderedRootReturn {D : Three} {I : Incidence D} {F : Skeleton I}
    {R : SimpleRay F} (C : Beta.CertifiedCore R) where
  rootReturn : RootReturn C.toRecurrentCore
  rootPhase : Placement
  phaseActual : ∀ n, (R.visit (rootReturn.time n)).next = rootPhase
  firstReturn : ∀ n j, rootReturn.time n < j → j < rootReturn.time (n+1) →
    ¬ ((R.visit j).next = rootPhase ∧
      (R.visit j).atPoint.owner = (C.graph.arc rootReturn.root).owner ∧
      (R.visit j).atPoint.point ∈ rootReturn.exchange.whole.carrier)
  domainIndex : Bool ≃ Bool
  rangeIndex : Bool ≃ Bool
  domainOrder : OrderedSplit rootReturn.exchange.whole
    (fun b => rootReturn.exchange.domain (domainIndex b))
  rangeOrder : OrderedSplit rootReturn.exchange.whole
    (fun b => rootReturn.exchange.range (rangeIndex b))
  branchParameter : Bool → (ArcParameter ≃ ArcParameter)
  branchOrder : ∀ b, StrictMono (branchParameter b) ∨ StrictAnti (branchParameter b)
  branchActual : ∀ b t,
    rootReturn.exchange.branchMap b ((rootReturn.exchange.domain b).point t) =
      (rootReturn.exchange.range b).point (branchParameter b t)
  /-- The entire branch word is an actual chain, not merely realized at
  one sampled orbit point. The endpoints may have multiple branches. -/
  trace : Bool → Plane → ℕ → State D
  traceStart : ∀ b p, p ∈ Beta.arcOpen (rootReturn.exchange.domain b) →
    (trace b p 0).atPoint.owner = (C.graph.arc rootReturn.root).owner ∧
    (trace b p 0).atPoint.point = p ∧ (trace b p 0).next = rootPhase
  traceStep : ∀ b p, p ∈ Beta.arcOpen (rootReturn.exchange.domain b) →
    ∀ j : Fin (rootReturn.words b).length,
      ActualLink C.graph ((rootReturn.words b).get j)
        (trace b p j.val) (trace b p (j.val+1)) ∧
      (trace b p (j.val+1)).next = (trace b p j.val).next.other
  traceFinish : ∀ b p, p ∈ Beta.arcOpen (rootReturn.exchange.domain b) →
    let q := trace b p (rootReturn.words b).length
    q.atPoint.owner = (C.graph.arc rootReturn.root).owner ∧ q.next = rootPhase ∧
      q.atPoint.point = rootReturn.exchange.branchMap b p
  traceFirst : ∀ b p, p ∈ Beta.arcOpen (rootReturn.exchange.domain b) →
    ∀ j, 0 < j → j < (rootReturn.words b).length →
      ¬ ((trace b p j).next = rootPhase ∧
        (trace b p j).atPoint.owner = (C.graph.arc rootReturn.root).owner ∧
        (trace b p j).atPoint.point ∈ rootReturn.exchange.whole.carrier)

theorem circular_of_ordered_root_fixed {D : Three} {I : Incidence D}
    {F : Skeleton I} {R : SimpleRay F} (C : Beta.CertifiedCore R)
    (W : OrderedRootReturn C) (o : Plane)
    (h : ∀ b, W.rootReturn.exchange.branchMap b o = o) : C.graph.Circular :=
  circular_of_root_fixed C.toRecurrentCore W.rootReturn o h

end CurvedDudeney.Gamma
