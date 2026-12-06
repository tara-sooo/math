import CurvedDudeney.EnumerationFree.FiniteGraph
import CurvedDudeney.Delta.Alternating

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney.EnumerationFree
open Set
open scoped BigOperators Classical

/-- Open selected carrier occurrence before synchronization. The point
is intrinsic; the placement is part of its ID. No measure on W is used. -/
structure CarrierState {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : WholeArcPartition F) where
  placement : Placement
  carrier : Fin W.count
  point : Plane
  selected : W.selected carrier = true
  interiorPoint : point ∈ Beta.arcOpen (W.arc carrier).arc

def CarrierState.placed {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x : CarrierState W) : Plane :=
  Beta.placementMotion D x.placement (W.arc x.carrier).owner x.point

def carrierCongruence {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x y : CarrierState W) : Prop :=
  y.placement = x.placement.other ∧ y.carrier = x.carrier ∧ y.point = x.point

def carrierOverlap {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x y : CarrierState W) : Prop :=
  x.placement = y.placement ∧ (W.arc x.carrier).owner ≠ (W.arc y.carrier).owner ∧
    x.placed = y.placed

def carrierExterior {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x : CarrierState W) : Prop :=
  x.placed ∈ frontier (outerRegion x.placement)

def carrierPass {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x : CarrierState W) : Prop :=
  InteriorTriple D x.placement x.placed

def carrierLink {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x y : CarrierState W) : Prop :=
  carrierCongruence x y ∨ carrierOverlap x y

/-- A finite nonbacktracking itinerary starting at a degree-one state.
The parity is explicit: congruence first, ordinary overlap second. -/
structure OpenItinerary {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (x : CarrierState W) where
  length : ℕ
  positive : 0 < length
  state : ℕ → CarrierState W
  start : state 0 = x
  step : ∀ j, j < length →
    if j%2=0 then carrierCongruence (state j) (state (j+1))
    else carrierOverlap (state j) (state (j+1))
  interiorRegular : ∀ j, 0<j → j<length →
    ¬ carrierPass (state j) ∧ ¬ carrierExterior (state j)
  stop : carrierPass (state length) ∨ carrierExterior (state length)
  noRepeat : ∀ j k, j≤length → k≤length → state j = state k → j=k

/-- Finite pass cut data. The carrier state set, not the full Jordan
frontier, is the subject of the first-return length/packing argument.
All fields are proof obligations of section 3. -/
structure PassCuts {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : WholeArcPartition F) where
  passes : Finset (CarrierState W)
  exactPass : ∀ x, x ∈ passes ↔ carrierPass x
  passBound : passes.card ≤ 2
  paths : ∀ x : {x : CarrierState W // x ∈ passes}, OpenItinerary x.val
  cuts : Finset (CarrierState W)
  exactCuts : ∀ x, x ∈ cuts ↔ ∃ p : {x : CarrierState W // x ∈ passes},
    ∃ j ≤ (paths p).length, (paths p).state j = x
  cutClosed : ∀ x ∈ cuts, ∀ y, carrierLink x y → y ∈ cuts
  exteriorCuts : Finset (CarrierState W)
  exteriorExact : ∀ x, x ∈ exteriorCuts ↔ x ∈ cuts ∧ carrierExterior x
  exteriorBound : exteriorCuts.card ≤ passes.card
  parity : exteriorCuts.card % 2 = passes.card % 2

/-- Every synchronized subarc is an ACTUAL arc of the same intrinsic
circle. All new interior endpoints come from a complete pass path.
Residual arcs are unchanged; a selected maximal segment can be split.
RetainedDiagram and Overlap are the old generic ID/endpoint types, not
a listed FiniteWitness or a virtual diagram. -/
structure SynchronizedIncidence {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : WholeArcPartition F) where
  cutData : PassCuts W
  diagram : RetainedDiagram D
  overlap : Overlap diagram
  arc : Fin diagram.edgeCount → IntrinsicArc D
  parent : Fin diagram.edgeCount → Fin W.count
  parentOwner : ∀ e, (arc e).owner = (W.arc (parent e)).owner
  parentContained : ∀ e, (arc e).arc.carrier ⊆ (W.arc (parent e)).arc.carrier
  parentCover : ∀ j, {x : Plane | ∃ e, parent e=j ∧ x ∈ (arc e).arc.carrier} =
    (W.arc j).arc.carrier
  disjointOpen : ∀ e f, e≠f → (arc e).owner=(arc f).owner →
    Disjoint (Beta.arcOpen (arc e).arc) (arc f).arc.carrier
  residualWhole : ∀ e, W.selected (parent e)=false →
    Beta.SameArc (arc e) (W.arc (parent e))
  selectedStraight : ∀ e, W.selected (parent e)=true → (arc e).arc.IsStraight
  newEndpoint : ∀ e b, Beta.arcEnd (arc e).arc b ∈ Beta.arcOpen (W.arc (parent e)).arc →
    ∃ x ∈ cutData.cuts, x.carrier=parent e ∧ x.point=Beta.arcEnd (arc e).arc b
  allCuts : ∀ x ∈ cutData.cuts, ∃ e b, parent e=x.carrier ∧
    Beta.arcEnd (arc e).arc b=x.point
  ownerExact : ∀ e, diagram.owner e=(arc e).owner
  endpoints : ∀ e b, diagram.vertex (diagram.endpoint e b)=Beta.arcEnd (arc e).arc b
  uniqueCorners : ∀ e f, diagram.endpoint e true=diagram.endpoint f true → e=f
  ownerCycle : ∀ e f, diagram.owner e=diagram.owner f →
    Relation.ReflTransGen (fun a b => diagram.next a=b) e f
  siteEq : ∀ c e f b d, diagram.site c e b=diagram.site c f d ↔
    diagram.placedVertex c e b=diagram.placedVertex c f d
  siteNext : ∀ c e, diagram.site c e true=diagram.site c (diagram.next e) false
  allSites : ∀ c s, ∃ e b, diagram.site c e b=s
  allOwners : ∀ c s i, i ∈ actualOwners D c (diagram.sitePoint c s) ↔
    ∃! e, diagram.owner e=i ∧ diagram.site c e true=s
  allMarks : ∀ c x, ActualMark D c x → ∃ s, diagram.sitePoint c s=x
  wholeTwin : ∀ c e f, e≠f → (overlap.twin (c,e)=(c,f) ↔
    (arc e).owner≠(arc f).owner ∧ Beta.arcPhysical c (arc e)=Beta.arcPhysical c (arc f))
  exterior : ∀ c e, overlap.twin (c,e)=(c,e) ↔
    Beta.arcPhysical c (arc e) ⊆ frontier (outerRegion c)
  exteriorStraight : ∀ c e, overlap.twin (c,e)=(c,e) → W.selected (parent e)=true
  radius : ℝ
  radiusPositive : 0<radius
  forward : Placement → Fin 3 → Bool
  sector : ∀ c s, SectorFamily D c (diagram.sitePoint c s) radius
  angle : Fin diagram.edgeCount → ℝ
  angleRange : ∀ e, 0<angle e ∧ angle e<2*Real.pi
  actualAngle : ∀ c e, let S := sector c (diagram.site c e true)
    ∃ j, j.val=diagram.owner e ∧ (S.sector j).angle=angle e ∧
      (if forward c (diagram.owner e) then
        PlacedArcGerm c (arc e) true (S.sector j).germs.incoming ∧
        PlacedArcGerm c (arc (diagram.next e)) false (S.sector j).germs.outgoing
      else
        PlacedArcGerm c (arc e) true (S.sector j).germs.outgoing ∧
        PlacedArcGerm c (arc (diagram.next e)) false (S.sector j).germs.incoming)
  angleSum : ∀ c s,
    (∑ e : Fin diagram.edgeCount, if diagram.site c e true=s then angle e else 0) =
      outerSectorAngle c (diagram.sitePoint c s)
  motionForward : ∀ i, (forward .source i=forward .target i) ↔ motionDet (D.motion i)=1
  overlapForward : ∀ e, overlap.twin e≠e → overlap.flip e =
    (forward e.1 (diagram.owner e.2) == forward e.1 (diagram.owner (overlap.twin e).2))

def CertifiedSynchronization : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
    ∀ W : WholeArcPartition F, Nonempty (SynchronizedIncidence W)

def cornerGraph {D : Three} (G : RetainedDiagram D) :
    BipartiteCorners (Fin G.edgeCount) (Fin (G.siteCount .source)) (Fin (G.siteCount .target)) :=
  ⟨fun e => G.site .source e true, fun e => G.site .target e true⟩

/-- Already verified abstract alternating-path construction, now on the
actual synchronized overlap. It is independent of any exterior model. -/
def SyncLeaf {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) :=
  Delta.FixedOf S.overlap.twin

def syncPartner {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) :
    SyncLeaf S → SyncLeaf S := Delta.occurrencePartner S.overlap

theorem syncPartner_involutive {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) :
    Function.Involutive (syncPartner S) := Delta.occurrencePartner_involutive S.overlap

theorem syncPartner_ne {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) (x : SyncLeaf S) :
    syncPartner S x ≠ x := Delta.occurrencePartner_ne S.overlap x

def syncPath {D : Three} {I : Incidence D} {F : Skeleton I}
    {W : WholeArcPartition F} (S : SynchronizedIncidence W) (x : SyncLeaf S) :
    EdgePath S.overlap := Delta.occurrencePath S.overlap x

end CurvedDudeney.EnumerationFree
