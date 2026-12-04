import CurvedDudeney.FiniteGeometry
import CurvedDudeney.ProjectionAPI

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set
open scoped BigOperators

structure WholeArcPartition {D : Three} {I : Incidence D} (F : Skeleton I) where
  count : ℕ
  arc : Fin count → IntrinsicArc D
  selected : Fin count → Bool
  selectedExact : ∀ a : IntrinsicArc D,
    (∃ b ∈ F.selected, Beta.SameArc a b) ↔
      ∃ i, selected i = true ∧ Beta.SameArc a (arc i)
  cover : ∀ i : Fin 3, {p : Plane | ∃ j, (arc j).owner = i ∧
    p ∈ (arc j).arc.carrier} = frontier (D.pieces i)
  disjointInterior : ∀ i j, i ≠ j → (arc i).owner = (arc j).owner →
    Disjoint (Beta.arcOpen (arc i).arc) (arc j).arc.carrier
  residualOpen : ∀ i, selected i = false → ∀ p : IntrinsicPoint D,
    p.owner = (arc i).owner → p.point ∈ Beta.arcOpen (arc i).arc →
      ¬ Beta.Selected F p ∧ p ∉ F.residual
  residualEnd : ∀ i b, selected i = false →
    ∃ p : IntrinsicPoint D, p.owner = (arc i).owner ∧
      p.point = Beta.arcEnd (arc i).arc b ∧ (p ∈ F.residual ∨ Beta.Selected F p)
  wholeResidualMatch : ∀ c j, selected j = false →
    ∃! k, selected k = false ∧ (arc k).owner ≠ (arc j).owner ∧
      Beta.arcPhysical c (arc k) = Beta.arcPhysical c (arc j)

def CertifiedWholeArcPartition : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      Nonempty (WholeArcPartition F)

/-- Raw subdivision may extend the actual intrinsic partition but may
not add new retained arcs. Carrier/owner equivalence permits harmless
reparametrization. -/
structure PartitionExtension {D : Three} {I : Incidence D} {F : Skeleton I}
    (W : WholeArcPartition F) (B : FiniteBoundary F) where
  ids : Fin W.count ≃ Fin B.count
  sameArc : ∀ j, Beta.SameArc (W.arc j) (B.arc (ids j))
  sameSelected : ∀ j, W.selected j = B.selected (ids j)

/-- Real boundary germ of an actual arc at a specified endpoint. This is
local carrier equality, NOT a direction condition on its remote chord. -/
def PlacedArcGerm {D : Three} (c : Placement) (a : IntrinsicArc D)
    (b : Bool) (g : Arc) : Prop :=
  let x := Beta.placementMotion D c a.owner (Beta.arcEnd a.arc b)
  g.start = x ∧ ∃ r : ℝ, 0 < r ∧
    Beta.arcPhysical c a ∩ Metric.ball x r = g.carrier ∩ Metric.ball x r

/-- ID of the intrinsic corner to which an endpoint flag belongs. -/
def arcCorner {D : Three} (G : RetainedDiagram D)
    (e : Fin G.edgeCount) (b : Bool) : Fin G.edgeCount :=
  if b then e else G.next.symm e

/-- One edge per actual compact arc. All fields refer to the same
finite partition; no virtual step, artificial site or chord-sector
collinearity is needed. Angles come from actual local sectors. -/
structure ArcDiagramProvenance {D : Three} {I : Incidence D}
    {F : Skeleton I} (B : FiniteBoundary F)
    (G : RetainedDiagram D) (O : Overlap G) where
  arcID : Fin G.edgeCount ≃ Fin B.count
  ownerExact : ∀ e, G.owner e = (B.arc (arcID e)).owner
  endpointExact : ∀ e b,
    G.vertex (G.endpoint e b) = Beta.arcEnd (B.arc (arcID e)).arc b
  intrinsicSiteEq : ∀ e f b d, G.endpoint e b = G.endpoint f d ↔
    G.owner e = G.owner f ∧ G.vertex (G.endpoint e b) = G.vertex (G.endpoint f d)
  distinctCorners : ∀ e f, G.endpoint e true = G.endpoint f true → e = f
  oneOwnerCycle : ∀ e f, G.owner e = G.owner f →
    Relation.ReflTransGen (fun a b => G.next a = b) e f
  selectedStraight : ∀ e, B.selected (arcID e) = true → (B.arc (arcID e)).arc.IsStraight
  actualSiteEq : ∀ c e f b d,
    G.site c e b = G.site c f d ↔ G.placedVertex c e b = G.placedVertex c f d
  siteCorner : ∀ c e, G.site c e true = G.site c (G.next e) false
  allSites : ∀ c s, ∃ e b, G.site c e b = s
  wholeTwin : ∀ c e f, e ≠ f → (O.twin (c,e) = (c,f) ↔
    G.owner e ≠ G.owner f ∧ Beta.arcPhysical c (B.arc (arcID e)) =
      Beta.arcPhysical c (B.arc (arcID f)))
  leafSelected : ∀ c e, O.twin (c,e) = (c,e) → B.selected (arcID e) = true
  residualTwin : ∀ c e, B.selected (arcID e) = false →
    O.twin (c,e) ≠ (c,e) ∧ B.selected (arcID (O.twin (c,e)).2) = false
  actualBoundary : ∀ c e b, G.owner e ∈ actualOwners D c (G.placedVertex c e b)
  genuinePassExact : ∀ c x, x ∈ G.genuinePass c ↔ ActualPass B c x
  passCarrierExact : ∀ c v w, (v,w) ∈ G.passCarrier c ↔
    ∃ e, B.selected (arcID e) = true ∧
      v = G.placedVertex c e false ∧ w = G.placedVertex c e true ∧
      ∃ x ∈ G.genuinePass c, x ∈ Beta.placementMotion D c
        (B.arc (arcID e)).owner '' Beta.arcOpen (B.arc (arcID e)).arc
  /-- At every real site the only missing owner is an actual straight pass. -/
  ownerExactAtSite : ∀ c s i, i ∈ actualOwners D c (G.sitePoint c s) ↔
    (∃ e, G.owner e = i ∧ G.site c e true = s) ∨
    (InteriorTriple D c (G.sitePoint c s) ∧
      ∃ e, G.owner e = i ∧ B.selected (arcID e) = true ∧
        G.sitePoint c s ∈ Beta.placementMotion D c i '' Beta.arcOpen (B.arc (arcID e)).arc)
  markedSite : ∀ c x, ActualMark D c x → ∃ s, G.sitePoint c s = x
  /-- Double contact of the two flags of a corner is an ordinary
  two-owner site. Parallel graph edges remain distinct corner IDs. -/
  doubleContact : ∀ c e,
    O.twin (c,e) ≠ (c,e) → O.twin (c,G.next e) ≠ (c,G.next e) →
    arcCorner G (O.twin (c,e)).2 (if O.flip (c,e) then false else true) =
      arcCorner G (O.twin (c,G.next e)).2 (if O.flip (c,G.next e) then true else false) →
    (actualOwners D c (G.placedVertex c e true)).card = 2 ∧
      G.placedVertex c e true ∈ interior (outerRegion c)
  radius : ℝ
  radiusPos : 0 < radius
  forward : Placement → Fin 3 → Bool
  angle : Fin G.edgeCount → ℝ
  angleRange : ∀ e, 0 < angle e ∧ angle e < 2 * Real.pi
  /-- The selected actual sector matches both adjacent actual carrier
  germs. The same angle is used in both placements, including pi. -/
  sectorsAt : ∀ c s, SectorFamily D c (G.sitePoint c s) radius
  actualAngle : ∀ c e,
    let S := sectorsAt c (G.site c e true)
    ∃ j, j.val = G.owner e ∧ (S.sector j).angle = angle e ∧
      (if forward c (G.owner e) then
        PlacedArcGerm c (B.arc (arcID e)) true (S.sector j).germs.incoming ∧
        PlacedArcGerm c (B.arc (arcID (G.next e))) false (S.sector j).germs.outgoing
      else
        PlacedArcGerm c (B.arc (arcID e)) true (S.sector j).germs.outgoing ∧
        PlacedArcGerm c (B.arc (arcID (G.next e))) false (S.sector j).germs.incoming)
  omittedAngle : ∀ c s (j : {i : Fin 3 // i ∈ actualOwners D c (G.sitePoint c s)}),
    (¬ ∃ e, G.owner e = j.val ∧ G.site c e true = s) →
    ((sectorsAt c s).sector j).angle = Real.pi
  /-- Positive traversal under the actual motion, including reflection. -/
  motionForward : ∀ i, (forward .source i = forward .target i) ↔
    motionDet (D.motion i) = 1
  overlapForward : ∀ e, O.twin e ≠ e → O.flip e =
    (forward e.1 (G.owner e.2) == forward e.1 (G.owner (O.twin e).2))

/-- Directed endpoint list of actual raw atoms in positive piece order.
A curved atom contributes only its two actual endpoints. -/
def rawAtomEdge {D : Three} {I : Incidence D} {F : Skeleton I}
    (B : FiniteBoundary F) (forward : Placement → Fin 3 → Bool)
    (c : Placement) (i : Fin (B.rawCount c)) : Zeta.DirectedEdge :=
  let a := B.raw c i
  let g := Beta.placementMotion D c a.owner
  (Zeta.normalizedPoint (g (Beta.arcEnd a.arc (!forward c a.owner))),
   Zeta.normalizedPoint (g (Beta.arcEnd a.arc (forward c a.owner))))

def arcChord {D : Three} (G : RetainedDiagram D)
    (forward : Placement → Fin 3 → Bool) (c : Placement)
    (e : Fin G.edgeCount) : Zeta.DirectedEdge :=
  (Zeta.normalizedPoint (G.placedVertex c e (!forward c (G.owner e))),
   Zeta.normalizedPoint (G.placedVertex c e (forward c (G.owner e))))

/-- A chain of directed real endpoints. No assumption that the connecting
chord is inside the piece, or that distinct arcs have distinct chords. -/
inductive EndpointChain : Zeta.Point → Zeta.Point → List Zeta.DirectedEdge → Prop
  | nil (p : Zeta.Point) : EndpointChain p p []
  | cons (p q r : Zeta.Point) (es : List Zeta.DirectedEdge) :
      EndpointChain q r es → EndpointChain p r ((p,q)::es)

/-- Actual collinearity in normalized coordinates, allowing any real
parameter (no rational-length or injective-projection requirement). -/
def ChordLine (u v p : Zeta.Point) : Prop :=
  ∃ t : ℝ, p.1 - u.1 = t * (v.1-u.1) ∧ p.2-u.2 = t * (v.2-u.2)

def exteriorEdges : Placement → List Zeta.DirectedEdge
  | .source => Zeta.triangleEdges UnitSquareSide
  | .target => Zeta.squareEdges

def ownerArcIndices {D : Three} (G : RetainedDiagram D) (i : Fin 3) :
    List (Fin G.edgeCount) :=
  (List.finRange G.edgeCount).filter (fun e => G.owner e == i)

def allArcIndices {D : Three} (G : RetainedDiagram D) : List (Fin G.edgeCount) :=
  ownerArcIndices G 0 ++ ownerArcIndices G 1 ++ ownerArcIndices G 2

/-- The exact same actual raw occurrence list is grouped first by retained
parents, then by exterior sides after canceling actual opposing twins.
All indexing is by real atom IDs. There are no raw step indices or bundles. -/
structure RawAtomOrder {D : Three} {I : Incidence D} {F : Skeleton I}
    {B : FiniteBoundary F} {G : RetainedDiagram D} {O : Overlap G}
    (P : ArcDiagramProvenance B G O) where
  parentAtoms : (c : Placement) → Fin G.edgeCount → List (Fin (B.rawCount c))
  parentNonempty : ∀ c e, parentAtoms c e ≠ []
  parentExact : ∀ c e i, i ∈ parentAtoms c e ↔ B.parent c i = P.arcID e
  parentPerm : ∀ c, ((allArcIndices G).flatMap (parentAtoms c)).Perm (List.finRange (B.rawCount c))
  parentChain : ∀ c e, EndpointChain (arcChord G P.forward c e).1
    (arcChord G P.forward c e).2 ((parentAtoms c e).map (rawAtomEdge B P.forward c))
  residualSingleton : ∀ c e, B.selected (P.arcID e) = false → (parentAtoms c e).length = 1
  multiPass : ∀ c e, 1 < (parentAtoms c e).length →
    (G.placedVertex c e false,G.placedVertex c e true) ∈ G.passCarrier c
  parentLine : ∀ c e, 1 < (parentAtoms c e).length → ∀ i ∈ parentAtoms c e, ∀ b : Bool,
    ChordLine (arcChord G P.forward c e).1 (arcChord G P.forward c e).2
      (if b then (rawAtomEdge B P.forward c i).2 else (rawAtomEdge B P.forward c i).1)
  /-- Additional atom endpoints are exactly genuine passes on the parent.
  In particular an arbitrary ordinary subdivision is not a new required
  K-direction. -/
  splitAtPass : ∀ c e i b, i ∈ parentAtoms c e →
    let x := Beta.placementMotion D c (B.raw c i).owner (Beta.arcEnd (B.raw c i).arc b)
    x ≠ G.placedVertex c e false → x ≠ G.placedVertex c e true → x ∈ G.genuinePass c
  passSplit : ∀ c e x, x ∈ G.genuinePass c →
    x ∈ Beta.placementMotion D c (B.arc (P.arcID e)).owner '' Beta.arcOpen (B.arc (P.arcID e)).arc →
    ∃ i ∈ parentAtoms c e, ∃ b : Bool,
      x = Beta.placementMotion D c (B.raw c i).owner (Beta.arcEnd (B.raw c i).arc b)
  rawTwinReverse : ∀ c i, B.twin c i ≠ i →
    rawAtomEdge B P.forward c (B.twin c i) =
      ((rawAtomEdge B P.forward c i).2,(rawAtomEdge B P.forward c i).1)
  outerAtoms : (c : Placement) → Fin (exteriorEdges c).length → List (Fin (B.rawCount c))
  outerNonempty : ∀ c j, outerAtoms c j ≠ []
  outerPerm : ∀ c, ((List.finRange (exteriorEdges c).length).flatMap (outerAtoms c)).Perm
    ((List.finRange (B.rawCount c)).filter (fun i => B.twin c i == i))
  outerChain : ∀ c j, EndpointChain ((exteriorEdges c).get j).1
    ((exteriorEdges c).get j).2 ((outerAtoms c j).map (rawAtomEdge B P.forward c))
  outerCarrier : ∀ c j i, i ∈ outerAtoms c j →
    Beta.arcPhysical c (B.raw c i) ⊆ {x | OnExteriorRow c
      (if c = .source then j.val else 3+j.val) x}
  outerLine : ∀ c j i, i ∈ outerAtoms c j → ∀ b : Bool,
    ChordLine ((exteriorEdges c).get j).1 ((exteriorEdges c).get j).2
      (if b then (rawAtomEdge B P.forward c i).2 else (rawAtomEdge B P.forward c i).1)

/-- Event-independent actual finite data, before any model, cover, metric
or finite claim is constructed. -/
structure ArcDiagramData {D : Three} {I : Incidence D} (F : Skeleton I) where
  boundary : FiniteBoundary F
  diagram : RetainedDiagram D
  overlap : Overlap diagram
  provenance : ArcDiagramProvenance boundary diagram overlap
  atoms : RawAtomOrder provenance

def CertifiedArcDiagram : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      Nonempty (ArcDiagramData F)

def CertifiedArcDiagramFromPartition : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      ∀ W : WholeArcPartition F, ∃ A : ArcDiagramData F,
        Nonempty (PartitionExtension W A.boundary)

theorem certifiedArcDiagram_of_partition (W : CertifiedWholeArcPartition)
    (A : CertifiedArcDiagramFromPartition) : CertifiedArcDiagram := by
  intro D I J F S hF
  obtain ⟨P⟩ := W D I J F S hF
  obtain ⟨G,_⟩ := A D I J F S hF P
  exact ⟨G⟩

/-- Multiplicity is counted by actual corner edge ID, NOT by the
simple adjacency relation used for connectivity. -/
def arcDegree {D : Three} (G : RetainedDiagram D)
    (c : Placement) (s : Fin (G.siteCount c)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Fin G.edgeCount => G.site c e true = s)).card

def arcWedgeUnits (c : Placement) (x : Plane) : ℤ := by
  classical
  exact if x ∈ interior (outerRegion c) then 12
    else if OuterCorner c x then (if c = .source then 2 else 3) else 6

def arcCharge {D : Three} (G : RetainedDiagram D)
    (c : Placement) (s : Fin (G.siteCount c)) : ℤ :=
  (if c = .source then 1 else -1) *
    (arcWedgeUnits c (G.sitePoint c s) - 6 * ((actualOwners D c (G.sitePoint c s)).card : ℤ))

/-- Full component rank E - V + 1, with all unnamed sites and all
parallel corner occurrences retained. Connectedness implies E+1≥V;
the graph proof supplies the tree characterization. -/
def arcComponentRank {D : Three} (G : RetainedDiagram D) (x : DiagramSite G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Fin G.edgeCount =>
    Relation.ReflTransGen (cornerLink G) x ⟨.source,G.site .source e true⟩)).card + 1 -
      ((Finset.univ.filter (fun s : Fin (G.siteCount .source) =>
        Relation.ReflTransGen (cornerLink G) x ⟨.source,s⟩)).card +
       (Finset.univ.filter (fun s : Fin (G.siteCount .target) =>
        Relation.ReflTransGen (cornerLink G) x ⟨.target,s⟩)).card)

/-- Actual arc witness: the old generator plan, named sites, run rows and
same physical corner-graph cover remain mandatory. -/
structure CertifiedFiniteWitnessArcs {D : Three} {I : Incidence D} (F : Skeleton I) where
  witness : FiniteWitness D sharedModels
  boundary : FiniteBoundary F
  provenance : ArcDiagramProvenance boundary witness.diagram witness.overlap
  atoms : RawAtomOrder provenance
  plan : GeneratorPlan witness.model
  passCounts : plan.ft = (witness.diagram.genuinePass .source).card ∧
    plan.fs = (witness.diagram.genuinePass .target).card
  tripleCounts : plan.t.triples = I.interiorTriples .source ∧
    plan.s.triples = I.interiorTriples .target
  profileSite : (c : Placement) →
    Fin (match c with | .source => plan.t.sites.length | .target => plan.s.sites.length) →
      Fin (witness.diagram.siteCount c)
  profileInjective : ∀ c, Function.Injective (profileSite c)
  profileActual : ∀ c s, (∃ j, profileSite c j = s) ↔
    witness.diagram.sitePoint c s ∈ frontier (outerRegion c) ∧
    (OuterCorner c (witness.diagram.sitePoint c s) ∨
      ExteriorJunction D c (witness.diagram.sitePoint c s))
  sourceProfilePorts : ∀ i : Fin plan.t.sites.length,
    (plan.t.sites.get i).ports =
      (actualOwners D .source (witness.diagram.sitePoint .source (profileSite .source i))).card - 1
  targetProfilePorts : ∀ i : Fin plan.s.sites.length,
    (plan.s.sites.get i).ports =
      (actualOwners D .target (witness.diagram.sitePoint .target (profileSite .target i))).card - 1
  sourceProfileName : ∀ i : Fin plan.t.sites.length,
    witness.namedSite .source (profileSite .source i) = some i.val
  targetProfileName : ∀ i : Fin plan.s.sites.length,
    witness.namedSite .target (profileSite .target i) =
      some ((Delta.baseProfile true plan.t plan.ft).degrees.length + i.val)
  sourceProfileOwner : ∀ i : Fin plan.t.sites.length,
    ∃ l : Fin witness.model.leaves.length,
      (leafAt witness.model l).start = i.val ∧
      (witness.edgeOf l).1 = .source ∧
      (witness.diagram.owner (witness.edgeOf l).2).val = plan.sourceInput.owners[i.val]!
  targetProfileOwner : ∀ i : Fin plan.s.sites.length,
    ∃ l : Fin witness.model.leaves.length,
      (leafAt witness.model l).start =
        (Delta.baseProfile true plan.t plan.ft).degrees.length + i.val ∧
      (witness.edgeOf l).1 = .target ∧
      (witness.diagram.owner (witness.edgeOf l).2).val = plan.targetInput.owners[i.val]!
  /-- Each exterior model row is the actual side of the same leaf;
  internal rows must be actual selected straight-run carriers. -/
  exteriorRow : ∀ i : Fin witness.model.leaves.length,
    (leafAt witness.model i).row < 7 →
    ∀ b, OnExteriorRow (witness.edgeOf i).1 (leafAt witness.model i).row
      (witness.diagram.placedVertex (witness.edgeOf i).1 (witness.edgeOf i).2 b)
  internalRun : ∀ i j : Fin witness.model.leaves.length,
    7 ≤ (leafAt witness.model i).row →
    (leafAt witness.model i).row = (leafAt witness.model j).row →
      (witness.edgeOf i).1 = (witness.edgeOf j).1 ∧
      ∃ v w : Plane, v ≠ w ∧ ∀ b,
        (∃ a : ℝ, witness.diagram.placedVertex (witness.edgeOf i).1 (witness.edgeOf i).2 b = v + a • (w-v)) ∧
        (∃ a : ℝ, witness.diagram.placedVertex (witness.edgeOf j).1 (witness.edgeOf j).2 b = v + a • (w-v))
  namedInjective : ∀ c d s t n,
    witness.namedSite c s = some n → witness.namedSite d t = some n →
      (⟨c,s⟩ : DiagramSite witness.diagram) = ⟨d,t⟩
  namesInRange : ∀ c s n, witness.namedSite c s = some n → n < witness.model.degrees.length
  allNames : ∀ n, n < witness.model.degrees.length → ∃ c s, witness.namedSite c s = some n
  namedDegree : ∀ c s n, witness.namedSite c s = some n →
    witness.model.degrees[n]! = arcDegree witness.diagram c s
  namedCharge : ∀ c s n, witness.namedSite c s = some n →
    witness.model.charges[n]! = arcCharge witness.diagram c s
  unnamedDegreeCharge : ∀ c s, witness.namedSite c s = none →
    arcDegree witness.diagram c s = 2 ∧ arcCharge witness.diagram c s = 0
  namedRank : ∀ c s n, witness.namedSite c s = some n →
    witness.cover.h (witness.cover.blockAt n) =
      (arcComponentRank witness.diagram ⟨c,s⟩ : ℤ) + 1
  coverActual : ∀ c d s t n m,
    witness.namedSite c s = some n → witness.namedSite d t = some m →
    (witness.cover.blockAt n = witness.cover.blockAt m ↔
      Relation.ReflTransGen (cornerLink witness.diagram)
        (⟨c,s⟩ : DiagramSite witness.diagram) ⟨d,t⟩)


def CertifiedCoverageArcs : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      Nonempty (CertifiedFiniteWitnessArcs F)

end CurvedDudeney
