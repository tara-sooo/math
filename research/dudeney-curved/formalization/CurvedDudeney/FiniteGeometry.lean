import CurvedDudeney.RecurrentContracts
import CurvedDudeney.Delta.GenerationProof
import CurvedDudeney.Delta.Pairing
import CurvedDudeney.ModelUniverse

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

/-- Selected maximal carriers and whole residual arcs partition each
intrinsic boundary. Endpoints are actual, not coordinates of a formal path. -/
structure FiniteBoundary {D : Three} {I : Incidence D} (F : Skeleton I) where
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
  /-- Straight carriers can be subdivided independently in the two
  placements. No simultaneous straight-orbit closure is assumed. -/
  rawCount : Placement → ℕ
  raw : (c : Placement) → Fin (rawCount c) → IntrinsicArc D
  parent : (c : Placement) → Fin (rawCount c) → Fin count
  parentOwner : ∀ c i, (raw c i).owner = (arc (parent c i)).owner
  parentContained : ∀ c i, (raw c i).arc.carrier ⊆ (arc (parent c i)).arc.carrier
  refineCover : ∀ c j, {p : Plane | ∃ i, parent c i = j ∧
    p ∈ (raw c i).arc.carrier} = (arc j).arc.carrier
  rawDisjoint : ∀ c i j, i ≠ j → (raw c i).owner = (raw c j).owner →
    Disjoint (Beta.arcOpen (raw c i).arc) (raw c j).arc.carrier
  wholeResidual : ∀ c i, selected (parent c i) = false →
    (raw c i).arc.carrier = (arc (parent c i)).arc.carrier
  twin : (c : Placement) → Fin (rawCount c) → Fin (rawCount c)
  twinInvolution : ∀ c, Function.Involutive (twin c)
  twinExterior : ∀ c i, twin c i = i ↔
    Beta.arcPhysical c (raw c i) ⊆ frontier (outerRegion c)
  twinOwner : ∀ c i, twin c i ≠ i → (raw c (twin c i)).owner ≠ (raw c i).owner
  twinWhole : ∀ c i, Beta.arcPhysical c (raw c (twin c i)) =
    Beta.arcPhysical c (raw c i)

def NoncollinearTurn (x y z : Plane) : Prop :=
  (y 0 - x 0) * (z 1 - y 1) - (y 1 - x 1) * (z 0 - y 0) ≠ 0

def slotLink {D : Three} {G : RetainedDiagram D} (O : Overlap G)
    (c : Placement) (a b : Fin G.edgeCount × Bool) : Prop :=
  (G.owner a.1 = G.owner b.1 ∧ G.endpoint a.1 a.2 = G.endpoint b.1 b.2) ∨
  (O.twin (c, a.1) = (c, b.1) ∧ O.twin (c, a.1) ≠ (c, a.1) ∧
    b.2 = (if O.flip (c, a.1) then !a.2 else a.2))

/-- A true straight pass is an interior triple traversed by an actual
selected carrier. An angle-pi retained corner is NOT such a pass. -/
def ActualPass {D : Three} {I : Incidence D} {F : Skeleton I}
    (B : FiniteBoundary F) (c : Placement) (x : Plane) : Prop :=
  InteriorTriple D c x ∧ ∃ j, B.selected j = true ∧
    x ∈ Beta.placementMotion D c (B.arc j).owner '' Beta.arcOpen (B.arc j).arc

/-- Provenance of the formal diagram. No embedding or containment condition
is imposed on the formal nonlinear path's artificial middle vertex. -/
structure RetainedProvenance {D : Three} {I : Incidence D} {F : Skeleton I}
    (B : FiniteBoundary F) (G : RetainedDiagram D) (O : Overlap G) where
  radius : ℝ
  radiusPos : 0 < radius
  parentPath : Fin B.count → List (Fin G.edgeCount)
  nonemptyPath : ∀ p, (parentPath p).length > 0
  edgesExactly : ((List.finRange B.count).flatMap parentPath).Perm (List.finRange G.edgeCount)
  edgeParent : Fin G.edgeCount → Fin B.count
  parentExact : ∀ e p, e ∈ parentPath p ↔ edgeParent e = p
  ownerExact : ∀ e, G.owner e = (B.arc (edgeParent e)).owner
  pathStart : ∀ p e, (parentPath p).head? = some e →
    G.vertex (G.endpoint e false) = (B.arc p).arc.start
  pathFinish : ∀ p e, (parentPath p).getLast? = some e →
    G.vertex (G.endpoint e true) = (B.arc p).arc.finish
  pathSuccessor : ∀ p e f, (e,f) ∈ (parentPath p).zip (parentPath p).tail →
    G.next e = f
  oneOwnerCycle : ∀ e f, G.owner e = G.owner f →
    Relation.ReflTransGen (fun a b => G.next a = b) e f
  straightPath : ∀ p, (B.arc p).arc.IsStraight → (parentPath p).length = 1
  selectedPath : ∀ p, B.selected p = true → (parentPath p).length = 1
  nonlinearPath : ∀ p, ¬ (B.arc p).arc.IsStraight →
    ∃ (e₀ e₁ e₂ e₃ : Fin G.edgeCount), parentPath p = [e₀,e₁,e₂,e₃] ∧
      ∃ (X : FirstExit (B.arc p).arc radius) (a : Arc),
        a.start = (B.arc p).arc.finish ∧ a.finish = (B.arc p).arc.start ∧
        a.carrier = (B.arc p).arc.carrier ∧
        ∃ Y : FirstExit a radius,
          G.vertex (G.endpoint e₀ true) = X.point ∧
          G.vertex (G.endpoint e₂ true) = Y.point ∧
          ∀ e ∈ [e₀,e₁,e₂], NoncollinearTurn
            (G.vertex (G.endpoint e false)) (G.vertex (G.endpoint e true))
            (G.vertex (G.endpoint (G.next e) true))
  /-- Overlap on formal pieces is induced by actual raw whole matches.
  The paired retained edges lie on the paths of those actual parent arcs. -/
  twinOrigin : ∀ c e, O.twin (c,e) ≠ (c,e) →
    ∃ i : Fin (B.rawCount c), B.twin c i ≠ i ∧
      B.parent c i = edgeParent e ∧ B.parent c (B.twin c i) = edgeParent (O.twin (c,e)).2 ∧
      (B.raw c i).arc.carrier = (B.arc (edgeParent e)).arc.carrier ∧
      (B.raw c (B.twin c i)).arc.carrier = (B.arc (edgeParent (O.twin (c,e)).2)).arc.carrier
  leavesSelected : ∀ c e, O.twin (c,e) = (c,e) → B.selected (edgeParent e) = true
  siteCorner : ∀ c e, G.site c e true = G.site c (G.next e) false
  artificial : (c : Placement) → Fin (G.siteCount c) → Bool
  artificialExact : ∀ c e b, artificial c (G.site c e b) = true ↔
    (if b then (parentPath (edgeParent e)).getLast? ≠ some e
     else (parentPath (edgeParent e)).head? ≠ some e)
  actualBoundary : ∀ c e b, artificial c (G.site c e b) = false →
    G.owner e ∈ actualOwners D c (G.placedVertex c e b)
  actualSiteEq : ∀ c e f b d,
    artificial c (G.site c e b) = false → artificial c (G.site c f d) = false →
    (G.site c e b = G.site c f d ↔ G.placedVertex c e b = G.placedVertex c f d)
  virtualSiteEq : ∀ c e f b d,
    artificial c (G.site c e b) = true → artificial c (G.site c f d) = true →
    (G.site c e b = G.site c f d ↔
      Relation.ReflTransGen (slotLink O c) (e,b) (f,d))
  allSites : ∀ c s, ∃ e b, G.site c e b = s
  genuinePassExact : ∀ c x, x ∈ G.genuinePass c ↔ ActualPass B c x
  passCarrierExact : ∀ c v w, (v,w) ∈ G.passCarrier c ↔
    ∃ p, B.selected p = true ∧
      v = Beta.placementMotion D c (B.arc p).owner (B.arc p).arc.start ∧
      w = Beta.placementMotion D c (B.arc p).owner (B.arc p).arc.finish ∧
      ∃ x ∈ G.genuinePass c,
        x ∈ Beta.placementMotion D c (B.arc p).owner '' Beta.arcOpen (B.arc p).arc
  /-- Angle of the retained corner at the finish of e, intrinsic under
  congruence. It remains a retained corner even if its angle equals pi. -/
  angle : Fin G.edgeCount → ℝ
  angleRange : ∀ e, 0 < angle e ∧ angle e < 2 * Real.pi
  forward : Placement → Fin 3 → Bool
  actualAngle : ∀ c e, artificial c (G.site c e true) = false →
    ∃ S : SectorFamily D c (G.placedVertex c e true) radius,
      ∃ j, j.val = G.owner e ∧ (S.sector j).angle = angle e ∧
      ∃ t u : ℝ, 0 < t ∧ 0 < u ∧
        (S.sector j).incomingExit.point - G.placedVertex c e true =
          t • (if forward c (G.owner e) then
            G.placedVertex c e false - G.placedVertex c e true
          else G.placedVertex c (G.next e) true - G.placedVertex c e true) ∧
        (S.sector j).outgoingExit.point - G.placedVertex c e true =
          u • (if forward c (G.owner e) then
            G.placedVertex c (G.next e) true - G.placedVertex c e true
          else G.placedVertex c e false - G.placedVertex c e true)
  virtualNonflat : ∀ c e, artificial c (G.site c e true) = true → angle e ≠ Real.pi

/-- The vertex graph has one edge per retained intrinsic corner, linking
its two placement sites, not one edge per retained formal segment. -/
abbrev DiagramSite {D : Three} (G : RetainedDiagram D) :=
  Σ c : Placement, Fin (G.siteCount c)

def cornerLink {D : Three} (G : RetainedDiagram D) (x y : DiagramSite G) : Prop :=
  ∃ e : Fin G.edgeCount,
    (x = ⟨.source, G.site .source e true⟩ ∧ y = ⟨.target, G.site .target e true⟩) ∨
    (y = ⟨.source, G.site .source e true⟩ ∧ x = ⟨.target, G.site .target e true⟩)

/-- Physical rows in the audited coordinates. T rows 0..2, S rows 3..6.
The actual order of exterior intervals must be proved in the profile extraction. -/
def OnExteriorRow (c : Placement) (r : ℕ) (x : Plane) : Prop :=
  x ∈ frontier (outerRegion c) ∧
  match c with
  | .source => (r = 0 ∧ x 1 = 0) ∨
    (r = 1 ∧ x 1 = Real.sqrt 3 * (2 - x 0)) ∨
    (r = 2 ∧ x 1 = Real.sqrt 3 * x 0)
  | .target => (r = 3 ∧ x 1 = 0) ∨ (r = 4 ∧ x 0 = equalAreaSide) ∨
    (r = 5 ∧ x 1 = equalAreaSide) ∨ (r = 6 ∧ x 0 = 0)

/-- Actual owner words are the inputs of the profile enumeration theorem. -/
structure ProfileInput (tri : Bool) (p : Delta.Profile) where
  word : List SideWord
  owners : List ℕ
  wordMem : word ∈ Delta.wordOptions tri
  ownerLength : owners.length = (Delta.exteriorSites tri word).length
  ownerRange : ∀ i ∈ owners, i ∈ ([0, 1, 2] : List ℕ)
  ownerTest : Delta.ownerTest tri (Delta.exteriorSites tri word) owners = true
  profileEq : p = ⟨Delta.exteriorSites tri word,
    4 - ((Delta.exteriorSites tri word).map Delta.ExteriorSite.ports).sum⟩

theorem ProfileInput.mem {tri : Bool} {p : Delta.Profile} (P : ProfileInput tri p) :
    p ∈ Delta.profiles tri := by
  rw [P.profileEq]
  exact Delta.profiles_complete tri P.word P.owners P.wordMem P.ownerLength
    P.ownerRange P.ownerTest

/-- A relational generator plan. These are the inputs of the proved
generator completeness lemma, not an assumed output membership. -/
structure GeneratorPlan (M : Model) where
  t : Delta.Profile
  s : Delta.Profile
  ft : ℕ
  fs : ℕ
  runs : List (List ℕ)
  planResult : Delta.PartialModel
  sourceInput : ProfileInput true t
  targetInput : ProfileInput false s
  hft : ft ≤ min t.triples 2
  hfs : fs ≤ min s.triples (2-ft)
  passTest : Delta.passFilter t s ft fs = true
  layout : Delta.RunLayout t s ft fs runs
  derivation : Delta.RunDerivation 7 (Delta.planBase t s ft fs) runs planResult
  finalTest : Delta.finalFilter planResult = true
  modelEq : M = Delta.finishModel planResult runs.length

theorem GeneratorPlan.mem {M : Model} (P : GeneratorPlan M) : M ∈ sharedModels := by
  rw [P.modelEq]
  exact Delta.generatedModels_complete P.t P.s P.ft P.fs P.runs P.planResult
    P.sourceInput.mem P.targetInput.mem P.hft P.hfs P.passTest P.layout P.derivation P.finalTest

/-- The single witness read by Delta, Epsilon and Zeta. Its geometry,
generator plan, cover and path data cannot be taken from different diagrams. -/
structure CertifiedFiniteWitness {D : Three} {I : Incidence D} (F : Skeleton I) where
  witness : FiniteWitness D sharedModels
  boundary : FiniteBoundary F
  provenance : RetainedProvenance boundary witness.diagram witness.overlap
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
    provenance.artificial c s = false ∧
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
  coverActual : ∀ c d s t n m,
    witness.namedSite c s = some n → witness.namedSite d t = some m →
    (witness.cover.blockAt n = witness.cover.blockAt m ↔
      Relation.ReflTransGen (cornerLink witness.diagram)
        (⟨c,s⟩ : DiagramSite witness.diagram) ⟨d,t⟩)

def CertifiedCoverage : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F → FiniteResidual F →
      Nonempty (CertifiedFiniteWitness F)

end CurvedDudeney
