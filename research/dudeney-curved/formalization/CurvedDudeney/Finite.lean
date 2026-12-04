import CurvedDudeney.Dynamics

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set
open scoped BigOperators

/-- Site IDs are tags, never deduplicated by coincident coordinates. -/
structure Leaf where
  start : ℕ
  finish : ℕ
  row : ℕ
  positive : Bool
  group : ℕ
  deriving DecidableEq, Repr

structure Model where
  degrees : List ℕ
  charges : List ℤ
  leaves : List Leaf
  rows : ℕ
  groups : ℕ
  deriving DecidableEq, Repr

def Leaf.sign (e : Leaf) : ℤ := if e.positive then 1 else -1

def Model.WellFormed (M : Model) : Prop :=
  M.degrees.length = M.charges.length ∧ 7 ≤ M.rows ∧ 2 ≤ M.groups ∧
  ∀ e ∈ M.leaves, e.start < M.degrees.length ∧ e.finish < M.degrees.length ∧
    e.start ≠ e.finish ∧ e.row < M.rows ∧ e.group < M.groups

/-- Fixed-size total cover labels; unused block IDs are harmless. -/
structure Cover (M : Model) where
  block : Fin M.degrees.length → Fin M.degrees.length

/-- Fixed-point-free involution on leaf IDs with an endpoint permutation. -/
structure Pairing (M : Model) where
  mate : Fin M.leaves.length → Fin M.leaves.length
  reverseEnds : Fin M.leaves.length → Bool
  involution : ∀ i, mate (mate i) = i
  noFixed : ∀ i, mate i ≠ i
  symmetricBits : ∀ i, reverseEnds (mate i) = reverseEnds i

def leafAt (M : Model) (i : Fin M.leaves.length) : Leaf := M.leaves.get i

def Half {M : Model} (P : Pairing M) : Prop :=
  ∃ i, (leafAt M i).group = 0 ∧ (leafAt M (P.mate i)).group = 0 ∧
    (leafAt M i).row = (leafAt M (P.mate i)).row ∧ P.reverseEnds i = true

def Anchor {M : Model} (P : Pairing M) : Prop :=
  ∃ i, (leafAt M i).group < 2 ∧
    (leafAt M i).group = (leafAt M (P.mate i)).group ∧ P.reverseEnds i = false

def GroupEdge {M : Model} (P : Pairing M) (a b : ℕ) : Prop :=
  ∃ i, (leafAt M i).group = a ∧ (leafAt M (P.mate i)).group = b

def ConnectedGroups {M : Model} (P : Pairing M) : Prop :=
  ∀ a b : ℕ, a < M.groups → b < M.groups → Relation.ReflTransGen (GroupEdge P) a b

def Events {M : Model} (P : Pairing M) : Prop :=
  Half P ∧ Anchor P ∧ ConnectedGroups P

def demand (r : ℕ) : ℝ := if r < 3 then UnitSquareSide else if r < 7 then 1 else 0

/-- Sum over one representative per pair, not over both ends. -/
def PositiveMetricWith {M : Model} (P : Pairing M) (L : Fin M.leaves.length → ℝ) : Prop :=
  (∀ i, 0 < L i) ∧ (∀ i, L (P.mate i) = L i) ∧
    ∀ r : ℕ, r < M.rows →
      (∑ i : Fin M.leaves.length,
        if i.val < (P.mate i).val then
          L i * ((if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0) +
            (if (leafAt M (P.mate i)).row = r then ((leafAt M (P.mate i)).sign : ℝ) else 0))
        else 0) = demand r

def PositiveMetric {M : Model} (P : Pairing M) : Prop :=
  ∃ L : Fin M.leaves.length → ℝ, PositiveMetricWith P L

/-- Integer dual, with the real demand condition isolated for a soundness lemma. -/
def DualValid {M : Model} (P : Pairing M) (y : Fin M.rows → ℤ) : Prop :=
  (∀ r, -1 ≤ y r ∧ y r ≤ 1) ∧
  ∀ (i : Fin M.leaves.length) (a b : Fin M.rows),
    (leafAt M i).row = a.val → (leafAt M (P.mate i)).row = b.val →
      0 ≤ (leafAt M i).sign * y a + (leafAt M (P.mate i)).sign * y b

/-- Intrinsic oriented retained edges, with separate physical site tags. -/
structure RetainedDiagram (D : Three) where
  vertexCount : ℕ
  edgeCount : ℕ
  vertex : Fin vertexCount → Plane
  endpoint : Fin edgeCount → Bool → Fin vertexCount
  owner : Fin edgeCount → Fin 3
  next : Fin edgeCount ≃ Fin edgeCount
  closedCycle : ∀ e, endpoint e true = endpoint (next e) false
  sameOwner : ∀ e, owner (next e) = owner e
  nonzero : ∀ e, vertex (endpoint e false) ≠ vertex (endpoint e true)
  /-- Distinct tags, including virtual sites, per placement. -/
  siteCount : Placement → ℕ
  site : (c : Placement) → Fin edgeCount → Bool → Fin (siteCount c)
  genuinePass : Placement → Finset Plane
  passCarrier : Placement → List (Plane × Plane)
  /-- Physical coordinates of the intrinsic edge endpoints in both placements. -/
  placedVertex : Placement → Fin edgeCount → Bool → Plane
  coordinates : ∀ e b,
    placedVertex .source e b = vertex (endpoint e b) ∧
    placedVertex .target e b = D.motion (owner e) (vertex (endpoint e b))
  /-- Site coordinates need not be injective (virtual tags). -/
  sitePoint : (c : Placement) → Fin (siteCount c) → Plane
  siteCoordinates : ∀ c e b, sitePoint c (site c e b) = placedVertex c e b

abbrev Occurrence {D : Three} (G : RetainedDiagram D) := Placement × Fin G.edgeCount

def congruent {D : Three} {G : RetainedDiagram D} (e : Occurrence G) : Occurrence G :=
  (e.1.other, e.2)

/-- Overlap involution: nonfixed occurrences are full actual twins. The
congruence involution is definitional, since intrinsic tags are shared. -/
structure Overlap {D : Three} (G : RetainedDiagram D) where
  twin : Occurrence G → Occurrence G
  flip : Occurrence G → Bool
  involution : ∀ e, twin (twin e) = e
  samePlacement : ∀ e, (twin e).1 = e.1
  bitSymmetric : ∀ e, flip (twin e) = flip e
  fixedBit : ∀ e, twin e = e → flip e = false
  otherOwner : ∀ e, twin e ≠ e → G.owner (twin e).2 ≠ G.owner e.2
  coords : ∀ e b, twin e ≠ e →
    G.placedVertex e.1 e.2 b =
      G.placedVertex (twin e).1 (twin e).2 (if flip e then !b else b)

/-- One alternating path, lifting both slots along the same edge path.
An odd number of steps means that the first and last links are congruences. -/
structure EdgePath {D : Three} {G : RetainedDiagram D} (O : Overlap G) where
  length : ℕ
  oddLength : length % 2 = 1
  edge : ℕ → Occurrence G
  bit : ℕ → Bool → Bool
  initialBit : ∀ b, bit 0 b = b
  firstLeaf : O.twin (edge 0) = edge 0
  lastLeaf : O.twin (edge length) = edge length
  interiorNotLeaf : ∀ j, 0 < j → j < length → O.twin (edge j) ≠ edge j
  step : ∀ j, j < length →
    edge (j+1) = (if j % 2 = 0 then congruent (edge j) else O.twin (edge j))
  bitStep : ∀ j b, j < length →
    bit (j+1) b = (if j % 2 = 0 then bit j b
      else if O.flip (edge j) then !(bit j b) else bit j b)

def Cover.blockAt {M : Model} (C : Cover M) (n : ℕ) : ℕ :=
  if h : n < M.degrees.length then (C.block ⟨n,h⟩).val else M.degrees.length

def Cover.excess {M : Model} (C : Cover M) (b : ℕ) : ℤ :=
  ∑ i : Fin M.degrees.length,
    if (C.block i).val = b then ((M.degrees.get i : ℤ) - 2) else 0

def Cover.charge {M : Model} (C : Cover M) (b : ℕ) : ℤ :=
  ∑ i : Fin M.degrees.length,
    if (C.block i).val = b then M.charges[i.val]! else 0

def Cover.occupied {M : Model} (C : Cover M) (b : ℕ) : Prop :=
  ∃ i, (C.block i).val = b

def Cover.h {M : Model} (C : Cover M) (b : ℕ) : ℤ := 2 + C.excess b / 2

def touched (M : Model) (v : ℕ) : Prop :=
  ∃ e ∈ M.leaves, e.start = v ∨ e.finish = v

def Leaf.slot (e : Leaf) (b : Bool) : ℕ := if b then e.finish else e.start

def Pairing.partnerSite {M : Model} (P : Pairing M)
    (i : Fin M.leaves.length) (b : Bool) : ℕ :=
  (leafAt M (P.mate i)).slot (if P.reverseEnds i then !b else b)

def SiteLink {M : Model} (P : Pairing M) (x y : ℕ) : Prop :=
  ∃ i b, (leafAt M i).slot b = x ∧ P.partnerSite i b = y

def Cover.betweenCount {M : Model} (C : Cover M) (a b : ℕ) : ℕ :=
  (M.leaves.filter (fun e =>
    (C.blockAt e.start == a && C.blockAt e.finish == b) ||
    (C.blockAt e.start == b && C.blockAt e.finish == a))).length

/-- Exact finite cover/palette contract from R3 §5. Palette values
are local to each occupied block and classify touched-site components. -/
def Admissible (M : Model) (C : Cover M) (P : Pairing M) : Prop :=
  M.WellFormed ∧
  (∀ b, C.occupied b → C.charge b = 0 ∧ -2 ≤ C.excess b ∧ C.excess b % 2 = 0) ∧
  (∀ a b, C.occupied a → C.occupied b → C.betweenCount a b % 2 = 0) ∧
  (∃ v, touched M v ∧ 1 < C.h (C.blockAt v)) ∧
  (∀ i bit, C.blockAt ((leafAt M i).slot bit) = C.blockAt (P.partnerSite i bit) ∧
    (C.h (C.blockAt ((leafAt M i).slot bit)) = 1 →
      (leafAt M i).slot bit ≠ P.partnerSite i bit)) ∧
  ∃ palette : ℕ → ℕ,
    (∀ v, touched M v → (palette v : ℤ) < C.h (C.blockAt v)) ∧
    ∀ v w, touched M v → touched M w → C.blockAt v = C.blockAt w →
      (palette v = palette w ↔ Relation.ReflTransGen (SiteLink P) v w)

/-- Metric rejection includes strictly positive demand coefficients at zero demand. -/
def DualDemand {M : Model} (y : Fin M.rows → ℤ) : ℝ :=
  ∑ r : Fin M.rows, (y r : ℝ) * demand r.val

def DualCertificate {M : Model} (P : Pairing M) (y : Fin M.rows → ℤ) : Prop :=
  DualValid P y ∧ (DualDemand y < 0 ∨
    DualDemand y = 0 ∧ ∃ (i : Fin M.leaves.length) (a b : Fin M.rows),
      (leafAt M i).row = a.val ∧ (leafAt M (P.mate i)).row = b.val ∧
      0 < (leafAt M i).sign * y a + (leafAt M (P.mate i)).sign * y b)

def DualSound : Prop :=
  ∀ (M : Model) (P : Pairing M) (y : Fin M.rows → ℤ),
    M.WellFormed → DualCertificate P y → ¬ PositiveMetric P

/-- Every leaf maps to a retained intrinsic edge in one physical placement.
Full alternating path recovery and sign conventions are proof obligations. -/
structure FiniteWitness (D : Three) (models : List Model) where
  diagram : RetainedDiagram D
  model : Model
  listed : model ∈ models
  cover : Cover model
  pairing : Pairing model
  admissible : Admissible model cover pairing
  overlap : Overlap diagram
  edgeOf : Fin model.leaves.length → Occurrence diagram
  edgeOfInjective : Function.Injective edgeOf
  allLeaves : ∀ e, overlap.twin e = e ↔ ∃ i, edgeOf i = e
  /-- Model direction versus intrinsic order. Internal run normalization
  may reverse the model representation, but not the actual path. -/
  encodeFlip : Fin model.leaves.length → Bool
  path : Fin model.leaves.length → EdgePath overlap
  pathStart : ∀ i, (path i).edge 0 = edgeOf i
  pathFinish : ∀ i, (path i).edge (path i).length = edgeOf (pairing.mate i)
  pathSlots : ∀ i b, (path i).bit (path i).length (if encodeFlip i then !b else b) =
    (if encodeFlip (pairing.mate i) then
      !(if pairing.reverseEnds i then !b else b)
      else if pairing.reverseEnds i then !b else b)
  namedSite : (c : Placement) → Fin (diagram.siteCount c) → Option ℕ
  siteTag : ∀ i b,
    namedSite (edgeOf i).1 (diagram.site (edgeOf i).1 (edgeOf i).2
      (if encodeFlip i then !b else b)) = some ((leafAt model i).slot b)
  actualMetric : PositiveMetricWith pairing (fun i =>
    dist (diagram.placedVertex (edgeOf i).1 (edgeOf i).2 false)
      (diagram.placedVertex (edgeOf i).1 (edgeOf i).2 true) / equalAreaSide)
  equalLength : ∀ i,
    dist (diagram.placedVertex (edgeOf i).1 (edgeOf i).2 false)
      (diagram.placedVertex (edgeOf i).1 (edgeOf i).2 true) =
    dist (diagram.placedVertex (edgeOf (pairing.mate i)).1 (edgeOf (pairing.mate i)).2 false)
      (diagram.placedVertex (edgeOf (pairing.mate i)).1 (edgeOf (pairing.mate i)).2 true)


theorem FiniteWitness.metric {D : Three} {models : List Model}
    (W : FiniteWitness D models) : PositiveMetric W.pairing :=
  ⟨_, W.actualMetric⟩

/-- Explicit abstract finite implication; generator, cover constraints and
actual-diagram extraction are separate inputs until Delta proves them. -/
def FiniteClaim (models : List Model)
    (admissible : (M : Model) → Cover M → Pairing M → Prop) : Prop :=
  ∀ M ∈ models, ∀ (C : Cover M) (P : Pairing M),
    admissible M C P → PositiveMetric P → Events P

end CurvedDudeney
