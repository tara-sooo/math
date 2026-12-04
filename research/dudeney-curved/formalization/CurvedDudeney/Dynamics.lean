import CurvedDudeney.Geometry

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

structure IntrinsicPoint (D : Three) where
  owner : Fin 3
  point : Plane
  onBoundary : point ∈ frontier (D.pieces owner)

def physical {D : Three} (c : Placement) (p : IntrinsicPoint D) : Plane :=
  match c with
  | .source => p.point
  | .target => D.motion p.owner p.point

structure State (D : Three) where
  atPoint : IntrinsicPoint D
  next : Placement

def Placement.other : Placement → Placement
  | .source => .target
  | .target => .source

/-- Actual ordinary seam, excluding all marked owners. Local germ and
uniqueness lemmas are deliverables, not imposed on the original statement. -/
def Ordinary {D : Three} (I : Incidence D) (c : Placement)
    (p q : IntrinsicPoint D) : Prop :=
  p.owner ≠ q.owner ∧ physical c p = physical c q ∧
  p.point ∉ I.marks c p.owner ∧ q.point ∉ I.marks c q.owner

structure IntrinsicArc (D : Three) where
  owner : Fin 3
  arc : Arc
  boundary : arc.carrier ⊆ frontier (D.pieces owner)

structure Skeleton {D : Three} (I : Incidence D) where
  marksIncluded : ∀ c i, (↑(I.marks c i) : Set Plane) ⊆ frontier (D.pieces i)
  selected : List (IntrinsicArc D)
  straight : ∀ a ∈ selected, a.arc.IsStraight
  residual : Set (IntrinsicPoint D)
  seed : Finset (IntrinsicPoint D)
  seedIncluded : (↑seed : Set (IntrinsicPoint D)) ⊆ residual

def FiniteResidual {D : Three} {I : Incidence D} (F : Skeleton I) : Prop :=
  F.residual.Finite

structure SimpleRay {D : Three} {I : Incidence D} (F : Skeleton I) where
  visit : ℕ → State D
  injective : Function.Injective visit
  step : ∀ n, Ordinary I (visit n).next (visit n).atPoint (visit (n+1)).atPoint
  flip : ∀ n, (visit (n+1)).next = (visit n).next.other
  inResidual : ∀ n, (visit n).atPoint ∈ F.residual

/-- Finite graph of material arcs, retaining loops and parallel edges.
The two endpoint partitions are independent. Endpoint and order proofs
are added in Beta, not replaced by abstract graph realizability. -/
structure MaterialGraph (D : Three) where
  vertexCount : ℕ
  edgeCount : ℕ
  arc : Fin vertexCount → IntrinsicArc D
  endpoint : Fin edgeCount → Bool → Fin vertexCount
  color : Fin edgeCount → Placement
  attachment : Fin edgeCount → Bool → Arc
  attachmentContained : ∀ e b,
    (attachment e b).carrier ⊆ (arc (endpoint e b)).arc.carrier
  transport : Fin edgeCount → (Plane ≃ᵢ Plane)
  actualTransport : ∀ e p,
    transport e p = (match color e with
      | .source => p
      | .target => (D.motion (arc (endpoint e true)).owner).symm
          (D.motion (arc (endpoint e false)).owner p))
  distinctOwners : ∀ e, (arc (endpoint e false)).owner ≠ (arc (endpoint e true)).owner
  wholeMatch : ∀ e, transport e '' (attachment e false).carrier =
    (attachment e true).carrier

def MaterialGraph.RankTwo {D : Three} (G : MaterialGraph D) : Prop :=
  G.edgeCount = G.vertexCount + 1

def MaterialGraph.Circular {D : Three} (G : MaterialGraph D) : Prop :=
  ∀ v, (G.arc v).arc.IsCircular

/-- A concrete two-interval exchange on a compact Jordan arc. -/
structure Exchange where
  whole : Arc
  domain : Bool → Arc
  range : Bool → Arc
  branchMap : Bool → (Plane ≃ᵢ Plane)
  domainCover : (domain false).carrier ∪ (domain true).carrier = whole.carrier
  rangeCover : (range false).carrier ∪ (range true).carrier = whole.carrier
  domainCut : (domain false).finish = (domain true).start
  rangeCut : (range false).finish = (range true).start
  imageEq : ∀ b, branchMap b '' (domain b).carrier = (range b).carrier
  orbit : ℕ → Plane
  simple : Function.Injective orbit
  denseTails : ∀ n, closure (Set.range (fun j => orbit (n+j))) = whole.carrier
  step : ∀ n, ∃ b, orbit n ∈ (domain b).carrier ∧ orbit (n+1) = branchMap b (orbit n)

def MaterialGraph.Adjacent {D : Three} (G : MaterialGraph D)
    (v w : Fin G.vertexCount) : Prop :=
  ∃ e b, G.endpoint e b = v ∧ G.endpoint e (!b) = w

def MaterialGraph.Connected {D : Three} (G : MaterialGraph D) : Prop :=
  ∀ v w, Relation.ReflTransGen G.Adjacent v w

def MaterialGraph.colorUnion {D : Three} (G : MaterialGraph D)
    (v : Fin G.vertexCount) (c : Placement) : Set Plane :=
  {p | ∃ e b, G.color e = c ∧ G.endpoint e b = v ∧ p ∈ (G.attachment e b).carrier}

/-- Actual recurrent support in the intrinsic coordinates of each owner.
Tail sets are formed in each material arc, and never identify distinct owners. -/
structure RecurrentCore {D : Three} {I : Incidence D} {F : Skeleton I}
    (R : SimpleRay F) where
  graph : MaterialGraph D
  nonempty : 0 < graph.vertexCount
  connected : graph.Connected
  rank : graph.RankTwo
  twoPartitions : ∀ v c, graph.colorUnion v c = (graph.arc v).arc.carrier
  denseVisits : ∀ v n,
    closure {p : Plane | ∃ j : ℕ, n ≤ j ∧
      (R.visit j).atPoint.owner = (graph.arc v).owner ∧
      p = (R.visit j).atPoint.point ∧ p ∈ (graph.arc v).arc.carrier} =
      (graph.arc v).arc.carrier
  eventual : ∃ n : ℕ, ∀ j : ℕ, n ≤ j → ∃ v,
    (R.visit j).atPoint.owner = (graph.arc v).owner ∧
      (R.visit j).atPoint.point ∈ (graph.arc v).arc.carrier

def BuildSkeleton : Prop := ∀ (D : Three) (I : Incidence D), Nonempty (Skeleton I)
def InfiniteRay : Prop := ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
  ¬ FiniteResidual F → Nonempty (SimpleRay F)

end CurvedDudeney
