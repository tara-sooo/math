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

def BuildSkeleton : Prop := ∀ (D : Three) (I : Incidence D), Nonempty (Skeleton I)
def InfiniteRay : Prop := ∀ (D : Three) (I : Incidence D) (F : Skeleton I),
  ¬ FiniteResidual F → Nonempty (SimpleRay F)

end CurvedDudeney
