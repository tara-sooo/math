import CurvedDudeney.Dynamics

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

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
def PositiveMetric {M : Model} (P : Pairing M) : Prop :=
  ∃ L : Fin M.leaves.length → ℝ,
    (∀ i, 0 < L i) ∧ (∀ i, L (P.mate i) = L i) ∧
    ∀ r : ℕ, r < M.rows →
      (∑ i : Fin M.leaves.length,
        if i.val < (P.mate i).val then
          L i * ((if (leafAt M i).row = r then ((leafAt M i).sign : ℝ) else 0) +
            (if (leafAt M (P.mate i)).row = r then ((leafAt M (P.mate i)).sign : ℝ) else 0))
        else 0) = demand r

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

/-- Explicit abstract finite implication; generator, cover constraints and
actual-diagram extraction are separate inputs until Delta proves them. -/
def FiniteClaim (models : List Model)
    (admissible : (M : Model) → Cover M → Pairing M → Prop) : Prop :=
  ∀ M ∈ models, ∀ (C : Cover M) (P : Pairing M),
    admissible M C P → PositiveMetric P → Events P

end CurvedDudeney
