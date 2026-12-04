import CurvedDudeney.Dynamics

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set
open scoped BigOperators

def outerRegion (c : Placement) : Set Plane :=
  match c with
  | .source => triangle
  | .target => square equalAreaSide

/-- These are the actual vertices in the audited coordinates. -/
def OuterCorner (c : Placement) (x : Plane) : Prop :=
  match c with
  | .source =>
    (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 2 ∧ x 1 = 0) ∨
      (x 0 = 1 ∧ x 1 = Real.sqrt 3)
  | .target =>
    (x 0 = 0 ∨ x 0 = equalAreaSide) ∧
      (x 1 = 0 ∨ x 1 = equalAreaSide)

/-- Computed from actual placed frontiers, never a freely chosen owner label. -/
def actualOwners (D : Three) (c : Placement) (x : Plane) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i => x ∈ frontier (D.placed c i)

theorem mem_actualOwners (D : Three) (c : Placement) (x : Plane) (i : Fin 3) :
    i ∈ actualOwners D c x ↔ x ∈ frontier (D.placed c i) := by
  classical
  simp [actualOwners]

def ExteriorJunction (D : Three) (c : Placement) (x : Plane) : Prop :=
  x ∈ frontier (outerRegion c) ∧ 2 ≤ (actualOwners D c x).card

def InteriorTriple (D : Three) (c : Placement) (x : Plane) : Prop :=
  x ∈ interior (outerRegion c) ∧ (actualOwners D c x).card = 3

def ActualMark (D : Three) (c : Placement) (x : Plane) : Prop :=
  OuterCorner c x ∨ ExteriorJunction D c x ∨ InteriorTriple D c x

/-- First exit of an actual parametrized one-sided germ; no tangent or
limiting angle is required. -/
structure FirstExit (a : Arc) (r : ℝ) where
  parameter : ↥(Set.Icc (0 : ℝ) 1)
  radius_pos : 0 < r
  distance : dist (a.point parameter) a.start = r
  earlier : ∀ t : ↥(Set.Icc (0 : ℝ) 1), t < parameter →
    dist (a.point t) a.start < r

def FirstExit.point {a : Arc} {r : ℝ} (E : FirstExit a r) : Plane :=
  a.point E.parameter

/-- Both germs start at the very same physical point and exhaust the local
placed boundary. Incoming/outgoing denote boundary traversal, not derivatives. -/
structure BoundaryGerms (D : Three) (c : Placement) (x : Plane) (i : Fin 3) where
  incoming : Arc
  outgoing : Arc
  incomingStart : incoming.start = x
  outgoingStart : outgoing.start = x
  incomingBoundary : incoming.carrier ⊆ frontier (D.placed c i)
  outgoingBoundary : outgoing.carrier ⊆ frontier (D.placed c i)
  meet : incoming.carrier ∩ outgoing.carrier = {x}
  exhausts : ∃ ρ : ℝ, 0 < ρ ∧
    frontier (D.placed c i) ∩ Metric.ball x ρ =
      (incoming.carrier ∪ outgoing.carrier) ∩ Metric.ball x ρ

def SameGermAt (x : Plane) (a b : Arc) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    a.carrier ∩ Metric.ball x ρ = b.carrier ∩ Metric.ball x ρ

/-- The oriented sector from the outgoing ray to the outward incoming ray.
The trigonometric equations keep the angle tied to actual first exits. -/
structure LocalSector (D : Three) (c : Placement) (x : Plane) (i : Fin 3)
    (r : ℝ) where
  germs : BoundaryGerms D c x i
  incomingExit : FirstExit germs.incoming r
  outgoingExit : FirstExit germs.outgoing r
  angle : ℝ
  positive : 0 < angle
  lessFull : angle < 2 * Real.pi
  cosine : ((outgoingExit.point 0 - x 0) * (incomingExit.point 0 - x 0) +
      (outgoingExit.point 1 - x 1) * (incomingExit.point 1 - x 1)) =
      r ^ 2 * Real.cos angle
  sine : ((outgoingExit.point 0 - x 0) * (incomingExit.point 1 - x 1) -
      (outgoingExit.point 1 - x 1) * (incomingExit.point 0 - x 0)) =
      r ^ 2 * Real.sin angle

def outerSectorAngle (c : Placement) (x : Plane) : ℝ := by
  classical
  exact if x ∈ interior (outerRegion c) then 2 * Real.pi
    else if OuterCorner c x then
      (match c with | .source => Real.pi / 3 | .target => Real.pi / 2)
    else Real.pi

/-- A star of sectors on the actual owner set. Interior rays are paired
with the opposite traversal of a coincident germ. The sum is a theorem
obligation of local Jordan topology, not a hypothesis on a dissection. -/
structure SectorFamily (D : Three) (c : Placement) (x : Plane) (r : ℝ) where
  sector : (i : {i : Fin 3 // i ∈ actualOwners D c x}) → LocalSector D c x i.val r
  sumAngles : (∑ i ∈ (actualOwners D c x).attach, (sector i).angle) = outerSectorAngle c x
  internalOutgoing : ∀ i, ¬ (sector i).outgoingExit.point ∈ frontier (outerRegion c) →
    ∃ j, i ≠ j ∧ SameGermAt x (sector i).germs.outgoing (sector j).germs.incoming ∧
      (sector i).outgoingExit.point = (sector j).incomingExit.point
  internalIncoming : ∀ i, ¬ (sector i).incomingExit.point ∈ frontier (outerRegion c) →
    ∃ j, i ≠ j ∧ SameGermAt x (sector i).germs.incoming (sector j).germs.outgoing ∧
      (sector i).incomingExit.point = (sector j).outgoingExit.point

/-- Certified local incidence, indexed by the actual TwoCuts inside I.
Port counts count branches, not merely distinct junction points. -/
structure IncidenceGeometry {D : Three} (I : Incidence D) where
  junctions : Placement → Finset Plane
  triples : Placement → Finset Plane
  junctionExact : ∀ c x, x ∈ junctions c ↔ ExteriorJunction D c x
  tripleExact : ∀ c x, x ∈ triples c ↔ InteriorTriple D c x
  portExact : ∀ c, I.portCount c =
    ∑ x ∈ junctions c, ((actualOwners D c x).card - 1)
  tripleCountExact : ∀ c, I.interiorTriples c = (triples c).card
  markedBoundary : ∀ c i, (↑(I.marks c i) : Set Plane) ⊆ frontier (D.pieces i)
  markExact : ∀ c (p : IntrinsicPoint D),
    p.point ∈ I.marks c p.owner ↔ ActualMark D c (physical c p)
  actualBoundary : ∀ c (p : IntrinsicPoint D),
    p.owner ∈ actualOwners D c (physical c p)
  allPlacedBoundary : ∀ c x i, i ∈ actualOwners D c x →
    ∃ p : IntrinsicPoint D, p.owner = i ∧ physical c p = x
  localUnique : ∀ (c : Placement) (p q r : IntrinsicPoint D),
    p.point ∉ I.marks c p.owner →
    p.owner ≠ q.owner → p.owner ≠ r.owner →
    physical c p = physical c q → physical c p = physical c r → q = r
  sectors : ∀ c x, (actualOwners D c x).Nonempty →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → Nonempty (SectorFamily D c x r)

/-- Alpha must construct both I and its geometric certificate from D. -/
def CertifiedCutExtraction : Prop :=
  ∀ D : Three, ∃ I : Incidence D, Nonempty (IncidenceGeometry I)

end CurvedDudeney
