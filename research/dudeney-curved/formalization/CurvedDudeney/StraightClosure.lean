import CurvedDudeney.RecurrentContracts

set_option autoImplicit false
noncomputable section
namespace CurvedDudeney
open Set

/-- Coherent, actual local sector construction; Alpha must establish it
from the two-cut geometry, including cyclic order and positive traversal. -/
def LocalSectorConstruction : Prop :=
  ∀ (D : Three) (c : Placement) (x : Plane), (actualOwners D c x).Nonempty →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → Nonempty (SectorFamily D c x r)

/-- A point-only exterior contact is marked; the unmarked occurrence
has a nondegenerate exterior interval. This local geometric fact is
not implied by the revised skeleton field alone. -/
def UnmarkedExteriorStraight {D : Three} (I : Incidence D) : Prop :=
  ∀ (c : Placement) (p : IntrinsicPoint D),
    p.point ∉ I.marks c p.owner →
    physical c p ∈ frontier (outerRegion c) → Beta.ExteriorStraight c p

/-- Each piece has an actual exterior straight interval in the triangle,
by its unique sole-owner triangle tip and compactness of other owners. -/
def OwnerExteriorStraight (D : Three) : Prop :=
  ∀ i : Fin 3, ∃ p : IntrinsicPoint D, p.owner = i ∧ Beta.ExteriorStraight .source p

def ExteriorIntervalSupply : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    UnmarkedExteriorStraight I ∧ OwnerExteriorStraight D

/-- Straightness of a specified ONE-sided germ, invariant under local
reparametrization. Beta.StraightGerm only asserts some straight germ. -/
def LocallyStraightGerm (a : Arc) : Prop :=
  ∃ b : Arc, b.IsStraight ∧ b.start = a.start ∧ SameGermAt a.start a b

def TwoStraightGerms (D : Three) (c : Placement) (x : Plane) (i : Fin 3) : Prop :=
  ∃ G : BoundaryGerms D c x i,
    LocallyStraightGerm G.incoming ∧ LocallyStraightGerm G.outgoing

def TripleSite (D : Three) (c : Placement) (x : Plane) : Prop :=
  InteriorTriple D c x ∨
    (ExteriorJunction D c x ∧ (actualOwners D c x).card = 3)

def BadTriple (D : Three) (c : Placement) (x : Plane) : Prop :=
  TripleSite D c x ∧
    ∀ i ∈ actualOwners D c x, ¬ TwoStraightGerms D c x i

def TwoBadTriples (D : Three) : Prop :=
  ∃ (c d : Placement) (x y : Plane),
    (c, x) ≠ (d, y) ∧ BadTriple D c x ∧ BadTriple D d y

def CertifiedTwoBadFromInfinite : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      ¬ FiniteResidual F → TwoBadTriples D

def CertifiedStraightTerminal : Prop :=
  ∀ (D : Three) (I : Incidence D), IncidenceGeometry I →
    ∀ (F : Skeleton I), Beta.SkeletonCertificate F →
      TwoBadTriples D → False

/-- The entire saturation, not the tail of any ray or a phase space. -/
def residualClosure {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : Set Plane :=
  closure {x | ∃ p ∈ F.residual, p.owner = i ∧ p.point = x}

def residualSupport {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : Set Plane :=
  {x | x ∈ residualClosure F i ∧ ∀ r : ℝ, 0 < r →
    ∃ y ∈ residualClosure F i, y ≠ x ∧ dist y x < r}

def residualGaps {D : Three} {I : Incidence D}
    (F : Skeleton I) (i : Fin 3) : Set (Set Plane) :=
  {U | ∃ x ∈ frontier (D.pieces i) \ residualClosure F i,
    U = connectedComponentIn (frontier (D.pieces i) \ residualClosure F i) x}

/-- A theorem target, not an assumed finite support. Singleton and empty
closure circles must be covered by the construction. -/
def FiniteClosureGaps {D : Three} {I : Incidence D} (F : Skeleton I) : Prop :=
  ∀ i, (residualClosure F i).Nonempty → (residualGaps F i).Finite

structure ClosureDecomposition {D : Three} {I : Incidence D}
    (F : Skeleton I) where
  arcs : List (IntrinsicArc D)
  isolated : Finset (IntrinsicPoint D)
  supportExact : ∀ i, residualSupport F i =
    {x | ∃ a ∈ arcs, a.owner = i ∧ x ∈ a.arc.carrier}
  closureExact : ∀ i, residualClosure F i =
    residualSupport F i ∪ {x | ∃ p ∈ isolated, p.owner = i ∧ p.point = x}
  isolatedExact : ∀ p : IntrinsicPoint D, p ∈ isolated ↔
    p.point ∈ residualClosure F p.owner ∧ p.point ∉ residualSupport F p.owner
  proper : ∀ i, residualClosure F i ⊂ frontier (D.pieces i)
  /-- Closure may contain selected segment ENDPOINTS. Only open straight
  neighborhoods are excluded, not a single straight germ on the other side. -/
  noStraightInterior : ∀ a : IntrinsicArc D, a.arc.IsStraight →
    Disjoint (Beta.arcOpen a.arc) (residualClosure F a.owner)
  cutAtMarks : ∀ a ∈ arcs, ∀ p : IntrinsicPoint D,
    p.owner = a.owner → p.point ∈ Beta.arcOpen a.arc → ¬ Beta.Marked I p
  disjointOpen : ∀ (j k : Fin arcs.length), j ≠ k →
    (arcs.get j).owner = (arcs.get k).owner →
      Disjoint (Beta.arcOpen (arcs.get j).arc) (arcs.get k).arc.carrier

/-- A two-sided cut is actually inside the supported boundary, not just
a limit point carrying one germ. -/
def TwoSidedSupport {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : IntrinsicPoint D) : Prop :=
  ∃ r : ℝ, 0 < r ∧ frontier (D.pieces p.owner) ∩ Metric.ball p.point r ⊆
    residualSupport F p.owner

abbrev ResidualPort (D : Three) := IntrinsicPoint D × Placement

def MarkedPort {D : Three} (I : Incidence D) (p : ResidualPort D) : Prop :=
  p.1.point ∈ I.marks p.2 p.1.owner

/-- Finite counting interface for the two independent partitions. The
proof of the counts and the actual cut/partner bijections belongs to Beta. -/
structure PortInventory {D : Three} {I : Incidence D} (F : Skeleton I) where
  cuts : Finset (IntrinsicPoint D)
  cutsExact : ∀ p, p ∈ cuts ↔ TwoSidedSupport F p ∧ Beta.Marked I p
  marked : Finset (ResidualPort D)
  markedExact : ∀ p, p ∈ marked ↔ p.1 ∈ cuts ∧ MarkedPort I p
  added : Finset (ResidualPort D)
  addedExact : ∀ p, p ∈ added ↔ p.1 ∈ cuts ∧ ¬ MarkedPort I p ∧
    ∃ q : IntrinsicPoint D, Ordinary I p.2 p.1 q ∧
      TwoSidedSupport F q ∧ ¬ Beta.Marked I q
  /-- A port giving an added cut records the actual unique ordinary image,
  rather than just an arbitrary positive count. -/
  addedTarget : (p : {p : ResidualPort D // p ∈ added}) → IntrinsicPoint D
  addedActual : ∀ p, Ordinary I p.val.2 p.val.1 (addedTarget p)
  addedInterior : ∀ p, TwoSidedSupport F (addedTarget p) ∧ ¬ Beta.Marked I (addedTarget p)
  addedInjective : Function.Injective (fun p => (addedTarget p, p.val.2))
  pairs : ℕ
  /-- Derive this from a fixed-point-free pairing on the remaining ports. -/
  count : 2 * cuts.card = marked.card + 2 * pairs + added.card
  /-- The whole-match partition counts prove this. -/
  addedEven : added.card % 2 = 0
  /-- Derived by the other-color marked-port injection. -/
  addedLeMarked : added.card ≤ marked.card
  /-- If no added cut, the finite whole-arc periodic pocket misses R. -/
  nonzeroOfInfinite : ¬ FiniteResidual F → 0 < added.card

theorem PortInventory.marked_positive_even {D : Three} {I : Incidence D}
    {F : Skeleton I} (P : PortInventory F) (h : ¬ FiniteResidual F) :
    0 < P.marked.card ∧ P.marked.card % 2 = 0 := by
  have hc := P.count
  have he := P.addedEven
  have hl := P.addedLeMarked
  have hn := P.nonzeroOfInfinite h
  omega

/-- A closed ordinary component with no seed cannot belong to R. This
works for periodic pockets without requiring an injective infinite ray. -/
theorem residual_misses_closed_unmarked {D : Three} {I : Incidence D}
    {F : Skeleton I} (S : Beta.SkeletonCertificate F)
    (U : Set (IntrinsicPoint D))
    (closed : ∀ {p q}, Beta.ResidualContact F p q → (p ∈ U ↔ q ∈ U))
    (unmarked : ∀ p ∈ U, ¬ Beta.Marked I p) {p : IntrinsicPoint D}
    (hp : p ∈ U) : p ∉ F.residual := by
  intro hr
  obtain ⟨q,hq,hpath⟩ := (S.residualExact p).mp hr
  have hmem : q ∈ U ↔ p ∈ U := by
    clear hp hr
    induction hpath with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (closed hstep)
  exact unmarked q (hmem.mpr hp) ((S.seedsExact q).mp hq).1

/-- Actual intrinsic corners only; no virtual or flat vertices. -/
def StraightCorner {D : Three} {I : Incidence D} (F : Skeleton I)
    (p : IntrinsicPoint D) : Prop :=
  ∃ a ∈ F.selected, ∃ b ∈ F.selected,
    a.owner = p.owner ∧ b.owner = p.owner ∧ a.arc.carrier ≠ b.arc.carrier ∧
    (p.point = a.arc.start ∨ p.point = a.arc.finish) ∧
    (p.point = b.arc.start ∨ p.point = b.arc.finish)

/-- Eta's independent finite-point result. No finite residual or
straight-corner graph assumption. The diameter equality recognizes
opposite square corners among actual points. -/
def NoOppositeSquareCorners : Prop :=
  ∀ (D : Three) (i : Fin 3) (p q : Plane),
    p ∈ D.placed .target i → q ∈ D.placed .target i →
      dist p q ^ 2 = 2 * equalAreaSide ^ 2 → False

/-- Eta's independent asymmetric normal-coordinate endgame (R4 §4.4).
The actual segment/side normalization is a separate geometric step. -/
def AsymmetricNormalCrossing : Prop :=
  ∀ (L M x t : ℝ), 0 < L → 0 < M →
    L / Real.sqrt 3 ≤ x → x ≤ 2 - L / Real.sqrt 3 →
    M / Real.sqrt 3 ≤ t → t ≤ 2 - M / Real.sqrt 3 →
    2 * L + M > 2 * Real.sqrt 3 → L + 2 * M > 2 * Real.sqrt 3 →
    0 < (2*t-x)/Real.sqrt 3 ∧ (2*t-x)/Real.sqrt 3 < L ∧
    0 < (2*x-t)/Real.sqrt 3 ∧ (2*x-t)/Real.sqrt 3 < M

/-- The two-junction square geometry, independent of finite residuals.
The row index uses the same audited square coordinates as OnExteriorRow,
but does not import the finite diagram. -/
def SquareTwoJunctionsOpposite : Prop :=
  ∀ (D : Three) (I : Incidence D) (J : IncidenceGeometry I),
    (J.junctions .target).card = 2 →
    ∃ x y : Plane, x ≠ y ∧
      (↑(J.junctions .target) : Set Plane) = {x,y} ∧
      ¬ OuterCorner .target x ∧ ¬ OuterCorner .target y ∧
      ((x 1 = 0 ∧ y 1 = equalAreaSide) ∨
       (y 1 = 0 ∧ x 1 = equalAreaSide) ∨
       (x 0 = 0 ∧ y 0 = equalAreaSide) ∨
       (y 0 = 0 ∧ x 0 = equalAreaSide))

end CurvedDudeney
