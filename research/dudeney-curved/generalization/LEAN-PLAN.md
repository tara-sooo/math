# Lean extension plan — separate from the ongoing Jordan formalization

2026-12-04 JST. This is a proposed interface and proof-obligation plan, not a compiled Lean file. It uses the audited Statement.lean without changing any of its definitions. The corresponding complete ordinary reduction is README.md on this branch. The running seven-role formalization is not edited or merged.

## 1. Target and reuse boundary

Use the existing namespace CurvedDudeney, Plane, triangle, square, equalAreaSide, IsJordanPiece, JordanDissectsInto, LowerBound, UpperBound, JordanPieceTopology and ArbitraryScaleMinimumFour from Statement.lean. The actual scaffold's lakefile.toml and README were inspected at eeaed35f54fcd36611679311caf10c5d21db2c18: Lean v4.32.2, Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c, Schoenflies 05a43d29cde026618777db3d4e4316204ccca237, all locked dependencies. Use these in a future independent integration worktree. Do not import the older polygon theorem (Lean v4.19). Do not add obligations to existing Alpha through Eta roles. The new lower bound should take the existing LowerBound proof as an explicit argument until it is assembled and kernel checked.

Possible modules:
- Generalization/Core.lean: exact regularization (topological, no geometry).
- Generalization/Area.lean: finite probability group averaging, null target boundaries.
- Generalization/NoHoles.lean: triangle corner and connected complement.
- Generalization/Torhorst.lean: standard planar topology theorem(s), proof needed.
- Generalization/JordanRecovery.lean: barrier construction, LC core, two-good-core propagation.
- Generalization/LowerBound.lean: glue and four-piece upper witness inclusion.
- Generalization/Examples.lean (optional): sine interface as regression countermodel, not needed for theorem.

The modules above are design names, not existing files.

## 2. Proposed definitions

The following Lean-form source is a draft of the data boundary only. No theorem bodies are claimed to compile; there are no new axioms or placeholder proofs. The exact audited Jordan predicate remains the target of the adapter.

```lean
import CurvedDudeney.Statement

set_option autoImplicit false
noncomputable section

namespace CurvedDudeney.Generalization
open Set

def core (P : Set Plane) : Set Plane := closure (interior P)

def locallyConnectedSet (A : Set Plane) : Prop :=
  LocallyConnectedSpace ↥A

def BarrierGood (P : Set Plane) : Prop :=
  ∃ L : Set Plane,
    IsCompact L ∧ locallyConnectedSet L ∧
    frontier (core P) ⊆ L ∧ L ⊆ (interior P)ᶜ

structure CompactPlacement (T S : Set Plane) (k : ℕ) where
  pieces : Fin k → Set Plane
  motion : Fin k → (Plane ≃ᵢ Plane)
  compact : ∀ i, IsCompact (pieces i)
  coverT : (⋃ i, pieces i) = T
  coverS : (⋃ i, motion i '' pieces i) = S
  disjointT : Pairwise (fun i j =>
    Disjoint (interior (pieces i)) (interior (pieces j)))
  disjointS : Pairwise (fun i j =>
    Disjoint (interior (motion i '' pieces i))
             (interior (motion j '' pieces j)))

def CompactPlacement.ConnectedInteriors
    {T S : Set Plane} {k : ℕ} (d : CompactPlacement T S k) : Prop :=
  ∀ i, IsConnected (interior (d.pieces i))

def CompactPlacement.AllButOneGood
    {T S : Set Plane} {k : ℕ} (d : CompactPlacement T S k) : Prop :=
  ∀ i j, ¬ BarrierGood (d.pieces i) →
    ¬ BarrierGood (d.pieces j) → i = j

def CoreJordanDissectsInto (T S : Set Plane) (k : ℕ) : Prop :=
  ∃ d : CompactPlacement T S k, ∀ i, IsJordanPiece (core (d.pieces i))

def GoodCompactDissectsInto (T S : Set Plane) (k : ℕ) : Prop :=
  ∃ d : CompactPlacement T S k,
    d.ConnectedInteriors ∧ d.AllButOneGood

def UnrestrictedCompactDissectsInto (T S : Set Plane) (k : ℕ) : Prop :=
  ∃ d : CompactPlacement T S k, d.ConnectedInteriors

def GoodCompactArbitraryScaleLowerBound : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, k < 4 →
    ¬ GoodCompactDissectsInto triangle (square s) k

def GoodCompactMinimumFour : Prop :=
  GoodCompactDissectsInto triangle (square equalAreaSide) 4 ∧
    GoodCompactArbitraryScaleLowerBound

def UnrestrictedCompactArbitraryScaleLowerBound : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, k < 4 →
    ¬ UnrestrictedCompactDissectsInto triangle (square s) k

end CurvedDudeney.Generalization
```

IsConnected includes nonemptiness. No separate IsConnected P is imposed. The at-most-one-bad condition uses a predicate rather than a computable cardinality test. No null-boundary hypothesis on pieces. The target UnrestrictedCompactArbitraryScaleLowerBound is deliberately separate and not a theorem claimed by this plan.

## 3. Elementary modules

### Core

Prove a general finite-family lemma in a Hausdorff topological space, or specialize to Plane:
1. closed P -> core P ⊆ P, interior (core P) = interior P, core (core P) = core P.
2. compact P -> compact core P.
3. homeomorphism h -> core (h '' P) = h '' core P. Use the existing IsometryEquiv.toHomeomorph adapter, verify exact API before coding.
4. If closure (interior X) = X, finite closed P_i cover X, then their cores cover X. Use finite intersections of dense open complements of closed frontiers; no Baire category theorem for infinite intersections required. In particular the proof works for arbitrarily large finite k and empty interiors.
5. Construct d.regularized for regular closed targets by reusing its motion field and applying the equalities above to cover and disjointness.
6. JordanPieceTopology -> CoreJordanDissectsInto T S k ↔ JordanDissectsInto T S k when both targets regular closed. Forward direction uses d.regularized; backward direction constructs d using the compactness and regular-closed consequences of JordanPieceTopology. Keep the proof parameter explicit until the existing topology module supplies it.

These obligations do not involve Torhorst and can be delivered first. They already settle stage 1 given the Jordan lower bound.

### Area

Define FiniteApproxInvariant G as a proposition on an abstract Group G, quantified over finite H and eps>0, with a finitely supported nonnegative probability on G, sum 1 and finite L1 translation error. A Finsupp G ℝ or finite support plus function G -> ℝ works. Avoid a noncomputable sum over infinite group elements except via support. Prove the abelian box construction and normal-subgroup extension in README §2.1. The key quotient formula is
```
h * section q = section (quot h * q) * cocycle h q
```
with cocycle in the normal subgroup. Use an arbitrary finite choice of section on supp and H-translates. If a library amenability/Folner result is present at the actual pin, it may replace this module only after checking statement and left/right convention.

For Plane isometries: use the affine isometry decomposition (linear orthogonal map plus translation) or explicitly prove it by subtracting f 0 and polarization. The kernel of the linear part consists of translations. Orientation preserving linear parts are rotations in real dimension two (matrix form [[a,-b],[b,a]]), hence commute; determinant sign quotient embeds in the two-element multiplicative group. These facts suffice for the two extension steps. No discreteness or freeness hypothesis on the action.

Formulate weighted finite injection lemma for generic x outside finitely many closed frontiers pulled back by the support indices. Choose owner from the exact cover; pairwise disjoint interiors give uniqueness. The map into translated GROUP indices, not points, is injective. Sum inequality on Finsets extends from a dense set to the complement of the moved TARGET boundaries by local constancy of target indicators. Keep these two exceptional sets separate:
- original piece-frontier set: nowhere dense only;
- target-frontier set: null only, needed for integration.

Use Lebesgue volume on Plane, indicator integrals for finite volume and isometry measure preservation; coefficients real nonnegative, or ENNReal until passing to finite real areas. Integrate finite sum inequality, let eps tend to zero by order inequalities and positivity. Prove both directions using inverse motions. The measure-preserving API for arbitrary affine Euclidean isometries needs actual confirmation/adapter. Do not assume arbitrary topological homeomorphisms preserve volume.

Target statement shape: for d : CompactPlacement T S k, compact targets and volume(frontier T)=volume(frontier S)=0 imply volume T = volume S. Specialize with the elementary triangle and square area formulas and positive s. The project already has a separate arbitrary-scale obligation on the Jordan path; reuse its target area formulas if available, not its Jordan-only half-boundary identity.

### NoHoles

After area equality, use metric diameter bound sqrt(2)*equalAreaSide < 2 and three distinct vertices from the audited triangle coordinates. Show exactly k=3, unique tip owners and neighborhood ownership. Then for fixed core A_i:
- every other interior avoids closure (interior A_i) by openness and pairwise disjointness;
- tip neighborhood of each other core meets both its interior and exterior T;
- all other interiors lie in the same connectedComponentIn A_iᶜ x as the exterior T;
- any component different from it is open and would meet the dense union of core interiors (contradiction).

Supply exterior connectedness of a bounded convex triangle and local path connectivity of Plane. No plane-boundary graph, Euler relation or LC used. Connectedness of U_i and A_iᶜ and regular closedness give the two-component description of frontier A_i. Show A_i \ {p} connected using connectedness of an open connected plane set with a point removed, by polygonal paths detouring around the point. This lemma and its closure argument prove no cut points.

Suggested interface as explicit theorem goals (not declarations):
- small_placement_three : connected interiors and k<4 imply k=3 (actually no connectedness needed).
- small_core_complement_connected : ... -> ∀ i, IsConnected (core (d.pieces i))ᶜ.
- small_core_common_frontier : ... -> frontier (interior P_i) = frontier (core P_i) = frontier (core P_i)ᶜ, with parentheses around complements in real code.
- core_delete_point_connected : ... -> ∀ p ∈ core P_i, IsConnected (core P_i \ {p}).

## 4. New standard planar topology dependency

The key new theorem is Torhorst, not an implication of the audited Jordan separation API alone. The exact paper reference is Jolivet–Loridant–Luo, arXiv:1411.6776, §3 Thm 3.1 (PDF p.6). Needed versions:
- TorhorstLC: compact connected locally connected nondegenerate plane set M, x∉M -> locallyConnectedSet (frontier (connectedComponentIn Mᶜ x)).
- TorhorstJordan: same assumptions, plus every M\{p} for p∈M connected, plus a nondegeneracy hypothesis (e.g. (interior M).Nonempty for the sole use here) -> IsJordanCurve (frontier (connectedComponentIn Mᶜ x)).

Do not declare them as custom axioms. They may be definitions of Prop contracts temporarily, with the final reduction theorem accepting their proofs as explicit arguments, in the same style as the current scaffold. To obtain an unconditional theorem they need a proved implementation. Their availability in the pinned libraries was NOT established in this pass. The existing Schoenflies Jordan separation/extension theorem can consume the resulting Jordan curve, but does not by itself produce one from a wild boundary. A proof of the converse Jordan theorem via bilateral accessibility and a Caratheodory-type extension theorem is another possible route, but also requires verified new results. Do not silently assume every simply connected domain has injective boundary extension.

For the polygonal subclass, there is a potential cheaper separate implementation that does not need Torhorst: the finite supporting-line arrangement ensures core boundary is a finite segment graph; no isolated/terminal vertices follow from common boundary of the two connected domains and local complement of a single ray being connected; a finite graph of minimum degree >=2 has a simple cycle. Section 4.4 of the paper reduction then forces the whole core boundary to be that cycle by Jordan separation. This is the scope strategy of the v1.0.0 polygonal proof, not a claim of a completed adapter or a new Lean graph implementation.

## 5. JordanRecovery

Prove the finite closed-union LC lemma using connected neighborhood bases: at x exclude the finitely many compact sets not containing x, and take the union of small connected neighborhoods in all remaining sets. Prove LC of A from LC of frontier A by adjoining segments from each sufficiently near interior point to a nearest frontier point; metric compactness supplies nearest points and a closest-point argument prevents earlier boundary crossing. Then apply TorhorstJordan to A (no cut points from NoHoles). Its unique complementary component is the exterior; Jordan separation identifies A with frontier A union its bounded complementary component.

For BarrierGood, the barrier L need not be connected: use finite ConnectedComponents of the compact LC subtype, positive distances between finitely many components, segments to nearest barrier points from the connected exterior of the core, and paths in that exterior to a fixed basepoint. Their finite union is a compact connected LC barrier M. Verify int(core P) is a component of its complement by open/relative-closed connectedness. TorhorstLC gives LC of frontier(core P). This avoids a false hereditary LC lemma for subsets of L. For the original boundary certificate L=frontier P, use interior equality and core subset P. In particular any finite union of compact segment images is LC.

For the third piece use M=frontier triangle ∪ A_1 ∪ A_2 (good cores). Each touches frontier triangle, so M is connected; finite closed-union LC makes M LC. Prove the exact set equality
```
interior A_3 = interior triangle \ (A_1 ∪ A_2)
```
and hence the left side is a component of Mᶜ. Apply TorhorstLC then the previous recovery theorem. Alternatively exploit the BarrierGood theorem directly on P_3 with this M. No need to prove any third piece boundary condition separately.

At the Mathlib pin, the following source was actually read:
- https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/Mathlib/Topology/Connected/LocallyConnected.lean (blob b634ba83b6634beacde9818863700fb12a0fd791): LocallyConnectedSpace, locallyConnectedSpace_iff_connected_subsets, locallyConnectedSpace_iff_connected_basis, IsOpen.connectedComponentIn, isOpen_connectedComponent, Finite (ConnectedComponents α) under compact LC assumptions.
- https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/Mathlib/Topology/Connected/Basic.lean (blob 905b1b9ea09162d8a462b4a5d89aefb380cec759): IsConnected.nonempty, IsConnected.closure, IsConnected.subset_closure, IsConnected.union. These support the elementary connectivity modules, not the planar Torhorst theorem.

These names were inspected as source, not typechecked in a new module. All signatures/casts still require elaboration with the pinned compiler.

## 6. Final proof and verification obligations

Target theorem shape (informal signatures):
- regularization_adapter : ... -> CoreJordanDissectsInto T S k -> JordanDissectsInto T S k.
- generalization_lower (hJordan : LowerBound) (hTopology : JordanPieceTopology) (hTorhorstLC : TorhorstLC) (hTorhorstJordan : TorhorstJordan) : GoodCompactArbitraryScaleLowerBound.
- generalization_minimum (hJordan : MinimumFour) (...) : GoodCompactMinimumFour.

Only the still-unproved proof dependencies may appear as explicit Prop arguments in intermediate theorems. Supply the real proofs of all arguments in the final theorem. For the upper bound use the existing four Jordan pieces and JordanPieceTopology, each frontier circle is LC so all satisfy BarrierGood; no new geometric witness. Do not assert the unrestricted target from the two-good-piece proof.

The resulting project dependency is a one-way extension: Statement -> existing Jordan proof -> generalized lower bound. The new area theorem and Jordan recovery are independent inputs; existing finite checker and nonlinear core proof need no revisions. For arbitrary scale, use the new all-k area theorem before invoking fixed-side LowerBound. This also avoids imposing any arbitrary-scale result on the existing roles.

Validation plan: separate worktree/branch only, pinned dependencies, actual new-file typecheck, lake build, #print axioms on every exported theorem, no custom axioms/sorry/native_decide. Since the existing formalization has not yet completed the Jordan lower bound, a conditional adapter can be checked first and final unconditional theorem assembled later. This turn did not run Lean, did not implement the Torhorst theorems, and did not modify the existing formalization. The source of the ordinary mathematical proof is README.md, not an executable proof certificate.
