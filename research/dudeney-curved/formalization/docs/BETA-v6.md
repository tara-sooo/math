# β — v6 actual straight skeleton and residual finiteization

Fixed starting commit: 3ddf1c523f5dfb93fac3f038b72909775ff32b9e.
Working branch: research/dudeney-curved-formalization-v6-beta.
Base dedicated integration run: [47786159983](https://github.com/tara-sooo/math/actions/runs/47786159983), successful.
Paper: [COMPRESSED-PROOF.md §2–2.1](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md),
AUDIT.md and LEAN-PLAN.md at the same revision.
V5 beta verified source 6cd303d164d80e54d566c43c899fbc0b45acf782,
run 47755885445. V6 already extracted generic arc topology to ArcPacking.lean.

## Actual skeleton construction — source checkpoint

Source: [3756c0be6f21a3bb2cefac37a7512839536c3936](https://github.com/tara-sooo/math/commit/3756c0be6f21a3bb2cefac37a7512839536c3936).
Dedicated run [47799314434](https://github.com/tara-sooo/math/actions/runs/47799314434) is the first check of the complete new skeleton source.
The provider declaration has a proof body; verification status is still pending.

- maximalStraight_disjoint_open: actual relative openness and a short straight subsegment give two distinct shared points if interiors meet, forcing the same maximal carrier.
- finite_maximal_family_of_diam, finite_maximal_keys_at_point, finite_marked_maximal_keys: global Jordan packing on intrinsic owner/carrier keys, not on parametrization identities.
- segment_on_common_line, maximalStraight_absorb_line, maximalStraight_absorb_segment: prove a local-to-global maximal-segment extension theorem. On a supporting line, the compact component containing a nondegenerate starting subsegment is exactly the chosen maximal segment. An additional real interval meeting this component and locally lying in the boundary at every intersection point has a relatively open and closed intersection; connectedness gives full containment. No arclength or residual finiteness.
- maximalStraight_whole_overlap: one used-color-unmarked maximal carrier has a genuine ordinary match at any positive overlap point. Whole ordinary transport sends it into the other boundary. Applying the maximal extension lemma in each direction gives equality of the closed carriers, even when the other carrier is globally marked. In the reverse direction use the actual local ordinary charts along the image of the first carrier.
- overlap_diam_of_unmarked, reachable_diam_marked, finite_straightKeys_actual: every edge with at least one unmarked carrier preserves diameter. By induction every reachable size is the diameter of a marked carrier. Each such positive size has a finite global fibre. This compresses the paper's separate finite-neighbor argument; finite neighbors also follow by separating marked and unmarked neighbors.
- outer_supporting_corner, lineMap_of_common_linear_level, exterior_maximal_marked: take the midpoint of a genuine exterior subsegment. An active supporting halfspace contains both ends in its supporting line and contains an actual corner. If the maximal intrinsic carrier were unmarked, the unique-owner local exterior chart of Alpha makes the interval from the exterior subsegment to the corner locally part of that piece boundary. The same maximal extension theorem forces inclusion of the corner, contradicting unmarkedness.
- exterior_straight_reachable, certifiedSkeleton: compose the finite keys and exterior reachability with the preexisting skeleton_of_finite_keys_outer. The latter constructs the exact selected keys, seed and point saturation; no FiniteResidual premise, no ray/rank2 machinery, no enumeration.

## Remaining providers

1. finiteClosureGaps: use Alpha.exteriorIntervals directly (do not import RoundSix). An unmarked exterior occurrence has a relative neighborhood on the exterior by sole-owner local equality. The already-proved unmarkedExteriorStraight supplies straight germs throughout that neighborhood; therefore it cannot lie in K. Nonexceptional closed gaps have K endpoints, so have an ordinary point in either color and the existing residualGap_whole_match applies. Show the target K has two distinct endpoints. For singleton K the complement is connected by two compact charts cut at the singleton and a second point. Empty K needs no gap proof. For nontrivial K, use owner/color/gap states, finite exceptional sets, positive diameter packing, finite return word, plane-wide order-four isometry and extension of the finite ordinary word near an endpoint in K. Then periodic pocket exclusion proves every walk hits an exception.
2. closureDecomposition: use finite complement gaps to partition the circle at finitely many gap endpoints and marks. The remaining closed intervals and isolated endpoints give the exact nonisolated support and isolated-point set. Properness follows directly from residualClosure_proper_of_exterior and Alpha.ownerExteriorStraight.
3. certifiedTwoBadFromInfinite: actual two independent color partitions, added-cut parity and positivity, actual port pairs and local triple germ contributions, then the existing port inventory and odd-weight arithmetic. Do not use FiniteResidual.
4. certifiedWholeArcPartition: apply interval decomposition to the complement of selected closed carriers and the finite residual points; retain each selected maximal carrier as one identifier. Whole matching of all remaining arcs uses actual interior ordinary transport, endpoint limits and invariance of the selected/residual saturation, including marks at endpoints.

## Reusable API and integration

The new line absorption argument can be extracted to a general compact set K:
```lean
-- Proposed general shape (not an additional axiom or a new shared definition):
-- maximal segment A in compact K, a nondegenerate reference subsegment,
-- a real interval B on the same line meeting A, local membership B near
-- every point of A ∩ B ⇒ B ⊆ A.
```
Its proof only uses compactness, affine interval coordinates and connectedness.
The carrier-key specialization uses Jordan topology only through shared ArcPacking.
An analogous local-to-global connected-arc transport for actual gaps is already in v6. These can be reused for curved/polygonal dissection equivalence without triangle/square assumptions. Only exterior corner marking uses actual polygons. Plane-wide fourth power is genuinely a Euclidean-plane fact; it must not be conflated with the square-on-arc statement in a general metric space.

No shared API modification is requested at this stage. Dedicated branch CI is adapted from v5 beta and keeps the pinned-input, policy and complete transitive axiom audit. The integration-only snapshot script verifies the *old exact role snapshots* and is not used to reject new owned beta code. Other roles, dependency pins, Statement, and old branches are untouched.


## Alternative finiteization: diameter fibres and invariant thickened pockets

This is a proof-design refinement of the periodic-word argument, not yet a new Lean provider at the skeleton checkpoint.

Let (K_i) be the actual residual closure on owner (i), and let a gap mean a connected component of its complement in the intrinsic Jordan boundary. Restrict to owners for which (K_i) has two distinct points, so every gap closure is an actual nondegenerate compact arc with both endpoints in (K_i). Call a gap exceptional if its closure contains any original mark of either placement. The already-verified packing theorems give a finite set of exceptional gaps and finite fibres for every positive diameter, globally over owners.

If a diameter (d>0) occurs but does not occur among exceptional gaps, take the entire finite family of owner-tagged closed gaps of diameter (d). Every member is unmarked in both placements. For each placement, existence of an ordinary contact at a closure endpoint and whole-gap transport send that member to another member of the same family: the target closure has two distinct endpoints, and diameter is preserved. No choice of a phase, cycle, or return word is needed.

For each member and each placement, the actual local ordinary charts cover the compact carrier, with a fixed destination owner and rigid map. Intersect each chart with the complements of the two finite mark sets. The union of these open charts contains the compact carrier, so there is a positive uniform radius whose metric thickening is contained in the union (IsCompact.exists_thickening_subset_open). Take the minimum of the finitely many radii. For every intrinsic boundary point in this common-radius thickening of any carrier, the ordinary partner exists and belongs to the common-radius thickening of the matched carrier, because the rigid map preserves distance and maps the entire carrier onto the target. The union of the owner-tagged relative thickenings is therefore unmarked and closed under both actual ordinary matches. The verified residual_misses_ordinary_pocket theorem excludes the residual from this union. An endpoint in (K_i) has a residual point in every neighborhood, giving a contradiction.

Consequently every gap diameter occurs among finitely many exceptional gaps, and the finite positive-diameter packing theorem gives finite total gaps. This argument does not require the ambient isometry's fourth power, and in fact uses only isometries of a metric space, local whole-carrier matches, compactness, finite colors/owners, and the marked reachability definition. It is useful independently of Dudeney-specific angle and incidence constraints. A natural proposed API (illustrative; exact types should be checked in the implementation) is:

```lean
theorem finite_whole_family_misses_residualClosure
    {D : Three} {I : Incidence D} {F : Skeleton I}
    (J : IncidenceGeometry I) (S : SkeletonCertificate F)
    {σ : Type*} [Finite σ]
    (owner : σ → Fin 3) (C : σ → Set Plane)
    (hcompact : ∀ s, IsCompact (C s))
    (hb : ∀ s, C s ⊆ frontier (D.pieces (owner s)))
    (hm : ∀ s x, x ∈ C s → ∀ c, x ∉ I.marks c (owner s))
    (hmatch : ∀ s c, ∃ t,
      owner s ≠ owner t ∧
      ordinaryTransport D c (owner s) (owner t) '' C s = C t)
    (s : σ) : Disjoint (C s) (residualClosure F (owner s))
```

Here whole-image equality and the mark-free hypotheses produce actual ordinary contacts at every point of each carrier. No unproved common theorem or stronger residual-finiteness assumption is used in this proof design. The original plane-wide fourth-power statement remains a separate geometric theorem if a literal periodic-point construction is wanted.
