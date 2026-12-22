# Round 36 — the triangle bound from five sides on, and localization at infinite bad components

**22 December 2026.** Continuing [Round 35](ROUND-35.md) on [its dedicated research branch](https://github.com/tara-sooo/math/tree/research/regular-polygon-dissection-wild-native-round-35). The unrestricted problem is open in this work. These are mathematical arguments with integer-assisted proofs for the triangle exclusions. They have not been formalized in Lean.

## The main unconditional result

Let a finite family of compact subsets cover one of two equal-area closed regular polygons and let its individual isometric images cover the other. Assume disjoint ambient interiors within each placement. Count the sum of the numbers of connected components of those interiors. Reflections are allowed independently. No smoothness or boundary measure hypothesis is made.

**If one host is an equilateral triangle and the other has at least five sides, the count is at least four.** Even fractional area transport by three motions is impossible for these pairs. The three parts are independent once the elementary component and local forcing rules have been set up.

| Target count | Proof and reproduction |
|---|---|
| 5 | [Pentagon](round-36/pentagon.md). Count the incidences at vertices other than the apex. Two arrangements suffice, including a duplicated vertex and all supporting tangencies. |
| 6 | [Hexagon reduction](round-36/hexagon.md), [all remaining positions](round-36/interior.md), [shorter certificate](round-36/small.md). Open Hall obstructions use at most three sites in one tag. Two suffice except possibly for two tips landing at a common hexagon vertex. |
| 7 and higher | [Uniform annulus proof](round-36/annulus.md). The entire infinite range is covered by finitely many parameter bounds. Open Hall obstructions use at most two sites. |

## Other side counts and actual motions

The notation for the full graph and bad-only graph is in [Round 35](ROUND-35.md#exact-problem-and-conventions). In particular $Z$ means the intersection of the three closed bad sets, not the entire triple contact. A position is tagged by the placement, while a frame records a composed isometry and its output tag. Counting the frames instead of the positions can change a finiteness assumption.

* [An outer contribution from every omitted label](round-36/extreme.md) applies to all choices of two retained motions simultaneously. It locates necessary rim contact by extremal strips or an exact vertex-sector cut.
* [Finite physical bad components suffice for boundary matching](round-36/finite_physical.md) removes the finite realized holonomy assumption. It uses short arcs based at the exceptional centers and counts only the branches needed for the external matching.
* [Localization at a physically infinite triple-bad point](round-36/physical_localization.md) works even if infinite components occur elsewhere. For an invariant signed rim defect, the full components carrying the defect must have closures meeting $Z$ at positions with infinite physical bad-only component. In the finite-line-stabilizer case there is a uniform interval statement. It uses the block argument of [uniform access](round-36/uniform_interval.md). The earlier [straight length estimate](round-36/defect_length.md) illustrates the role of first entries into the center balls.
* [A finite geometric criterion for a counterexample](round-36/finite_patches.md) uses nested connected dyadic patches, rational motions, one-sided density and a residual cover. It requires one resolution sequence to work for all heights.

## Scope and remaining obligations

The [strategy audit](round-36/strategy_audit.md) distinguishes active dependencies, sufficient tests and equivalences. It gives explicit failure modes for trying to use bounded Hall cardinality universally or to forget intermediate membership in the signed boundary pairing. The unrestricted triangle–square case and pairs with both counts at least four are not settled here. An arbitrary zero-defect pose need not have the same obstruction as a nonzero-defect one. Neither an infinite component nor a successful finite test constructs a dissection. No compact counterexample is claimed.
