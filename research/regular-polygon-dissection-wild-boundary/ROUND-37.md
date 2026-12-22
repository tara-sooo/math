# Round 37: triangle–square, and the two signs of the general obstruction

Active branch: `research/regular-polygon-dissection-wild-native-round-37`. Parent: `1e353e975ed663bbdc90268e503db0359080e9ed` (the identical Round 34 and Round 35 tips after the authorized fast-forward). This round does not alter either earlier branch. Read [Round 36](ROUND-36.md) and its [strategy audit](round-36/strategy_audit.md) first.

The mathematical goal and the model are unchanged: distinct equal-area regular polygonal hosts, arbitrary compact pieces with disjoint interiors, rotations, translations and reflections allowed; bound the *total number of interior components*, not the number of motions or of closures. There is no regularity or measure assumption on boundaries.

## What is proved at the parent

* Equilateral triangle versus regular (m)-gon, (m\ge5), excluded even for three prescribed-isometry fractional allocations; the separate ranges and certificate dependencies are listed in Round 36. The square is not included.
* In the general problem, finite physical bad components and a nonzero doubled signed rim defect give genuine restrictions. The universal topological/existence implications have not been proved. Finite checks with growing resolution must preserve the quantifiers in the dyadic criterion.

## Live work

1. Triangle–square: classify which true square vertices and ordinary rim points can belong to the three actual triangle masks, preserving the opposite-side cut. Source side (2/3^{1/4}), altitude (3^{1/4}<\sqrt2) in the unit square scale.
2. Triangle–square: build honest pose exclusions for continuous families, especially unrestricted interior images of source tips. Distinguish fractional transport obstructions from conclusions using connected interiors.
3. Triangle–square: use planar separation and actual connected material to recover rim/switch structure not implied by the comparison diameters. In particular the opposite tip's material cannot be assumed physically absent on a source side.
4. Both counts at least four: separate the nonzero and zero (resonant) signed-defect paths. Work on actual physical bad-only orbits and realizable contact, not unfiltered group orbits.

[Resume and checks](round-37/RESUME.md). New claims get dedicated proof files and independent review; an index entry is not a verification. The whole theorem and its Lean formalization are still open.
## Verified Round 37 results as of 2026-12-22 03:04 UTC

* **Triangle–square: at most one actual material meets its opposite triangle side.** [Proof](round-37/triangle_square_at_most_one_opposite_contact.md) and [integer checker](round-37/check_two_remote_unit_square.mjs): the two-remote case forces the very same inverse unit square to contain compulsory corner prefixes and to have an entire unit edge inside the two remote masks. All positions of its midpoint are eliminated by strict integer certificates (81,523; independent replay, zero unresolved). The [three-remote geometry](round-37/triangle_square_no_three_opposite_hits.md), [distinct remote tiles](round-37/triangle_square_distinct_remote_corner_tiles.md), [source arms](round-37/triangle_square_physical_source_arms.md), and [true unit triple bar](round-37/remote_caps_and_actual_unit_triple_bar.md) explain the dependencies. The remaining actual-remote counts are **zero or one**.
* [Two square-corner landings](round-37/triangle_square_double_corner_exclusion.md) and [all three tips on the square rim](round-37/triangle_square_all_three_rim_apexes.md) are excluded, with distinct scopes. The all-rim calculation uses actual connected pieces. [Actual square-rim dominoes](round-37/actual_square_rim_dominoes.md) apply to every square versus a different regular polygon, not only the triangle. [Cone-incidence result](round-37/square_all_apices_count_nonapex_corners.md): even with a boundary apex or supporting ray, each infinite cone must contain a nonapex square corner. This is not yet an assertion about the truncated physical material.
* General original model: [all six closed-bad pair contacts and tame rim accesses](round-37/six_bad_contacts_and_tame_rim_cuts.md); [disconnected pair graph forces a non-locally-connected triple](round-37/pair_graph_and_irreducible_triangle_triple.md); [common-bad support](round-37/common_bad_support_crystallization.md) and [dendrite/indecomposable obstructions](round-37/dendrite_centers_and_indecomposable_bad_obstructions.md). [Indecomposable packet localization](round-37/indecomposable_packets_and_rim_localization.md) and [subexponential two-tag escape](round-37/subexponential_two_tag_escape.md) refine the two original defect branches. These are not all-pose exclusions for all polygon pairs.

No full four-component theorem or project-level Lean formalization has been obtained. See the handoff for the active cases rather than restarting the eliminated branches.
