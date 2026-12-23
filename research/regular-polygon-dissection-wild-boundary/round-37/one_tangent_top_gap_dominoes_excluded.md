# An ordinary tangent cannot have a corner-free selected square block

## Result

Consider a true three-core dissection between an area-one equilateral triangle and the unit square under the existing unrestricted compact-piece formulation. Each material interior is connected, the motions are arbitrary isometries, and all rim inclusions below are in the actual closed regularized cores. Suppose a source tip lands at an ordinary square-side point. By the preceding results it is the sole boundary landing and is tangent. Normalize \(Y=(a,0)\), \(A=(0,0),B=(1,0),C=(1,1),D_0=(0,1)\) with the tangent source ray towards \(B\). Its material \(I\) owns all of \([Y,B]\). In the cyclic square rim selection anchored on the three exclusive patches, start the \(I\) course at \(Y\) and assign \(B\) to \(I\). Some or all of the selected rim points may have additional owners. Call its successor \(K\) and predecessor \(P\).

**Theorem.** The chronological type \((\#I,\#K,\#P)=(2,0,2)\) is impossible. Together with the previously checked \((2,2,0)\), the only remaining possibilities are
\[
 (1,2,1),\qquad(1,1,2),\qquad(2,1,1).
\]
In particular each of the three materials owns at least one true square vertex. These vertices need not be exclusive. Neither the two-owner theorem at \(Y\) nor any restriction on remoteness is assumed. This does not exclude the three positive types or all triangle--square poses.

## Continuous family

See [the ordinary tangent and the five rim orders](one_ordinary_tangent_forces_forward_corner.md); [the two-domino normalization](one_tangent_opposite_domino_elbows.md), including the west-facing bisector bounds, tangent-label bounds, chart boundaries and the already excluded **other** gap; [the bilateral packet forest](first_rim_packet_forests_and_crossing_budget.md); and [the definite packet/area tests](every_square_rim_tip_is_a_two_material_wedge.md). Only the general packet and area implications, not the other paper's three-owner hypothesis, are used here.

In the current type the square course is: bottom \(P,I\) with change at \(Y\); east \(I\); top \(I,K,P\) in the direction from \(C\) to \(D_0\); west \(P\). Thus \(I\) holds the true elbow \(YBC\), \(P\) the true elbow \(D_0AY\). The zero count for \(K\) does **not** forbid it from truly owning additional corners. Its image triangle mask is still required to see at least one square corner by the earlier finite-mask corner theorem; this is not an extra actual assignment.

Set \(K,P,I=0,1,2\). Write \(L=2/3^{1/4},H=3^{1/4}\) for the source side and altitude. Orient true source sides in increasing vertex-index order. Each has a selectable single actual switch between its endpoint materials. On the side from \(j\) to \(I\) horizontal under \(I\), select it at distance \(L-1+a\) from \(j\). Indeed the last \(1-a\) belongs to \(I\) by \([Y,B]\), and an extension would exit the square. The first part is in \(j\) by the endpoint-material cover and closure. The two other switches are unknown.

Use seven continuous parameters: for \(K\), two tip coordinates and one half-angle parameter in a freely chosen quarter-turn chart; for \(P\), two distances of its tip from the right/top edges and the one-parameter family of west-facing bisectors seeing the whole western bar; finally \(a\). The three independent determinant signs and four overlapping charts give 32 roots. The full closed outer bounds, both ends of each chart, and equality cases are included.

## Necessary filters

The simple 24 rows of the [run record](tangent_top_gap_dominoes_all_runs.txt) use the basic opposite-bar kernel. In addition to the two-domino geometry its linear propagator relaxes angular error on each box before eliminating switches from the support inequalities. For consecutive owners on a true rim the inverse host masks must meet at their switch. For each unknown source switch the two forward masks must reach it, their lengths adding to \(L\). Bound tightening uses a supremum of the full box. Eliminating a different switch separately or dropping their correlations is a relaxation.

Test the uninterrupted east and west bars, the bottom \([A,Y]\), and compulsory source prefixes by finite nonbacktracking frontier words as in the cited papers. Interior to a host, a physical incoming frontier point has another closed frontier there. A full first-image bar cannot stop along a source rim with noncoincident support. For an interior tip, a first-leg source incident line passes through the interior landing and cannot be collinear with a square side, while the opposite parallel supporting line would be at distance \(H>1\). For \(I\) the only applicable coincidence is the horizontal bottom/tangent source side. At any fixed word depth, the other noncoincident line hits have finitely many parameters. Prove coverage on the dense complement and extend by the finite union of closed word relaxations. This is an interval statement, not an assumption of continued itineraries from individual special points.

For six additional rows apply the two-sided packet test. Its compulsory prefixes are actual frontiers by the course assignments, not merely viable convex-mask segments. A purported transverse crossing is used only when both pairs of endpoint tests have strict opposite signs. Multiple proper crossings of the same pair of paths, a forbidden crossing of good ends, or a forbidden cycle contradict the established forest/inward-tail conditions. Strict interior competition on a transported true bar or contradictory open-set demands also cut. Guessed samples or intersections are only nominees, rechecked with definite uniform margins. See the linked packet proof for the sign and error conventions. No regularity of the material boundaries and no bound on their area is used.

The last two rows add the following tightening, useful in other chronological families too.

**Named terminal.** Fix one simultaneous choice of the genuine intervals on all host facets. At a transported frontier point on a rim, a word with incoming label \(l\) may stop if that point lies on a selected interval for \(l\). Otherwise at least one *different* selected owner there permits a legal nonbacktracking continuation. Therefore it suffices to clip each possible coincident-rim terminal to the outer bounds for the named interval, keeping label changes as alternatives. This accommodates physical overlaps and common endpoints. The dense-parameter, finite-closed-union argument above handles isolated transverse hits.

**Shared switch contraction.** Store on each oriented facet an outer interval for each selected owner's physical course. Apart from mask reach and the known tangent switches, these initially can be the full facet. Compute the unions of allowed parameters for words starting with each label in the chronological order; clip a collinear terminal to its present named interval and accept all survivors when the word reaches the depth limit. Intersect each starting union with its current named outer bound. From 0, sweep the labels left to right: an upper bound on the attainable prefix endpoint can be advanced to the upper end of a component containing the previous bound. If the true cut was earlier and the next true interval goes past the bound, it contains that bound and is contained in one component. Otherwise retaining the previous bound is safe. Reverse the argument from 1 for lower bounds. A failure to cover the whole facet cuts the box; the backwards bound for owners \(i,\ldots,s\) and the forwards bound for \(1,\ldots,i\) enclose the entire course of owner \(i\). Reuse these tightened bounds as terminal guards in both tags. Induction over the finitely many passes preserves the original physical choice. No limiting procedure or uniqueness of the switches is needed.

In implementation the working scale is \(2^{20}\). The target facet parameter in scaled coordinates is \(x,y,2^{20}-x,2^{20}-y\), in that order. The source parameter is the oriented scalar projection divided by the squared side length, scaled back by \(2^{20}\); in normalized units it is \(1/L\)-Lipschitz, while the target coordinate is one-Lipschitz. Truncation of the radical side/vertices and the positions is covered by the base program's outward errors. Terminal clipping adds 80 units beyond the position/support error; prefix and suffix passes round outward. A depth/visit cap never counts as an exclusion. The integer-matrix error and signed-margin conventions are unchanged from the cited base and packet verifiers.

## Complete run

The 32 disjoint rows, cut vectors, depth-cutoff counts and pending stacks are in the [complete run record](tangent_top_gap_dominoes_all_runs.txt) at 0e438e01f13d2311f70a49fdf395facf2eb715ea. The self-contained checkers are:

| Kernel / commit | Applied charts | Boxes | Maximum depth | Depth survivors or pending |
|---|---:|---:|---:|---:|
| [true courses](check_tangent_full_east_west_courses.js), 8cc56d6445d930702b4330984b95e0ed1b2288fe | 24 | 7,285,726 | 39 | 0 |
| [packets, area and courses](check_tangent_full_east_west_packet_cuts.js), c036e141111da195797e08c9b6c6d1651afccd19 | 6 | 4,582,632 | 39 | 0 |
| [shared named terminals](check_tangent_full_east_west_shared_terminals.js), 5233a5a275c2c50db67493cf05a459127725d9dc | 2 | 2,166,128 | 36 | 0 |
| **All** | **32** | **14,034,486** | **39** | **0** |

The basic rows are all signs at quarter 0,2,3. The packet rows are the six quarter-1 charts whose first two signs are not \((-1,+1)\). The terminal rows are its two complementary third-sign choices: 1,160,449 and 1,005,679 visited boxes. Reproduce the last two by running the named-terminal checker with arguments (1, -1, +1, +1) and (1, -1, +1, -1), respectively, space-separated. Each row's node count equals twice its split count plus one, and its disjoint cut vector sums to its node count. These are author runs; independent replay is a separate status.
