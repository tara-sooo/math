# All three finite geometric masks are necessary on the true square rim

**Theorem.** Let three regularized compact cores with connected interiors realize an equilateral triangle \(S\) and an equal-area square \(Q\), by arbitrary independent plane isometries \(f_0,f_1,f_2\). For every label \(i\), a relatively open interval on a true square side is at **positive distance from both other finite triangle masks** \(f_jS,f_kS\). In particular the entire inward collar of a shorter such interval is forced geometrically to label \(i\). No pair of the three finite triangles can cover \(Q\). This is stronger than merely having three actual exclusive intervals: another outer triangle cannot geometrically offer the same point on these intervals. The source already has geometrically forced triangle-tip sectors because its side exceeds the square diameter.

This rules out a geometric redundancy, **not** the whole three-piece dissection. The verified implication uses the genuine source six arms; no claim of impossibility here for fractional transport alone.

## 1. Geometry and enumeration

Suppose slots 1 and 2 were a geometric cover of \(Q\). Each slot has a closed \(60^\circ\) infinite cone, from its own target apex \(Y_i\), bounded by the true source side images. Each square vertex lies in at least one of the two *finite* triangles at a point other than that triangle's apex: if one donor has its apex at this square vertex, its \(60^\circ\) cone omits an open sector of the \(90^\circ\) quadrant, which forces the other finite triangle to contain the vertex by closedness. The distinct-tip theorem excludes a common apex; in fact even without it two \(60^\circ\) sectors could not both be actual at the same \(90^\circ\) square corner with disjoint interiors. A \(60^\circ\) cone based in the square cannot contain two opposite square corners not equal to its apex (subtended angle at least \(90^\circ\), by the circle on the diagonal). Thus each donor counts and finitely contains two nonapex vertices, adjacent, and the two pairs form opposite sides. We do *not* need either side to be held by a single material.

Use the angular/far-exit charts of the [open-apex](square_open_apex_incidence_and_zero_corner.md) and [closed-apex](square_all_apices_count_nonapex_corners.md) verifiers. Normalize square circumradius to 1, name the two geometric donor facets \(z_0z_1,z_2z_3\), and assign them to slots 1,2, respectively, so their charts are 8 and 10. Their far-exit arcs, with genuine supporting extensions allowed, must cover both intervening square sides, simply from geometric coverage; isolated apices do not fill any omitted interval. For a positive upper or lower supporting leg allow the known four-unit outward extreme-tilt band and use the actual geometric reach estimate in place of the ordinary wing fraction. The base inequalities are imposed at each donor's two finite corners. Slot 0 has no imposed base corner, although the prior [nonapex-corner theorem](square_all_apices_count_nonapex_corners.md) ensures its infinite cone counts at least one corner. The group of symmetries of the unordered pair of opposite donor sides is transitive on the four singleton-corner choices, on the two donor sides, and on the two intervening sides. A swap of donors is combined with the corresponding source permutation, with all determinant signs reconsidered. This gives slot-0 charts \(4,8,9\). The [at-most-one-rim-tip theorem](triangle_square_at_most_one_rim_apex.md) leaves five pairs of primary leg flags \((0,0),(1,0),(2,0),(0,1),(0,2)\). A tangent **third** slot is included: the third slot's continuous tilt and both wing fractions are entirely free on their closed boxes and none of the two-donor width conditions relies on it. Thus \(3\cdot 5\cdot 8=120\) root charts cover all genuine poses in question, including the one-true-corner stratum. The two preceding reductions are available genuine-core results; they are needed for this 120-row enumeration, not conclusions of these rows.

## 2. A deletion-only certificate

The [fixed C++17 verifier](check_square_two_geometric_donors.cpp) is commit **cbeacca11e7a9c4a9b7be719eff7888860248ab5**, blob **452397ef8d43931d062d77b764ceedf16b9f6880**. Starting from the [earlier suppressed physical slot verifier](check_square_suppressed_rim.cpp), fixed **92c86d96da211aa6f08c99283d96b270c761c282**, it deletes **both** blocks that checked known actual ownership on the square: neither the two full primary bars nor any of the connecting-side samples are required to belong to a prescribed set of physical owners. There is no fourth-motion capture test in this verifier. It retains only:

1. the chart's finite-primary-corner, geometric square cover and apex containment conditions, with the established outward arithmetic tolerances;
2. the [six true source arms](triangle_square_physical_source_arms.md) and the corresponding closed source prefixes from the two endpoint reaches;
3. original local open competing-label demands and missed square test points under the two *geometric* donors.

The competitor tests at a forced closed source arm use an open contradictory neighborhood, hence regular closure; they do not treat its boundary as negligible or the whole source arm as exclusive. No square crossing, true-square-rim allocation, true common point, or new closed-bay theorem is used by the program. Source and point variables and all retained integer margins are unchanged. In particular failures of a two-donor **geometric** cover at an interior square test point are valid even though the third slot may physically own that point.

Reproduce on a C++17 compiler:

~~~sh
g++ -std=c++17 -O3 check_square_two_geometric_donors.cpp -o c
for flags in '0 0' '1 0' '2 0' '0 1' '0 2'; do
  set -- $flags
  for chart in 4 8 9; do for sign in 0 1 2 3 4 5 6 7; do
    ./c "$sign" "$chart" "$1" "$2" 0 1 || exit 1
  done; done
done
~~~

[The 120 lines](two_geometric_square_donors_120_runs.txt) are fixed at **51ebaba4b756f23adc2233bc4f7ed9b1cc3591d5** (blob **a32c0ae28accafb7d853b3e6e394143ca86596b7**). From the fixed source freshly compiled, all processes exited zero: **13,537,532** visited boxes, **1,283,862** geometric rejects, **5,484,964** other rejects, maximum depth **46**, zero unresolved. Each row accounts for its entire rooted binary tree and all eligible level-seven partitions. Pinned and dedicated-branch file contents were compared. No conclusion relies on a zero-corner or double-tangency row not included here.

## 3. Forced open square arcs, and a consequence for split traces

If two finite masks did cover the entire true square rim, neither could cover it by itself (it would contain the equal-area square and thus equal it). The two resulting nonempty closed sets on that connected rim must meet. Coning every rim point from one such common point inside both convex masks covers the entire solid square with those masks. This contradicts §2. An omitted rim point has a positive-distance neighborhood from both closed masks and hence contains an ordinary true-side subinterval as asserted. A shorter closed subinterval has a uniform positive clearance. This is a purely geometric way to select the three named, strictly forced square anchors, in addition to the three strictly forced source-tip anchors.

In [the footprint/capture theorem](split_rim_captures_a_whole_foreign_material.md), every foreign material now has a geometrically forced target anchor strictly outside the other label's finite triangle. Consequently **every bay** of each footprint has both a source-bank portal and a target-bank portal. A split square-rim trace can never capture an entire foreign label in its *finite* triangle: the alleged pair of remaining finite triangles would cover \(Q\). The forward clipped cap must exist, be filled by the captured-in-the-infinite-cone foreign label, and its maximal square vertex be exclusive to that label. In particular a material with two finitely held nonapex square vertices cannot have a split rim. For the \(2,2,0\) actual corner allocation neither primary can split. The other branches, including a putative split with a positive forward cap, are not excluded by this theorem.
