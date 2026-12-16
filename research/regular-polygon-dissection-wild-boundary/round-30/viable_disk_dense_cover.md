# A second exact dense convex cover with viable infinite geometric routes

**Geometric example only; exact Hall obstruction excludes an actual dissection.** Use the same centered unit-side equilateral triangle and equal-area square as the [finite-route extinction fixture](bad_viability_dense_cover.md). The new rational rotations have tangent half-angles
\[
 (30664851,50000,-23048477)/10^8
\]
and translations
\[
 (417338,19290274),\quad(-21092833,-4034337),\quad(5851098,-20190754),
 \qquad\text{all divided by }10^8 .
\]
This is a chosen small perturbation of the nearly two-Hall exploratory pose, not that pose itself. All certificates below use the adjusted rational parameters.

## Exact strict cover and density

The source is \((-1/2,-\sqrt3/6),(1/2,-\sqrt3/6),(0,\sqrt3/3)\); the square is centered with half-side \(3^{1/4}/4\). The [standalone geometric verifier](viable_disk_dense_cover.js) uses exact signed quartic-field operations as in the extinction note. It checks both convex covers by subdividing triangles: all three vertices of each leaf map (or inverse-map) strictly inside the appropriate convex host for one common label. Thus convexity gives all its points. The source test closes after 13 nodes (depth 2), the target after 50 nodes (depth 8), each with no unresolved subtree. For the three extreme source vertices in CCW order the sets of geometrically eligible maps are exactly \(\{0\},\{1\},\{2\}\).

All pairwise relative rotation angles have rational cosines outside \(\{-1,-1/2,0,1/2,1\}\). A rational cosine of a root of unity must belong to this set, since twice the cosine is an algebraic integer. Hence all three pair orders are infinite. Also the two normalized relative rotations fail to commute, checked exactly at zero; their commutator is a nonzero translation. Conjugating it by one irrational rotation yields full-plane-dense translation closure. The conclusion also follows using the irrational return below.

## A legal invariant disk, but no actual ownership asserted

Start in the triangle. Replay the alternating forward/inverse word
\[
                 [0,1,2,0,1,2,0,2].
\]
Its return is a nontrivial rotation centered approximately at \((-0.1361052639405,0.1181389622042)\). The center is computed exactly as \(b/(1-a)\) from the affine complex return \(az+b\); the displayed decimals are only diagnostics. Its cosine is rational, approximately \(0.49917686589236\), and exact comparison excludes the same finite list above, so the return has infinite order.

The verifier certifies that the **entire closed disk of radius \(1/100\)** about that center travels within the indicated host at each of the nine site positions from initial site to return. For each polygon edge it compares the positive signed cross product of the site center with the side to the disk radius times the edge length, by exact squaring. The return preserves the disk. The first and last labels differ, and no adjacent labels repeat. Thus every point of the disk admits this geometric route in both directions indefinitely; every noncentral point visits infinitely many distinct sites at the ends of its blocks. All three labels occur on payload disks of positive area. In particular each bad-tag geometric viability iterate retains such disks; no finite or infinite pruning based only on existence of these nonbacktracking routes can kill them. Requiring use of all three labels infinitely often does not kill this example either.

At the eight site disks the labels geometrically available throughout the *whole disk* are respectively:
    
    02   01   12   02   01   12   02   012

All unlisted labels are excluded throughout the relevant disk by an exact strict line-distance bound, not an evaluation at the disk center alone. At the last site there is genuine extra geometric eligibility; the standard word is **not locally forced** there by the two-cover relation. This says nothing about actual label assignment or deeper viability of that extra edge. In particular no circle is asserted to lie in an actual piece boundary: the configuration is not a dissection.

## Exact area Hall failure

The independent [integer grid witness](viable_disk_grid_hall.py) checks the subset of 3,734 closed source squares on grid 256 encoded by column runs. All are within a rational inner triangle of the exact source. For each map the rational bounding box of each transformed cell is rounded outward, including grid-line endpoints, and only target grid cells within a rational outer square containing the exact target are retained. Their union has at most 3,501 grid cells. Therefore the deficit for the compact source set is at least \((3734-3501)/256^2=233/65536>0\), disproving the existence even of a feasible fractional area allocation. The witness finder used the same maximal matching grid as the earlier solid-cover control; verification reconstructs the union directly, not a floating matching solve. The standalone checker was separately executed and returns `256 3734 3501 233/65536`.

The exact covers, disk clearances, full-plane density (using the open noncrystallographic/noncommuting conditions), and strict Hall deficit persist in a sufficiently small pose neighborhood. In particular the Hall neighborhood follows by upper semicontinuity of the area of the compact geometric neighborhood of the fixed source subset. Viable nonbacktracking routes persist on positive-area disks in that neighborhood; infinitely many distinct geometric sites are guaranteed for the displayed irrational pose and for nearby parameters with irrational return, not for every nearby rational-angle return.

Reproduce the geometry via `node viable_disk_dense_cover.js`, the grid witness via `python3 viable_disk_grid_hall.py`. No Lean verification and no actual compact dissection are asserted.


## The extra geometrically eligible branch dies, giving a topological pruning beyond viability

The extra lane at stage 7 is geometrically possible for its very next step, but it does not survive nonbacktracking pruning. The [exact branch checker](viable_disk_extra_branch.js) follows label 1 from the whole stage-7 target disk backward to the source and overestimates its possible further moves by whole propagated disks. A child is rejected only if the entire disk lies strictly outside one side half-plane of the next host, tested by exact signed distance and squaring. For radius \(1/100\), writing words from the extra edge's beginning, the only possible length-two prefixes are \([1,0]\) and \([1,2]\); the only possible length-three prefix is \([1,2,1]\); there are none of length four. Thus label 1 cannot be a bad incidence at any point in this disk, or its actual bad-locus transfer would produce another finite nonbacktracking continuation. There is no assumption that each retained child disk is actually wholly feasible at this step.

After this finite pruning, every bad point anywhere on the eight word disks would be forced to follow the displayed word repeatedly, or its inverse. The allowed two labels at each step are distinct, and an arriving bad owner always needs another bad owner. For any noncentral point the irrational word rotation then forces an entire circle in one of the closed bad tags, impossible. This argument uses the **return of the whole word with three labels**, not the special pair-only radial rule.

The center is also excluded from any actual closed bad tag here. The R02 boundary-bumping argument in arbitrarily small balls at a non-locally-connected point produces other non-locally-connected points arbitrarily close to it: use the nondegenerate limit continuum crossing to the perimeter and take any other point of it in the ball's interior. Hence the non-LC set has no isolated points, nor does its closure \(B_i\). A bad center would be isolated inside this open disk after removing all its noncentral points, which is impossible. Transport to the other seven site disks preserves badness, so their centers are excluded as well. This leaves a genuine open neighborhood to delete from each geometric bad-tag candidate. The argument does not imply that all possible bad supports elsewhere in these hosts were excluded by this local trap; the independent area Hall failure excludes an actual dissection of the whole pose.
