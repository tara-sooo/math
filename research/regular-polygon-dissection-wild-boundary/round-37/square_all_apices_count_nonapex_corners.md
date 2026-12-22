# Every triangular tip cone counts a different square corner, even with rim tangencies

**All-placement necessary condition (not the full 3–4 theorem).** In any actual three-core equidissection of an equilateral triangle and an equal-area square, for each triangular tip its transported closed infinite \(60^\circ\) cone contains a true square corner **different from its own apex**. All angles, translations, reflections and positive-length rim tangencies are included. “Different” here means different from that particular apex, **not** that the three choices of counted square corner must be distinct. Nor is the entire counted cone the physical label or, when its base cuts the square, the actual triangle mask.

We complete the missing supporting-leg case of [the open-apex zero-corner exclusion and chart description](square_open_apex_incidence_and_zero_corner.md). That file is a separate, already verified computation without the arm-crossing rule. The current checker uses the larger closed domain of every branch, not a numerical sample or an assumption of strict inequalities.

## 1. Charts at all boundary points

Use the previous notation, square circumradius 1, \(h=1/\sqrt2,\lambda=\sqrt2,D_Q=2\), triangle side \(L=\sqrt{8/\sqrt3}\). A small \(60^\circ\) sector at each exclusive source vertex belongs to that physical label. In the target at most one apex can coincide with a given square corner: two full \(60^\circ\) sectors in the \(90^\circ\) corner overlap in open area. If one does, other *actual* closed masks must cover a missing adjacent sector and hence include the corner. Therefore the four square corners are covered by the true masks of slots whose own apices are different from the corner, and in particular by their infinite cones. A slot still counts at most two nonapex corners, and these must be adjacent. A zero-count slot has no positive-length tangent leg: its far exit on the supporting side would be a counted corner. Thus the two zero charts of the previous paper remain exhaustive. Other slots may have a positive tangent leg, including at a square vertex.

As in [Round 36 §2](../round-36/pentagon.md), the forward arc uses the two *far* exits, omitting an extension along a supporting leg back toward the apex, if present. Upper supporting extension is possible only at tilt \(t=-(75^\circ-\phi)\) and upper wing fraction \(p=0\), where \(\phi=0\) for a singleton and \(45^\circ\) for a pair. Indeed the upper boundary ray then points along the next side back toward its counted far corner: the ray's direction is \(\phi-45^\circ\), \(30^\circ\) above the axis. Its available coverage is the reach \(\ell_+/\lambda\) in facet units. Lower extension requires the opposite extremal tilt and \(q=0\), with coverage \(\ell_-/\lambda\). Non-tangent upper and lower coverages are \(p,q\).

For each facet use upper estimates \(l,r\) for the union of its initial and final intervals. For each permissible upper tangent donor take the maximum of its ordinary fraction and its reach upper estimate divided by a lower bound on \(\lambda\). Take the maximum over all eligible donors. Use the reflected rule on the right. Only lower-bound an ordinary donor variable if it is unique on that end and *no* tangent alternative exists there. The test \(l+r\ge1\) or, in the middle-arc case, \((l+q_0\ge1 \ \&\ r+p_0\ge1)\), is otherwise unchanged. The true extremal tilt parameter lies within four integer units of the enclosed endpoint, and \(14142134/10^7<\sqrt2\). The flags are deliberately inclusive. No branch of zero width is discarded.

## 2. Two extra sound tests for genuine cores

Use the full [six physical source arms](triangle_square_physical_source_arms.md). If \(b_{ji}\) is the upper bound on the *geometric* reach from \(v_j\) toward \(v_i\), the physical material \(A_i\) contains a prefix of the edge out of \(v_i\) toward \(v_j\) of length at least \(\max(0,L-\min(2,b_{ji}))\). Use an upper affine enclosure for \(b_{ji}\), a lower value of \(L\), and subtract another 32 grid units before constructing a guaranteed body segment. Being owned means membership in the closed physical core; exclusivity is not assumed on the prefix.

* **Oriented crossing.** For distinct transported owned body segments, if their endpoints are strictly on opposite sides of each other's supporting lines, the intersection lies in the relative interior of both. By [the inaccessible-tail theorem](crossing_support_arms_inaccessible_tails.md), in the direction away from its tip, each segment must *enter* the inward supporting half-plane of the other. A crossing that exits one of the two half-planes is impossible. In the source frame of the other label the inward margin for the side between \(v_j,v_k\) is exactly \(R/2+E_{3-j-k}\cdot x\) (indices \(0,1,2\)). The test requires strict opposite signs, with tolerance \(e_i+e_j+2\,\mathrm{pad}\) at each end; it never rules out touching or an indeterminate near-parallel case. Both physical endpoint images are in the square, so the scalar errors \(e_i,e_j\) apply to the two-step composition, including when an inverse lands outside the source.
* **Forced different label at an owned point.** If \(x\in A_i\), its image \(f_i x\) cannot lie in an open region of the target on which the matching must use a different label. The checker takes five equally spaced points on each guaranteed body segment and uses the strict recursive local demand rule from [Round 36](../round-36/pentagon.md), skipping the known label \(i\). If a conflicting label is forced there, the same finite strict inequalities hold throughout a neighborhood of \(f_i x\). As \(f_i x\) is in the closure of the open \(i\)-material, this neighborhood contains generic open \(i\)-points avoiding all finitely many pulled-back frontiers, a contradiction. This justifies applying the certificate at a possibly shared, even wild, closed-arm point; it does not assume the arm's one-dimensional area or its exclusivity.

The verifier also permits a single miss using the outward support normal's directional error instead of only a scalar error. At a fixed source root the forward first variation uses the nominal forward image in the angular term; at a fixed target root the inverse first variation uses the root itself. The Taylor bounds in the previous proof apply on the whole input host to this unconditional one-step directional test. The square coordinate, reach and Hall integer tolerances are those already recorded. The new unit arm direction \((E_j-E_i)/\sqrt3\) has less than eight grid units error, each nominal bodypoint has less than 40 units location error, much smaller than the extra numerical pad 8500 per composition. Signs are tested only at positive clearance.

## 3. Reproduction and scope

Use [check_square_closed_apices.cpp](check_square_closed_apices.cpp) (fixed **077966d721500b96a007e735a8cf4e0d8cefdcfc**). Compile without any optional macros and use these commands. Each sign uses one process to avoid any dependence on partition ordering.

~~~sh
g++ -std=c++17 -O3 check_square_closed_apices.cpp -o closed4
for chart in '0 8 10' '0 9 11'; do
  for s in 0 1 2 3 4 5 6 7; do ./closed4 "$s" 0 1 20000000 $chart; done
done
~~~

The output columns are as in the [open-apex paper](square_open_apex_incidence_and_zero_corner.md); the optional partition level is now 7, before probes. Observed output sorted by chart and sign:

~~~
0 0 1 20000000 0 8 10 128 128 2404673 639307 9095 553935 0 59
1 0 1 20000000 0 8 10 128 128 5290715 1355616 67938 1221804 0 61
2 0 1 20000000 0 8 10 128 128 647407 224187 876 98641 0 53
3 0 1 20000000 0 8 10 128 128 959703 309224 12631 157997 0 63
4 0 1 20000000 0 8 10 128 128 964281 315918 17702 148521 0 62
5 0 1 20000000 0 8 10 128 128 747607 259907 1115 112782 0 52
6 0 1 20000000 0 8 10 128 128 4158105 1110755 101378 866920 0 60
7 0 1 20000000 0 8 10 128 128 2524445 674208 18169 569846 0 59
0 0 1 20000000 0 9 11 128 128 17324897 3308583 125015 5228851 0 58
1 0 1 20000000 0 9 11 128 128 19367475 3513848 314760 5855130 0 62
2 0 1 20000000 0 9 11 128 128 8934543 1765347 19139 2682786 0 57
3 0 1 20000000 0 9 11 128 128 13735863 2029379 4047 4834506 0 56
4 0 1 20000000 0 9 11 128 128 11637227 2367286 12833 3438495 0 57
5 0 1 20000000 0 9 11 128 128 13831267 2089197 4247 4822190 0 56
6 0 1 20000000 0 9 11 128 128 6072187 1204336 7650 1824108 0 55
7 0 1 20000000 0 9 11 128 128 7996733 1617619 13073 2367675 0 54
~~~

The 16 complete binary trees contain **116,597,128** nodes, with **22,784,717** geometric rejects, **729,668** single misses, **34,784,187** other strict local/physical rejects, and **zero** unresolved leaves. The maximum depth is 63. All eight independent flip combinations were run in both charts. These eliminate every zero-**infinite-cone** slot. They do not eliminate the other five square charts or prove the full theorem. The possible loss of one counted corner through the finite opposite triangle side must not be ignored.
