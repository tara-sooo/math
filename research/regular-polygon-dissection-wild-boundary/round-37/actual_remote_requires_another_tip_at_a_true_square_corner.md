# A triangle core meeting its own opposite side requires another material at a true square corner

**Triangle–square theorem.** Suppose a three-core witness exists with a regular unit-area triangle and a unit square. If a closed triangle material meets its own opposite side, then a *different* material sends its true triangle tip to a **true square vertex**. In particular if no tip lands at a true square vertex, all three materials miss their own actual opposite sides. This does not preclude the zero-remote regime, or a single nonremote corner landing.

We use the [at-most-one tangent rim tip](triangle_square_at_most_one_rim_apex.md), [ordinary tips must own the forward corner](one_ordinary_tangent_forces_forward_corner.md), and [remote tips themselves land strictly inside](opposite_side_material_has_interior_square_tip.md). Assume a remote exists but no corner landing. The [all-interior theorem](three_interior_triangle_tips_force_no_actual_remote.md) leaves exactly one ordinary **nonremote** tangent tip, and the other two tips strictly inside. Since no tip is any square vertex, every actual corner is foreign, so the [adjacent cap incidence table](adjacent_remote_upper_cap_cannot_have_foreign_domino.md) is exact as a table of *all* actual owners. The remote cannot own zero corners, just the far one, two opposite ones, or its near corner; use the [pointwise gate and far proof](single_far_corner_excluded.md), [zero-corner proof](single_remote_must_hold_square_corner.md), and positive incident-ray directions in the following chart. Thus normalize it to own \(c=(1,0)\) and possibly \(F=(1,1)\); let \(O=(0,0)\), \(C=(0,1)\) and name \(Z,W\) the lower/upper true tips in its forward triangle. The two western-domino possibilities for \(Z\) are impossible: for a sole \(c\) use [the western domino forces the remote itself tangent](remote_lower_west_domino_forces_horizontal_remote_wing.md); for \(c,F\) use [the two-true-ray endpoint exclusion](two_corner_remote_west_domino_all_tip_positions.md), which does not require the other tips to be interior.

It remains to exclude the top domino \(Z:C,F,\ W:O,\ i:c\) (and possibly \(i:F\)). The sole and additional-far cases are checked with **different** systems. A shared far endpoint is not declared good or exclusive.

## 1. Top domino with one tangent exception

Use the [fixed top-domino chart](interior_tips_single_remote_requires_west_and_far.md) and its notation:
\[
  V=(0,h),\quad W=(-r,0),\quad Z=(r,0),\qquad h=3^{1/4},\ r=1/h,
\]
\[
 G_i(q)=I(1-q_y,1-q_x),\quad
 I(l,m)=(d+l)a+(e+m)Ja,\quad a=(\cos\phi,\sin\phi).
\]
Write
\[
 G_Z(q)=P+q_xu+(1-q_y)n,\quad n=\sigma_Z Ju,\qquad
 G_W(q)=B+q_xv+q_yk,\quad k=\sigma_W Jv.
\]
The non-tangent partner is now tested at **both** determinants. In particular no attempt to use the earlier all-interior reflected-lower deduction is necessary in this verifier.

The old physical top, both west wings about a common switch \(t\), bottom prefix to \(s\), and east terminal from \(z\) all remain actual. Their proofs use real corner anchors and the geometry of the remote, not that both nonremotes have interior tips. This includes the full top at a shared \(F\), by the clearance crosscut from a hypothetical missing-\(Z\) point to its color's \(O\) or \(c\) anchor. Unlike the all-interior system, a **single** supporting line of the tangent material can now pull back to a true source supporting line. Only the target edge containing its tangent apex can do so: for an actual positive-length segment the nonremote cannot meet its opposite true side, and an incident true support would contain its source tip. Thus on the tangent edge itself *only true-source-host membership* of the far wing end is imposed, not membership in \(D_i\). The two foreign marks \(P,G_Z F\) and the foreign mark \(B\) still have the true pointwise gate even when they belong to a tangent side.

The tangent material owns its forward true square corner. Consequently \(W\), if tangent, must point to \(O\) on either the west or the bottom. If \(Z\) is tangent, its forward corner is \(C\) or \(F\); on the entire top it holds both ends, so it cannot have its ordinary tip on the top itself (the \(60^\circ\) cone on a support line cannot contain points on opposite sides of its own tip). Thus its tangent is on the west toward \(C\) or the east toward \(F\). In particular the inverse full top bar is always an actual shared \(Z,i\) bar on this chart.

There is no possible tangent of \(Z\) along the true horizontal baseline \(ZW\). Indeed for *every* \((q,0)\in D_i\) the inequality
\[
    -q\sin\phi\ge e=h\cos\phi+x-1\ge h\sqrt3/2-1>0
\]
holds, where \(x\) is the strictly interior remote apex abscissa and \(\phi\le30^\circ\). Hence the distance from \(Z\) to any such point is at least \(r+h\sqrt3-2=4r-2>1\). The inverse forward foreign corner, which the pointwise gate puts in \(D_i\), cannot lie this far along a single unit square side. This argument does not require \(F\) to belong to the remote. It leaves only the \(ZV\) alignment for either possible \(Z\) tangent.

The six remaining orientations of the tangent slot are shown below; the free slot independently occupies all four quadrants and either determinant. The angle shown is that of \(u\) for \(Z\) or \(v\) for \(W\), measured in the fixed source.
~~~
  mode   tangent edge/forward mark   source incident ray      fixed axis     sign
  Zwv           west -> C                    ZV                  210°          +
  Zev           east -> F                    ZV                   30°          -
  Wwv           west -> O                    WV                  330°          -
  Wwb           west -> O                    WZ                   90°          +
  Wbv         bottom -> O                    WV                  240°          +
  Wbb         bottom -> O                    WZ                  180°          -
~~~
For instance in the first two rows the inverse upward direction is the unit vector \((-1/2,\sqrt3/2)\) from \(Z\) toward \(V\); the inward normal from that true side is \((-\sqrt3/2,-1/2)\). This is \(u\) on the west and \(-u\) on the east. For \(W\) the ray is \((1/2,\sqrt3/2)\) or \((1,0)\); its inward perpendicular is \((\sqrt3/2,-1/2)\) or \((0,1)\), respectively. The tangent's unique square-edge equation at its tip is imposed as two weak inequalities.

## 2. The physical trailing arm

Let \(v\) be the ordinary tangent tip's true source vertex, \(v_*\) the other vertex of its aligned true side, and \(K_0\) the inverse of its actual forward square corner. Along that source side, \(K_0\) is the corner beyond which points are *outside* this material's inverse square. The distance from \(v\) to \(K_0\) is at most one and the true triangle side is longer. The [two end labels cover the whole true side](triangle_square_physical_source_arms.md). Hence the entire closed continuation
\[
                         [K_0,v_*]\subset A_*
\]
is **really** in the endpoint material \(*\), using closure at \(K_0\). There is no assumption that the original and next pieces have disjoint closed frontiers; no boundary-area hypothesis enters. In the four sloped trace cases \(*=i,\ v_*=V\); in the two \(WZ\) cases \(*=Z,\ v_*=Z\). In particular \(K_0\in D_*\). The known alignment also puts \(K_0\) on that named true source supporting line.

For each open forced cap of a *different* nonremote material \(m\), the segment \(G_m f_*[K_0,v_*]\) must miss the cap interior. It is enough to test the same five separating axes as for the old three physical bar returns. The line of the segment before transfer is now the *known true side* \(vv_*\); hence one evaluates its two endpoint caps with \(G_m f_*\), or tests the three cap vertices against either side of the true line after \(G_*f_m\). If \(m=*\) no disjointness condition is asserted.

## 3. Which of the old guards still apply?

All rows are generated explicitly in [the standalone checker, fixed 7827f03e](https://github.com/tara-sooo/math/blob/7827f03e7bab547b755cb31e80eca53be08eb292/research/regular-polygon-dissection-wild-boundary/round-37/check_one_nonremote_ordinary_top_domino.py). Compare [the preceding all-interior certificate](interior_tips_single_remote_requires_west_and_far.md) for the three-parameter integer argument.
* If \(Z\) is tangent on west/east, respectively, omit \(D_i\)-membership of \(G_Z(0,t)\) / \(G_Z(1,z)\), retaining true host membership. If \(W\) is tangent on west/bottom, omit \(D_i\)-membership of \(G_W(0,t)\) / \(G_W(s,0)\) and **also** omit the cap-return test of that full \(W\) arm as if it were in \(i\). Other true square-rim portions return to \(A_i\); the full \(Z\) top never aligns, as shown above.
* Remove \(t>1/2\) in the \(Z\)-west case, since that half-hook may be the tangent one. In all other rows the long corner wing of \(Z\) on *west* is nonaligned and would contradict the absolute half-hook. Remove the upper \(t<.9\) bound in both \(W\)-tangent cases, since the earlier two-upper-wings test might then be inapplicable. In the \(Z\)-tangent cases \(W\) is strictly interior and that test is valid.
* The two proper crossing exclusions concern **actual support segments**, not sharedness with \(i\) on their whole lengths. They still hold in the sole mode (both top endpoints are good). In far mode both are deleted. The test \(z=1,\ G_i F\in D_W\) is retained only in that mode.
* For the actual full \(Z\) top bar the three quarter-point ball-free seam returns remain available: its \(f_i\) image cannot itself equal a true target side (see the earlier length-one argument). The disjoint forced cap images, true tip rays, source and target solid samples, and all other endpoint/gate assertions are unchanged. No checked point is assumed to be in \(A_i\) just because it is inside \(D_i\).

## 4. Exact replay

The same 13 affine coordinates, tridegree \((4,4,2)\) after positive-denominator clearing, floor allowances, true-coordinate absolute bounds and fail-closed integer Farkas/Bernstein arithmetic as in the preceding certificate apply. The added maps \(G_m f_*K_0,G_m f_*v_*\) and the cap-vertex tests \(G_* f_m\) have only one forward and inverse rotation beyond their original source point. Raw source half-plane evaluations retain the \(64/2^{18}\) conservative radical allowance. Every angular matrix is handled by a full positive-denominator rational polynomial, even for the nominal fixed tangency: its exact phase is enclosed by one complete dyadic cell of width \(1/4096\). The local tangent parameters are \(0,\ 2-\sqrt3,\ 1/\sqrt3\), lying respectively in the closed cells of index \(0,1097,2364\); the code computes these indices with integer square roots. The summed interpolation-error bound counts all twelve initial coordinate splits on this fixed axis, all five on the remote, and every additional split of the remaining free coordinates. Two initial remote subintervals are checked per root. Each closed angular cell and all disjunctive alternatives must pass the exact integer criterion; a depth cap with any open case raises an error.

~~~
python check_one_nonremote_ordinary_top_domino.py --jobs=3
python check_one_nonremote_ordinary_top_domino.py --far --jobs=3
~~~

| incidence | orientation roots | visited nodes | certified leaves | maximum summed depth | unresolved |
|---|---:|---:|---:|---:|---:|
| sole adjacent | 48 | 1148 | 622 | 24 | 0 |
| adjacent and far | 48 | 916 | 506 | 23 | 0 |

Both fixed source runs exited 0. This completes the ordinary nonremote tangent exclusion under no true corner landing, not a complete proof for \((3,4)\).