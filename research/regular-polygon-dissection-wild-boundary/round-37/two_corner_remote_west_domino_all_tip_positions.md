# Two-corner remote and lower west domino: even the aligned tangent escape is impossible

This strengthens the [two-half-edge proof](three_interior_triangle_tips_force_no_actual_remote.md), without introducing any new numerical search. Suppose the actual square corner lists are \(O=(0,0):Z,\ C=(0,1):Z,\ c=(1,0):i,\ F=(1,1):i,W\), where \(i\) is the unique actual remote of the equilateral-triangle/square problem, \(Z\) is the lower and \(W\) the upper nonremote (in the forward-\(i\) chart). Assume the remote apex is strictly inside \(Q\). **These lists are impossible, with no assumption on where the nonremote tips land.** In particular the ordinary nonremote tangent on the horizontal half-wing cannot evade the previous result. This is not an exclusion of other actual corner lists or the general triangle-square problem.

We reuse the notation of [the interior-tip result](interior_tips_single_remote_requires_west_and_far.md). The real source triangle is
\[
 V=(0,h),\quad W=(-r,0),\quad Z=(r,0),\qquad h=3^{1/4},\quad r=1/h.
\]
Since the far corner \(F\) is an opposite contact and the unique baseline point of the inverse remote square is \(p=G_iF=(p_x,0)\),
\[
 D_i=p+[0,1]a+[0,1]a^\perp,\qquad
 a=(\cos\phi,\sin\phi),\quad a^\perp=(-\sin\phi,\cos\phi).
\]
The actual common baseline switch is \(p\in A_Z\cap A_W\cap A_i\). The remote apex \(Y=(x,y)\) is interior, \(25^\circ<\phi<30^\circ\) by [the adjacent cap theorem](single_remote_bad_continuum_and_corner_transfer.md), and \(\delta=30^\circ-\phi>0\).

By [the double half-hole](three_interior_triangle_tips_force_no_actual_remote.md#2-two-geometric-holes-and-one-actual-hook), both the top and bottom half-units next to the west side miss the full \(f_iS\). The putative exclusive trace of \(W\) cannot enter both. Thus \(Z\) physically owns a horizontal half-unit at one west corner, in addition to the whole west unit. This part never requires either nonremote tip to be interior. The west endpoints \(O,C\) are exclusive for \(Z\). Neither is its own apex: the transported tip aperture of \(60^\circ\) cannot fill the full local square aperture of \(90^\circ\) at an exclusive corner. Hence **both inverse west endpoints are actually in \(A_i\)** by the [pointwise foreign-corner gate](single_far_corner_excluded.md).

If the supporting line of the inverse horizontal half-wing is not a true source supporting line, the relative interior of the wing is in \(\operatorname{int}S\), and belongs to the source frontier of \(Z\), hence to \(A_i\). Taking closure puts its other endpoint in \(S\cap D_i\). The two inverse west endpoints already lie in that intersection, producing the forbidden [absolute half-unit hook](remote_zero_corner_forces_true_tangency.md). If the line is a true support it cannot be opposite \(Z\), which is nonremote. It must be one of the two incident source-side lines at \(Z\), so \(f_Z Z\) is on that same horizontal square side. It cannot be a corner since its only actual corner labels \(O,C\) are exclusive foreign marks. Denote its abscissa by \(b\), \(0<b<1\). Because it owns the west endpoint on the side, the true triangle ray along that side points west (its cone has aperture \(60^\circ\)); no general forward-corner theorem is needed.

## First alignment: the true \(ZW\) baseline

The inverse of the western endpoint on the tangent side is a foreign mark in \(D_i\) on the true baseline. It must equal \(p\), so its distance from \(Z\) is \(b\le1\). This is impossible:
\[
  -p_x\sin\phi=e=h\cos\phi+x-1\ \ge h\sqrt3/2-1,\qquad
  r-p_x\ \ge r+h\sqrt3-2 =4r-2>1 .
\]
Here \(h\sqrt3=3r\), and \(r>3/4\) follows by fourth powers from \(3(3/4)^4<1\). The bound \(\sin\phi\le1/2\) is used with a positive numerator. More generally, for a two-corner remote with this far contact, a lower nonremote holding any foreign forward square corner cannot reach it on a tangent image of the true \(ZW\) side.

## Second alignment: the true \(ZV\) sloping side

In the fixed source coordinates, the positive target horizontal direction pulls back to \(u=(1/2,-\sqrt3/2)\), because its negative points from \(Z\) towards \(V\). The inward target perpendicular points along \(n=(-\sqrt3/2,-1/2)\), the source normal into \(S\) at the true side \(ZV\). Indeed the western endpoint on the tangent side is in the relative interior of \(ZV\) (its distance \(b<1<2r\) from \(Z\)); the other west endpoint lies in \(S\), so the inward sign cannot be reversed. This argument also covers the mirror choice of all the original isometries and either the upper or the lower square tangent.

The two actual inverse west corners are
\[
                    P_0=Z-bu,\qquad P_1=P_0+n .
\]
Since \(P_1\in S\), its ordinate gives \(b\ge1/\sqrt3\). The common switch \(p\in D_Z=P_0+[0,1]u+[0,1]n\) gives
\[
 n\cdot(p-P_0)=\tfrac{\sqrt3}{2}(r-p_x)\le1.
\]
But the same genuine foreign \(P_1\) belongs to \(D_i\), hence \(a\cdot(P_1-p)\ge0\). Rewriting this exactly yields the reverse inequality
\[
 \cos\phi(r-p_x)
 \ \ge\ \cos\delta+b\sin\delta
 \ \ge\ \cos\delta+\sin\delta/\sqrt3
 \ =\ (2/\sqrt3)\cos\phi .
\]
Every inequality is thus an equality. Since \(\delta>0\), \(b=1/\sqrt3,\ r-p_x=2/\sqrt3\), and direct substitution gives \(P_1=p\) on the baseline. The corresponding west square corner is exclusive to \(Z\), so it owns a short true horizontal ray from that corner to the east: the other two closed materials have positive distance there. Its inverse ray has direction \(u=(1/2,-\sqrt3/2)\), immediately leaving the true source triangle below its baseline. This contradicts \(A_Z\subset S\).

Both possibilities for a true tangent return fail. The obstruction uses joint possession of the two west endpoints, their actual exclusivity, and the **same** common baseline point; these properties must be checked for any application with a different incidence table.