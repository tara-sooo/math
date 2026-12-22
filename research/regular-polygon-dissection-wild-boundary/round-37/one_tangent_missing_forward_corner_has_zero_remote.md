# One ordinary square tangency: missing the forward corner forces zero opposite contacts

**Theorem.** Consider an actual unrestricted, regularized three-core triangle–square dissection. Suppose one triangle tip has its image \(Y=(a,0)\), \(0<a<1\), tangent along the positive horizontal direction in the unit square, and its material \(I\) does **not actually contain** the square vertex \(B=(1,0)\). Then **none** of the three materials meets its opposite true source triangle side. In particular, if any material meets its opposite side and there is any ordinary square-side apex landing, the landing material must physically contain its *forward* square corner (and consequently the whole horizontal true source-side prefix from its landing to that corner).

This is not an exclusion of all one-tangent poses, of all zero-opposite-contact poses, or of all triangle–square dissections. Missing \(B\) means \(B\notin A'_I\), not that \(B\) is not exclusive. In fact \(B\) is always in the enclosing triangle mask of the tangent material. Arbitrary reflections and irregular closed frontiers are allowed; no statements here are made about arbitrary fractional allocations.

## 1. A known switch, two opposite bars, and an open-exclusive west side

Name the square \(A=(0,0),B=(1,0),C=(1,1),D=(0,1)\) in counterclockwise order. Every triangle tip is exclusive in the source, and its material therefore has the exact triangle sector in a neighborhood there. On the target the positive bottom rim immediately after \(Y\) is exclusively \(I\); the bottom immediately preceding it is not even in its target triangle mask. The [directed beginning lemma](two_tangent_rim_order_and_contact.md) spells out why closure of the nonempty material interiors suffices. By the [at-most-one rim-apex theorem](triangle_square_at_most_one_rim_apex.md), the other two tip images are in the open square.

All three labels have an [exclusive square-rim anchor](square_all_labels_exclusive_rim.md), so [cyclic selection](cyclic_three_arc_rim_selection.md) gives closed arcs for three distinct labels in order, sharing their switches. This is only a selection; other material contacts off or on the selected arcs are not being ruled out. Select an exclusive \(I\) anchor on the short bottom interval after \(Y\). Its selected arc must *start* at \(Y\) as we traverse counterclockwise: nearby positive bottom points are exclusive to \(I\), whereas points immediately before \(Y\) are absent from \(I\). Its end lies strictly between \(Y\) and \(B\), since \(B\) is absent. Neither an interior tip nor \(Y\) can see both opposite square corners within its \(60^\circ\) sector (the square is inside the disk on either diagonal; the diagonal subtends at least \(90^\circ\) at every other point). Thus the other two selected arcs hold **two corners each**, necessarily \(B,C\) for their successor label \(R\), and \(D,A\) for the remaining label \(W\). The west letter is \(W\), not the side length. No corner can be a shared switch between these two selected arcs, or their remaining three distinct corners could not all be assigned. Therefore, for some \(r\in(a,1)\) and \(s\in(0,1)\), the selected arcs are
\[
  I: [Y,(r,0)],\qquad
  R: (r,0)\longrightarrow B\longrightarrow C\longrightarrow(s,1),\qquad
  W: (s,1)\longrightarrow D\longrightarrow A\longrightarrow Y .
\]
All displayed segments are actual closed-material inclusions.

The cone for \(R\), from an interior apex to \(B,C\), points strictly right on *every* ray: the direction pointing horizontally right from its apex lies strictly between the directions to these two corners, themselves in its closed \(60^\circ\) cone. Analogously all \(W\)-rays point strictly left. In particular \(R\) misses the west side geometrically and \(W\) misses the east side. The \(I\) cone satisfies \(x\ge a+y/\sqrt3\) and misses the west side too. Hence the entire closed west side is pointwise exclusive to \(W\), including the two true corners. The east side belongs to \(R\), and \(B\) is exclusive to \(R\); \(C\) need not be exclusive. The pullbacks of these two unit sides cannot meet transversely in their relative interiors: at every interior west-bar point its true material has an intrinsic half-disk collar on the inward side, by target exclusivity. A true rival bar cannot cross into that locally open material. Alternatively use [crossing support arms](crossing_support_arms_inaccessible_tails.md).

For orientation, if the tangent label *does* contain \(B\), its inverse is on exactly the true source ray tangent to the bottom; [the physical prefix theorem](triangle_square_physical_source_arms.md) then gives \([Y,B]\subset A'_I\). If \(B\) is merely shared, this determines no exclusive endpoint for the rival material.

## 2. The west and tangent labels cannot be remote

Write \(H=3^{1/4}\) for the source altitude, \(n_j\) for the inward unit tip axis in the target, \(W_j=f_j S\) for the enclosing triangle, and \(M_j=\max_{z\in Q}(z-y_j)\cdot n_j\). An actual opposite-side hit (abbreviated *remote*) requires \(M_j\ge H\) and is [intrinsically bad for its own label](triangle_square_physical_source_arms.md), also after transfer. Every actual remote is the [unique remote](triangle_square_at_most_one_opposite_contact.md).

The maximum for the west label is at \(A\) or \(D\). Both are actual points of its material, so \(M_W\le H\). Equality at either would itself give an actual opposite contact there (the actual corner is in the finite triangle, not just the infinite axial supporting line). This is impossible at either *exclusive* square corner, where the material has the exact local polygonal germ. Thus \(M_W<H\): its entire inverse square misses even the opposite supporting line.

For the tangent label \(n_I=(\sqrt3/2,1/2)\); its square maximum is uniquely at \(C\). Apart from \(B\), the only possible actual square corner is \(C\). By the [one-remote actual-corner theorem](single_remote_must_hold_square_corner.md), remoteness would force \(C\in A'_I\). Hence \(M_I=H\), forcing
\[
                     a=1-(2H-1)/\sqrt3 .
\]
The apex lies in the bottom-left near tile (this \(a\) is between 0 and 0.06), and \(C\) is its far corner. Its apex is not a square vertex. This is precisely a single remote owning just one actual square corner, the far one, excluded by [the sole-far-corner theorem, fixed 82a441b7](https://github.com/tara-sooo/math/blob/82a441b767d37e33a96d5b5ec8f9d4500af211a9/research/regular-polygon-dissection-wild-boundary/round-37/single_far_corner_excluded.md).

## 3. If the east label is remote, it and the tangent label have the same bad set

Suppose \(R\) is remote. The horizontal right direction lies strictly between its two corner directions. Its axis makes an angle in \((-30^\circ,30^\circ)\) with right horizontal (endpoints would exclude the lower or the upper corner since the apex is interior). Thus its maximum lies at \(B\) or \(C\); both are actual, and the maximum is \(H\). The horizontal axis cannot attain \(H>1\). The exclusive good \(B\) cannot realize equality. Therefore the maximum is attained uniquely at \(C\), the axis angle is some \(0<\theta<30^\circ\), and \(z=f_R^{-1}C\) lies on the true source side joining \(V_I,V_W\) opposite \(V_R\). It is intrinsically bad for \(R\). The second-bad-owner rule and the geometric absence of \(W\) at \(C\) put \(C\) also in the bad set of \(I\).

The tangent label's true square-rim trace contains \(Y,C\), but one boundary path joining them passes the missing \(B\) and the other passes the missing west side. Thus its rim trace splits. The source rim trace of \(R\) splits by its actual opposite contact. From [split-rim dominance](split_rim_dominates_bad_support.md) and [the different-dominants compact symmetry lemma](distinct_bad_dominants_and_single_far_corner.md), the two *actual* closed bad sets are equal for \(I,R\) on each tag. Their common target support \(K'\) is nondegenerate, is contained in \(Q\), and contains \(C\). The map
\[
                           g=f_I f_R^{-1}
\]
preserves \(K'\). A nonidentity direct symmetry is a finite rotation of order at most four: its \(C\)-orbit must fit in the \(90^\circ\) cone at \(C\) while containing \(C\); if \(C\) is the center, use any different point of \(K'\). This is the angle-bound lemma in the last cited paper, §1. A reverse symmetry must be an actual reflection: a nonzero glide-square translation cannot preserve a compact nonempty set.

The lower ray of the \(R\) cone has direction \(-\delta=\theta-30^\circ<0\). Its intersection \((t,0)\) with the bottom supporting line satisfies
\[
                           t>1/2.                                \tag{1}
\]
Here \(R\) has near tile \(A\), since \(y_R,C\) are in opposite corner tiles; \(B\) is its adjacent actual corner and \(C\) its far actual corner. This is exactly [the remote cap and area estimate, §§2–3, fixed 398a5ceb](https://github.com/tara-sooo/math/blob/398a5ceb81d0f0c26c3f0f4f080adf7683b1f9a3/research/regular-polygon-dissection-wild-boundary/round-37/single_remote_bad_continuum_and_corner_transfer.md). The strict \(\delta>0\) places the argument in the nonhorizontal branch of that estimate. In particular no bottom point with abscissa \(\le 1/2\) is even in \(W_R\). The same estimate yields \(\theta>25^\circ\), though below \(0<\theta<30^\circ\) is enough once (1) is known.

## 4. Both determinants of the relative symmetry are impossible

Normalize the equilateral source tips \(V_R,V_W,V_I\) as left base, right base, top. This can use either determinant for the source coordinate change and loses no poses. Their inward axes at \(V_R,V_I\) have arguments \(30^\circ,-90^\circ\). In the target the corresponding axes have arguments \(\theta,30^\circ\). Write \(\epsilon=\det Df_I\in\{+1,-1\}\) in these coordinates, and \(m=(\theta+30^\circ)/2\). Since \(Df_R^{-1}\) sends the target axis \(\theta\) to the source axis \(30^\circ\), the argument to which \(Dg\) sends \(\theta\) is \(30^\circ+\epsilon\,120^\circ\).

* If \(g\) is direct, its rotation angle is \(30^\circ-\theta+\epsilon\,120^\circ\) modulo \(360^\circ\). Since \(0<30^\circ-\theta<30^\circ\), neither possibility is a rotation of order \(1,2,3\) or \(4\), contrary to §3.
* If \(g\) reverses orientation, its mirror-axis direction is \(\gamma=m+\epsilon\,60^\circ\) modulo \(180^\circ\). Write \(C'=g(C)=f_I(z)\). As \(gK'=K'\), both \(C,C'\) are in \(K'\subset Q\), in particular \(C'\in A'_R\). Also \(z\) lies in the actual \(I\) (equality of the source bad sets already suffices) and on \([V_I,V_W]\); neither endpoint can belong to \(R\) because the source tips are exclusive. Thus \(C'\) lies on the **physical closed source-side prefix** going from \(Y\) toward \(f_I V_W\). The source direction \(V_I V_W\) is \(30^\circ\) counterclockwise from its own inward axis. Hence this target direction is \(30^\circ+\epsilon\,30^\circ\).

  If \(\epsilon=+1\), the mirror has positive slope (\(75^\circ<\gamma<90^\circ\)). Any nonzero normal to it has coordinates of opposite signs. Since \(C=(1,1)\), any other point of \(Q\) has displacement from \(C\) with both coordinates nonpositive. Therefore \(C'=C\). The physical \(I\)-prefix from \(Y\) to \(C\) has direction \(60^\circ\). It is a proper crosscut in the square seam, with distinct true rim endpoints and open part in the open square, contradicting [the unrestricted slit crosscut lemma, R16 §1](../round-16/slit_contact_dynamics.md). The whole segment is in the true frontier because it is transported from an incident true source side, not because of mask convexity.

  If \(\epsilon=-1\), this physical prefix is horizontal, so \(C'\) is on the bottom. The mirror axis has direction \(m-60^\circ\), and the line \(CC'\) has direction \(m+30^\circ\) modulo \(180^\circ\). Consequently its bottom intersection has abscissa
  \[
                    C'_x=1-\cot(m+30^\circ)
                       <1-1/\sqrt3<1/2.
  \]
  This contradicts \(C'\in A'_R\subset W_R\) by (1). This treats pure reflection rather than assuming it away as a generic exception.

The three remote labels have all been excluded under the stated forward-corner-missing hypothesis. The zero-remote case left by this theorem is an actual remaining case, not a contradiction.

**Related strict oblique stop.** Even without the missing-forward-corner assumption, the other true ray from \(Y\), of direction \(60^\circ\), cannot have a closed physical prefix reaching its first boundary hit in the square: it would itself be a forbidden proper seam crosscut. For \(a\le1-1/\sqrt3\) the endpoint is \((a+1/\sqrt3,1)\); otherwise it is \((1,\sqrt3(1-a))\). These are distinct from \(Y\), lying on the true source ray before its full length. Hence the opposite end material on that source side must cover a strictly longer arm than \(2/3^{1/4}-2\min(1/\sqrt3,1-a)\). This is a per-pose strict inequality, not a uniform margin across all poses.
