# A triangle--square witness has a strictly inactive opposite supporting line

**Scope.** Equal area, arbitrary compact pieces and arbitrary Euclidean motions including reflections. This is a theorem about an *actual three connected-core witness* after the established regularization. It does not exclude all triangle--square poses, nor assert the same result for a fractional assignment. All distances below are in units of the square side. This is a classical mathematical proof, not yet Lean.

Let \(S\) be the equilateral triangle of area one and \(Q=[0,1]^2\). Its side length and altitude are
\[
 L=2/3^{1/4},\qquad h=3^{1/4}.
\]
The three source regular-closed materials \(A_i=\overline{U_i}\) have connected nonempty disjoint interiors; the same holds for their respective images \(A_i'=f_i A_i\) in \(Q\). Write \(v_i\) for the source vertex held exclusively by label \(i\), \(y_i=f_i v_i\), and \(n_i\) for the unit target direction from \(y_i\) towards the midpoint of the opposite triangle side. Such a labeling exists: \(L>\operatorname{diam}Q=\sqrt2\), so no one core can contain two source vertices. At \(v_i\) the other two closed labels are absent, and the entire triangle sector in a neighborhood belongs to \(A_i\). Thus \(y_i\) is a good, locally polygonal point of its own material. Let \(W_i=f_i S\), the 60-degree cone at \(y_i\) truncated by \((w-y_i)\cdot n_i\le h\).

**Theorem.** At least one \(i\) satisfies the strict *square-mask* inequality
\[
         M_i=\max_{z\in Q}(z-y_i)\cdot n_i<h .
\]
In particular the **whole inverse square** \(f_i^{-1}Q\) is strictly on the apex side of, and a positive distance from, the infinite line supporting the opposite true triangle side \([v_j,v_k]\). In this slot the base cutoff in \(W_i\cap Q\) is redundant. Consequently the three *actual* opposite-side hits cannot all occur either, and at least one actual source pair \(A_j\cap A_k\) contains a point outside \(A_1\cap A_2\cap A_3\).

A sharper alternative proved below: if \(\|n_i\|_1\ge h\) for all three axes, then at least one **double actual corner owner** (as defined in §2) has \(M_i<h\). Otherwise an axis has \(\|n_i\|_1<h\), which immediately implies \(M_i<h\) because \(y_i\in Q\).

## 1. Two topological inputs, with their precise roles

* Round 37, [Triangle--square physical source arms, §§2--3](https://github.com/tara-sooo/math/blob/e5edbe92a9223ee5fadc1dac5027f825d8c2b5df/research/regular-polygon-dissection-wild-boundary/round-37/triangle_square_physical_source_arms.md). A source contact \(p\in A_i\cap[v_j,v_k]\) is **closed-bad for \(i\)**. In this specific three-core setting the existence of such an opposite-side contact is also equivalent to \(A_j\cap A_k=A_1\cap A_2\cap A_3\). No assertion about the area or local smoothness of the frontier is implicit in this input.
* The established WILD-LOCUS / bad-locus degree lemma: a closed-bad point for one material in a placement is bad for at least one other material there. Badness is intrinsic to each transported core and hence preserved by its rigid motion. A locally polygonal true apex of its own material is not bad.

The remainder is elementary square geometry and incidence counting. The distinction between \(W_i\cap Q\) and \(A'_i\) matters in §§2 and 4.

## 2. A collision of two double incidences

Call a square vertex **foreign for \(i\)** if it is not \(y_i\). Count genuine incidences \(z\in A'_i\) at foreign square vertices \(z\). Every square vertex has at least one such incidence. In fact if no apex lands on it this is just coverage. If one does land, its exact local sector has angle \(60^\circ<90^\circ\), so some other closed label also occurs. Two different apices cannot land there: two full 60-degree sectors in the square's 90-degree sector would have overlapping interiors.

Each \(i\) has at most two foreign incidences. Opposite square corners subtend angle at least 90 degrees at every other point of \(Q\) (the square is inside the circle with this diagonal as diameter), whereas \(W_i\) has aperture 60 degrees. Thus if there are two incidences for \(i\), their vertices are adjacent. Call such \(i\) *double*. To prove the sharper alternative by contradiction, assume that all three axes satisfy \(\|n_i\|_1\ge h\) and that *every double* has \(M_i\ge h\). For a nondouble label no actual opposite-side contact and no condition on its apex beyond \(y_i\in Q\) will be used.

For a double label, put its two foreign corners on the bottom edge using a symmetry. The apex lies above the edge, since both distinct bottom corners are foreign and cannot both lie in a cone based on the line segment between them. The downward vertical ray from the apex lies between the rays to the two corners, so the cone axis is within 30 degrees of that vertical. The maximum of \((z-y_i)\cdot n_i\) on \(Q\) is attained at a bottom corner (at both only if vertical). Both bottom corners are in \(A_i'\subset W_i\), so the maximum is at most \(h\); the assumed bound on this double makes it exactly \(h\). A vertical axis could not reach \(h>1\). Consequently the maximum is attained at a *unique* bottom corner \(c_i\), which the label actually owns. Its inverse image is on the actual opposite side: the positivity constraints for the 60-degree cone hold because this is an owned corner and the base inequality there is an equality. By §1 at least two labels are bad at \(c_i\). They are both foreign there because a label is good at its own apex.

Let \(t\) be the number of doubles and \(b\) the number of distinct \(c_i\)'s amongst them. There are at most \(3+t\) foreign incidences but at least \(4+b\). Thus \(t\ge b+1\). In particular two doubles have the **same** far corner \(c\). Their respective other incident corners need not be different. By a common symmetry take \(c=(0,0)\).

## 3. An improved forced radius at each triangle tip

Write \(\theta\in[0,45^\circ]\) for the acute angle from any one of the three axes to its nearest coordinate axis. Set \(a=\sin\theta,\ b=\cos\theta\) temporarily. By the hypothesis for this contradiction, the width of the square along this direction satisfies \(a+b\ge h\). Hence
\[
 a\ \ge\ \tfrac12\bigl(h-\sqrt{2-h^2}\bigr)>.399
\]
by \(h>1.316,\ h^2=\sqrt3>1.732\) and \(\sqrt{.268}<.518\).
Each of the two extreme rays at that tip makes angle \(\theta\pm30^\circ\) with the selected coordinate line, up to reflection. Its unit direction \(w\) has \(\|w\|_\infty>.8\): on the minus ray the cosine is at least \(\cos30^\circ>.8\); on the plus ray the sine alone is
\[
 \sin(\theta+30^\circ)
 =\tfrac12\{a+b+(\sqrt3-1)a\}>
 \tfrac12(1.316+.732\cdot .399)>.8 .
\]
For any \(j\ne i\), the image of \(v_i\) under \(f_j\) is \(y_j+Lw\) for one of these rays. Its distance to \(Q\) exceeds \(.8L-1\) since each square coordinate has width 1. Therefore all three true sectors at their own tips, cut down to the open radius
\[
 \rho=.8L-1>.215,
\]
are *forced* to the respective owners: neither other transformed feasibility mask can reach them. Here \(h<1.3161\), and \(1.6/1.3161-1>.215\) (or check the fourth powers directly). Points strictly inside an open sector are points of material interior. This entire radius estimate uses only the three axis widths. Actual incidences and the topological bad-contact inputs are needed only for §2.

## 4. One explicit point inside both forced target sectors

Consider either of the two double labels from §2. Swap the two square coordinates, if necessary, to put its other foreign corner at \((1,0)\); this will not change the common test point. Its axis is \(-(a,b)\) with \(a=\sin\theta,\ b=\cos\theta,\ 0<\theta\le30^\circ\). Its apex is \(y=(1-s,1-t)\), with
\[
 as+bt=\Delta=a+b-h,\qquad s,t\ge0 .
\]
The far corner \(c\) being unique gives \(a>0\); in fact \(a>.399\) as above. Also \(b\ge\sqrt3/2,\ \Delta\le(1+\sqrt3)/2-h<.051\). Hence \(0\le s,t<.051/.399<.15\). Put \(\ell=3/20\) and
\[
                   q=(1-\ell,1-\ell)=(.85,.85).
\]
The vector \(y-q=(\ell-s,\ell-t)\) has positive coordinates and \(|q-y|\le\ell\sqrt2<.213<\rho\).
Its angle from the positive vertical is strictly greater than \(\theta-30^\circ\), since \(\theta\le30^\circ\). To put it strictly below \(\theta+30^\circ\), it is enough to consider the worst allowable case \(s=0,\ t=\Delta/b\): as \(s\) increases along the constraint, the positive ratio \((\ell-s)/(\ell-t)\) decreases. It remains to check
\[
 \frac{\Delta}{b}<\ell\bigl(1-\cot(\theta+30^\circ)\bigr).
\]
With \(p=a/b\le1/\sqrt3\) and \(D(p)=p+1-h\sqrt{1+p^2}=\Delta/b\ge0\), this is \(F(p)>0\), where
\[
 F(p)=\ell[(\sqrt3+1)p-(\sqrt3-1)]-(\sqrt3 p+1)D(p).
\]
On the entire admissible interval from the given \(p\) to \(1/\sqrt3\), \(D\ge0\) since \(D'=1-ha\ge1-h/2>.341\). Therefore
\[
 F'\le .15(\sqrt3+1)-(\sqrt3p+1)(1-ha)
 <.411-(1+1.732\cdot .399)\cdot .341<0 .
\]
At \(p=1/\sqrt3\) the claimed inequality is just
\[
                  2h>(17\sqrt3+23)/20 ,
\]
which follows from \(h>1.316\) and \(\sqrt3<1.733\). Thus \(q\) is strictly inside each of the two forced transported 60-degree sectors. Its distance to the corresponding apex is less than both \(\rho\) and \(h\); it is strictly inside \(Q\). A small open neighborhood of \(q\) would belong to two distinct true material interiors, contrary to disjointness. This proves the theorem.

The numerical constants are strict rational inequalities (for instance \(1.316^4<3<1.3161^4\)). No enumeration, boundary-measure statement, orientation convention for the three motions, or putative connectedness of a fractional split was used.

**Remaining scope.** Cases with zero, one, or two actual opposite-side contacts are not all excluded by this theorem. If exactly two actual opposite-side contacts occur, the third label necessarily has the strict supporting-line clearance above. The theorem neither resolves all triangle--square witnesses nor asserts an obstruction for the weaker fractional-only problem.
