# A sole adjacent remote square corner has at most one foreign owner

Consider an equilateral-triangle–square three-core witness with a unique remote \(i\), whose own apex is not a square vertex. Suppose its only actual square vertex \(c\) is adjacent to its near apex tile. **No second material can own \(c\) as a foreign vertex.** Here foreign means different from that material’s own apex. In particular when no true tip lands at a square vertex, this sole corner of \(i\) must be exclusive. The [far alternative](single_far_corner_excluded.md) is already excluded even if another apex lands on a square vertex. This is not an exclusion of an exclusive adjacent corner, or of all one-remote witnesses.

## 1. Alignment from two foreign owners

Suppose \(c\) has two foreign owners including \(i\). As in [the four-mark count](distinct_bad_dominants_and_single_far_corner.md), all four true square vertices require a foreign owner, and no label contains two opposite corners. The number of foreign incidences is at least five and at most \(1+2+2\). Equality forces two disjoint pairs of adjacent foreign corners for the other two labels: the only repeated foreign mark is \(c\), which \(i\) and just one other label hold. Those two pairs are therefore opposing dominoes. Neither nonremote can also own a distinct apex corner: three actual corners would include an opposite pair. Thus the two domino owners are relatively exclusive of one another at the ends of each intervening gap, even if one end also belongs to \(i\). The exclusive rim arc of \(i\) misses all corners.

By the [pointwise foreign-corner gate](single_far_corner_excluded.md), the four inverse marked endpoints are in the **actual** \(A_i\). The two geometric bars are consequently contained in the **convex** \(S\cap D_i\), where \(D_i=f_i^{-1}Q\). No ownership of the two entire bars has been claimed. At least one of the two gap sides has no exclusive \(i\) point. Its actual one-switch decomposition, the geometric [half-unit hook](remote_zero_corner_forces_true_tangency.md), and the [reverse-alignment test](remote_zero_corner_tangent_direction.md) apply exactly as in the far-corner proof **up to identification of the donor's source ray**, with no need for a singleton contact of \(D_i\) with the source baseline. In detail, the gap has a donor of a closed wing of length at least \(1/2\). If its inverse were not on a true source side, the donor's inverse long wing would share \(i\) by the interior-seam rule, contradicting the hook. The other donor cannot also be tangent there, because the two true near-tip collars would give an inversion between the opposite relative-only endpoints. Thus this other donor has the complete short remainder, whose inverse lies in \(D_i\). The reverse-alignment test uses the two bars, this short remainder, both source apexes and a source triple switch on the baseline. It forces the tangent to point from one nonremote apex to the other.

Normalize the long donor to the bottom side of the target square and the aligned gap to its left. Put \(V=(0,h), J=(-r,0), N=(r,0)\), \(h=3^{1/4}\), \(r=1/h\), with \(J\) the aligned donor's tip. Its square apex is \((0,t)\) with \(1/\sqrt3\le t<1\); its bottom marks pull back to \(p=(w,0),p+(0,1)\), \(w=t-r\). We have \(p\in A_i\cap A_J\). All baseline points immediately to the right of \(p\) leave the closed donor square. The [source rim cover](triangle_square_physical_source_arms.md) gives the whole baseline as \(A_J\cup A_N\), so \(p\in A_N\) by closure. In particular \(p\in D_N\). **No uniqueness of the baseline point of \(D_i\) is used.**

## 2. The two choices of adjacent corner

Let \(P\) be the inverse top-left corner for \(N\), \(u\) its inverse unit rightward direction, and \(n\) either unit perpendicular giving its inverse downward direction. Write \(D_N=P+[0,1]u+[0,1]n\). The necessary conditions just obtained are
\[
 V,p,p+(0,1),P,P+u,P+(1-t)n\in D_i,\qquad
 p,p+(0,1),P,P+u,P+(1-t)n\in S,\qquad p,N\in D_N.             \tag{1}
\]
Choose axes \(a=(\cos\theta,\sin\theta)\), \(b=(-\sin\theta,\cos\theta)\) of \(D_i\), \(0\le\theta\le\pi/2\). Introduce two **free** lower projection coordinates \(d,e\), so \(D_i=da+eb+[0,1]a+[0,1]b\). The bottom corner of this inverse square is the far tile and the top corner is the near tile. Indeed, from an actual baseline hit to \(V\) the vertical coordinate increases by \(h>1\). The projections of this displacement on \(a,b\) must both be positive: if one were nonpositive the vertical displacement would be at most one because the other is at most one and both axis ordinates are nonnegative. The absolute projections both exceed \(\sqrt{h^2-1}>.85\), since the distance is at least \(h\) and each projection is at most one. This identifies the two tiles unambiguously. The adjacent square corner actually belongs to \(A_i\); hence one of
\[
                (d+1)a+eb\in S,\qquad da+(e+1)b\in S              \tag{2}
\]
must hold. We do not use quantitative colored caps at this corner, a sector-radius estimate or bad-orbit cuts.

The [fixed checker 7c212294](https://github.com/tara-sooo/math/blob/7c2122940e0ac8606587e7cf1d813e399c76f26a/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_adjacent_opposing_dominoes.py), importing [the fixed Bernstein routines 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py), disproves the feasibility of (1)–(2). For fixed directions there are only five affine unknowns \(w,P_x,P_y,d,e\). The first and second lie in \([-13,13]/16\), the third in \([0,22]/16\), and \(|d|,|e|<3\) since \(V\in D_i\) and \(|V|<2\). Each free angular chart uses a rational half-angle variable on \([0,1]\). All inequalities have bidegree at most \((2,2)\) after clearing positive denominators. The sampler weakens \(t\ge1/\sqrt3\) to \(t\ge.577\). The floors of \(h,r,\sqrt3\) at \(F=2^{18}\) use the [standard \(40/F\) row margin](single_remote_must_hold_square_corner.md): for (1) only the single moving scalar \(t=w+r\) incurs an error below \(1/F\), and in (2) the true candidate vertex belongs to \(S\), so its coordinate norm is less than two. All angle matrices and the free translation variables are exact. The same lower Bernstein coefficients, directed subdivision rounding, and nonnegative bounded **integer** Farkas certificates apply, with absolute affine variable bounds \((1,1,2,3,3)\). Numerical LP only proposes the integer multipliers.

Visited nodes for the four quadrants \(q\) of \(u\), the perpendicular sign and the choice of (2):
~~~
                        q0    q1    q2    q3
negative perpendicular, a   391   117    39    97
negative perpendicular, b   353   157    55   105
positive perpendicular, a    43    91   481   147
positive perpendicular, b    53   101   327   155
~~~
All 16 closed charts are discharged; 2,712 nodes, 1,364 certified leaves, maximum combined depth 13. The script verifies every full binary tree and fails closed at the stated depth limit.

If instead the corner is shared **only with a true apex of a second label** or is entirely **exclusive**, the five-foreign-mark count does not follow. These are not asserted to be covered by this argument.