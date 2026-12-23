# A material that reaches its opposite triangle side sends its own tip into the open square

**Theorem (all actual rim landings).** Suppose an equal-area equilateral triangle and square have a realization by the three regularized connected-interior compact cores under arbitrary isometries. If a core meets the closed triangle side opposite to its own true triangle vertex, the image of that vertex is **strictly in the interior** of the square. Equivalently, a core whose own source vertex lands anywhere on the square rim is at positive distance from its opposite source side.

In conjunction with [at most one opposite-side contact](triangle_square_at_most_one_opposite_contact.md), a putative witness has zero such cores or a unique one with interior tip image. This does not say the other two tips are interior, rule out every ordinary tangent or corner landing, impose a uniform clearance, or solve the triangle–square pair. The single-color return is a fact about actual cores, not a deduction from fractional transport. No regularity of a core frontier is added.

## 1. Normalize the remaining ordinary tangent

The [rim-tip theorem](triangle_square_at_most_one_rim_apex.md) excludes nontangency and puts both other tip images in the open square; the [true-corner result](corner_tip_material_misses_its_opposite_side.md) supplies a separate six-variable replay at the true corner. Its numerical exclusion is **not needed as an additional hypothesis**: if \(a=0\), the stationary cone at \(A\) has opening 60° and cannot cover a square quadrant, so there is also a foreign owner at \(A\); \(C,D\) are outside the stationary source. The caps, foreign marks and all 256 seven-variable tests in §2 apply unchanged, including at the closed endpoint zero. At this corner the axis-aligned tangency used in the normalization follows from the rim-tip tangency theorem; either of its two incident axis choices is taken to the positive horizontal one by square symmetry. Suppose an opposite-side material, labelled 0, has an ordinary tangent landing. By target and source symmetries its motion is \(f_0(z)=z+(a,0)\), \(0<a<1\), and
\[
 Q=[0,1]^2,\quad A=(0,0),\ B=(1,0),\ C=(1,1),\ D=(0,1),\quad
 S=\operatorname{conv}\{O=(0,0),\,V=(L,0),\,W=(r,h)\},
 \quad h=3^{1/4},\ r=1/h=h/\sqrt3,\ L=2r .
\]
The other motions are \(f_1,f_2\) at \(V,W\), respectively. Thus the actual target of the zeroth piece \(A_0\) is \(f_0 A_0\); the two copies need **not** agree as sets of points in these chosen coordinates. The [ordinary prefix theorem](one_ordinary_tangent_forces_forward_corner.md) gives the whole closed square-side segment \([(a,0),B]\subset f_0A_0\). Since \(VW:\sqrt3 x+y=2h\) and \(f_0 A_0\subset Q\), the hypothesized opposite-side contact requires
\[
       0<a\le a_*:=1-\frac{2h-1}{\sqrt3}
          =0.0576788978\ldots .
\]
The [split lemma](single_remote_bad_continuum_and_corner_transfer.md) gives \(A_1\cap A_2\subset A_0\) in the source. Hence the two open caps \(C_1=\operatorname{int}S\cap\{x+a>1\}\) and \(C_2=\operatorname{int}S\cap\{y>1\}\) belong entirely to the material interiors of labels 1 and 2, by connectedness and their respective tips. They are disjoint for this range of \(a\).

For a nonstationary label \(l\in\{1,2\}\) holding a true square corner \(E\), the preimage \(f_l^{-1}E\) belongs to \(A_0\), so it lies in \(S\cap f_0^{-1}Q\). Otherwise the source split and compactness give a relative source neighborhood filled by \(l\). Its image can fit in a true square quadrant only if its preimage is a source vertex. That vertex would be the own tip of \(l\), whose image is in the open square. The same proof works where other labels hold the square corner as well.

## 2. Nonstationary far corner and the seven-variable certificate

For \(a<a_*\), both \(A\) and \(C\) are outside \(f_0S\); \(D\) is always outside \(f_0S\). If \(a=a_*\) but \(C\) has a nonstationary owner, use that owner in the same argument. A triangle of aperture \(60^\circ\) based at an interior square point cannot contain the diagonal endpoints \(A,C\), since the angle subtended there is at least \(90^\circ\). Thus \(A,C\) have different nonstationary owners. Choose either actual nonstationary owner at \(D\). There are four ordered assignments of these three marks; no assumption of exclusive ownership at \(D\) is used.

For an open cap its image is in the open target material. Pull every target point \(y\) back to the stationary chart using \(y-(a,0)\). The reentering set \(f_0^{-1}f_i C_i\cap\operatorname{int}S\) is convex, open, and disjoint from \(A_0\). It must therefore be contained in one and the same next nonstationary color. Continue as in [the open-cap return lemma](monochrome_cap_returns_and_area_budget.md). All the successive packets are disjoint in the target, by inverse cancellation to the disjoint roots or to an outside/inside target discrepancy. The initial chosen marks are in the stationary material, so their **forward stationary** images \(f_0 f_l^{-1}E\) must avoid both first open packets.

The [fixed standard C++17 program](https://github.com/tara-sooo/math/blob/54d6c120bd0ce995f700a2615bd4d63f47ab862c/research/regular-polygon-dissection-wild-boundary/round-37/check_ordinary_tangent_opposite_contact.cpp) is the seven-coordinate version of [the six-coordinate corner proof with its arithmetic bounds](corner_tip_material_misses_its_opposite_side.md). Each of the other two full isometries has the same independent quadrant/determinant/half-angle and the two coordinates of its tip in the entire square. There is one additional continuous variable \(a\in[0,57680/10^6]\), an outward enclosure of the required interval. The bound follows by squaring positive quantities, or from \(1.3160740<h<1.3160741\), \(1.7320508<\sqrt3<1.7320509\). Only the **necessity** of the caps and marks for a hypothetical realized pose with \(a\le a_*\) is used; slightly extraneous arithmetic parameter values do not extend the geometric hypotheses.

Here are all the changes in the tests that affect their validity. For midpoint \(\hat a\) and half-width \(e_a\) in grid units, applying either \(f_0\) or \(f_0^{-1}\) adds \(e_a\) to a point error. At every reentry test use the source slack at \(y-(\hat a,0)\), with this added error; the retained source point, not \(y\) itself, is used for the next move. The right cap slack adds \(\hat a\) to the source \(x\) coordinate and tests with the additional \(e_a\). The fixed inset sample triangles from the corner proof remain strictly inside the new caps because \(a\ge0\). A foreign mark must satisfy both \(f_l^{-1}E\in S\) and \(f_l^{-1}E+(a,0)\in Q\). Accordingly the four square inequalities in translation tightening add \(e_a-n\cdot(\hat a,0)\) on their right-hand side; the triangle inequalities are unchanged. The open near-tip stationary test and the stationary triangle in the square-cover test use \(f_0^{-1}\) as well. In checking avoidance of a first packet by a foreign mark use \(f_0 f_l^{-1}E\), again adding \(e_a\). All other integer norm and signed-half-plane estimates have the same generous allowances as in the pinned corner proof. Zero-distance closed guards are not treated as open violations.

One run of the checker takes arguments \(c,q_1,q_2\) with \(c=0,1,2,3\), \(q_1,q_2=0,\ldots,7\). All 256 cover their full continuous seven-dimensional regions. A fresh build of the pinned-source text was run on all 256 and compared line by line against the earlier 256 outputs. [Fixed full numerical record](https://github.com/tara-sooo/math/blob/15c8605041bcc37a51fa43bbfffa58429eac1398/research/regular-polygon-dissection-wild-boundary/round-37/ordinary_tangent_opposite_contact_rows.txt):
\[
\begin{array}{c|r}
\text{visited nodes}&190\,983\,356\\
\text{translation-bound leaves}&9\,746\,863\\
\text{first-cap leaves}&44\,260\,240\\
\text{returned-cap leaves}&28\,054\,257\\
\text{other geometry/mark leaves}&13\,430\,446\\
\text{unresolved}&0\\
\text{maximum depth}&45 .
\end{array}
\]
The four successful leaf counts sum to \((190\,983\,356+256)/2\). There are no missing sign or shift cases in this table. A second, independent build of the fixed source has now replayed all 256 regions: every output row, all four classes of leaves, the maximum depth and zero unresolved regions agree. The normalized numeric rows (lexicographic ten-integer records separated by single spaces and terminated by LF) have SHA256 `b6223e5e10783b1af7575a4cb998ef387b43e0e514bb4f48a321c3869ad342ab`. An earlier exploratory run also attempted the different hypothesis \(C\) need not have a foreign owner at equality; **four of those additional regions did not close computationally** and are not included in, or needed for, the claim above.

## 3. The equality endpoint without any foreign hypothesis at C

The following geometric argument rules out the entire equality endpoint \(a=a_*\), *whether or not C has a foreign owner*. Put \(b=1-a_*=(2h-1)/\sqrt3\), \(X=(b,0)\), \(Z=(b,1)\). The right cap has closed triangle \(XVZ\), including the **unit** leg \(XZ\); the rays from \(X\) and \(Z\) toward \(V\) lie, respectively, on the true source edges \(OV,VW\). Because \(Z\) is the unique point of \(VW\) in \(f_0^{-1}Q\), the remote contact gives \(C=f_0Z\in f_0 A_0\). The prefix gives \(B\in f_0 A_0\). The entire side \(BC\) cannot lie in \(f_0 A_0\): its inverse \(XZ\) would be a true rim-to-rim frontier crosscut in \(S\), forbidden by [Round 16, §1](../round-16/slit_contact_dynamics.md). The transported segment is indeed on the material frontier because \(BC\) lies on the target rim, and the endpoints of \(XZ\) are distinct source-rim points with its open segment in \(\operatorname{int}S\). This inherited no-crosscut conclusion uses the earlier reduction to three non-Jordan cores, not extra regularity.

There is a rim gap on \(BC\) and a separate gap containing all of \(AD\), since \(AD\cap f_0 S=\varnothing\). The marks \(B,C\) separate the two gaps on the rim. By [the two-component rim ledger](../round-14/finite_contact_ledger.md), the trace of material 0 has exactly two components and the entire latter gap is occupied **exclusively by a single other material**. In particular the two true corners \(A,D\) are both exclusive to that material. It is the lower material, at \(V\): this follows directly from [the upper-domino exclusion](https://github.com/tara-sooo/math/commit/4853d2c5eac01c277c9adf9528259cb81dc599e1), since \(B\) belongs to \(f_0S\). Alternatively the elementary strip lemma in §4 replaces that computational input: \(f_2^{-1}A,f_2^{-1}D\) would lie in \(S\cap f_0^{-1}Q\subset S\cap[0,1]^2\) by §1, and \(f_2^{-1}Q\) contains \(W\).

Write \(U\) for the linear part of \(f_1\), \(u=U(0,1)\), \(X'=f_1X,\ Z'=f_1Z\). Since the right cap belongs to \(A_1\), both \(X',Z'\) lie in \(Q\) and \(Z'=X'+u\). By §1 the inverse \(f_1^{-1}E\) for *both* \(E=A,D\) has vertical coordinate in \([0,1]\). Thus
\[
          0\le u\cdot(E-X')\le 1=u\cdot(Z'-X') .
\]
If \(u\) is axial then \(X',Z'\) span the entire unit height or width, and \(f_1V\), on the line through \(X'\) orthogonal to \(u\), lies on the square rim. This is a second rim tip. If \(u\) is not axial, one of \(A,D\) is the **unique** maximizer or minimizer of \(u\cdot y\) over the square: take the extremum on its left side. Since \(X',Z'\in Q\), the displayed inequality forces that extremal \(E\) to equal \(Z'\) or \(X'\).

The true square quadrant at \(E\) belongs locally entirely to material 1, by exclusivity and closedness of the other two. Its inverse quadrant near the corresponding \(Z\) or \(X\) must be in \(S\). The ray towards \(V\) there belongs to the closed right cap, hence its germ lies in that inverse quadrant. It lies on a genuine source supporting line, so it cannot be interior to that quadrant: an open angular neighborhood in the quadrant would enter the exterior of \(S\). Therefore its image lies along a true square supporting side at \(E\). The point \(f_1 V\) is on that line and in \(Q\), so here also it is a second rim tip. Both alternatives contradict [at most one rim tip](triangle_square_at_most_one_rim_apex.md). This proves the endpoint without a tolerance, uniform-gap assumption or limiting compactness of the actual material class.

## 4. Optional elementary replacement for the upper-domino calculation here

Let \(K=S\cap[0,1]^2\). No unit square that contains \(W\) has a side with both endpoints \(E,F\in K\). Write \(F-E=(c,s)\) with \(s\ge0\) and \(c^2+s^2=1\). If \(s>|c|/\sqrt3\), then from \(|W_x-z_x|\le(h-z_y)/\sqrt3\) for all \(z\in S\) and \(F_y\le1<h\) one gets \((W-F)\cdot(c,s)>0\), outside the strip of the proposed square. Otherwise \(|c|\ge\sqrt3/2\). If \(s=0\) the horizontal unit segment has an endpoint at \(x=0\), thus lies on \(y=0\); \(h>1\) excludes \(W\). For \(s>0,c<0\) the upper endpoint satisfies
\[
 s\le F_y\le\sqrt3 F_x\le\sqrt3(1-|c|)<s,
\]
since \(s/(1-|c|)=(1+|c|)/s>\sqrt3\). Thus \(c>0\), \(c=\cos\theta,\ s=\sin\theta,\ 0<\theta\le30^\circ\). The left endpoint has \(E_x\le1-c,\ E_y\le\sqrt3(1-c)\). On \(0\le\theta\le15^\circ\),
\[
 (W-E)\cdot(-s,c)\ \ge\ r(\sqrt3 c-s)-\sqrt3 c(1-c)>1 .
\]
The right side decreases, and exceeds 1 at \(15^\circ\). On \(15^\circ\le\theta\le30^\circ\),
\[
 (W-E)\cdot(c,s)\ \ge\ (r-1+c)(c+\sqrt3 s)>1 .
\]
The product is log-concave there (both factors are positive concave functions), so it suffices to check the two endpoints. For exact coarse endpoint comparisons use \(r>.759,\ 1.732<\sqrt3<1.733,\ .965<\cos15^\circ<.967,\ .258<\sin15^\circ<.260\), from the half-angle identities and squaring. Either projection exceeding 1 is impossible in a unit square erected on \(EF\). This finishes the alternative lemma and the proof.