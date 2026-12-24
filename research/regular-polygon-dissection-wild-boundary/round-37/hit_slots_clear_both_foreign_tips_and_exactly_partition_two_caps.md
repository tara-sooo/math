# A geometric hit clears both other source tips by 0.30; two such hits completely colour both discarded caps

Use the notation and circumradius-one normalization of [the single-owner cap theorem](clipped_corner_caps_have_a_single_foreign_rim_owner.md). The new distance bound concerns the **finite geometric masks**, not just absence of actual materials on a source side. The later cap partition uses genuine cores, including their true zero opposite contacts and the three indispensable angular windows.

**Tip clearance.** If \(i\) is a geometric hit and \(t\ne i\), then
\[
                    \operatorname{dist}(f_i V_t,Q)>3/10.
\]
In particular no point of \(\overline B(V_t,3/10)\) can use label \(i\), whether or not it lies on a true triangle side. On the true side from \(V_t\) toward \(V_i\), its portion of length \(3/10\) measured from \(V_t\) has only the physical label \(t\) (the third actual label cannot touch its opposite side).

To prove the bound, write \(\gamma=\arccos(h/2)\). Relative to the radial axis of its clipped corner the bisector \(b_i\) has an angular offset at most \(\gamma<22^\circ\). Each of the directions \(d=(f_i V_t-Y_i)/L\) of the two true source rays is at angle \(30^\circ\) from \(b_i\), and so its angle \(\delta\) from the *nearest of the four radial axes* of the square satisfies
\[
                  30^\circ-\gamma\le\delta\le45^\circ .
\]
Indeed its angle to the clipped radius in absolute value lies between \(30^\circ-\gamma\) and \(30^\circ+\gamma\), and its distance to the perpendicular radius is at least \(60^\circ-\gamma\). One of the four outward unit **side** normals \(n\) has \(n\cdot d=(\cos\delta+\sin\delta)/\sqrt2\). The width of \(Q\) along \(n\) is \(\sqrt2\); \(Y_i\in Q\). Therefore
\[
 \operatorname{dist}(f_i V_t,Q)
 \ \ge\ L(\cos\delta+\sin\delta)/\sqrt2-\sqrt2 .
\]
The sum is increasing to \(45^\circ\). Its value at \(30^\circ-\gamma\) is \(((\sqrt3+1)\cos\gamma-(\sqrt3-1)\sin\gamma)/2\), greater than \(1.134\) using \(\cos\gamma=h/2>.93\), \(\sin\gamma<.368\), \(1.732<\sqrt3<1.733\). Since \(L/\sqrt2=2/3^{1/4}>1.519\) and \(\sqrt2<1.415\), the last displayed lower bound is \(>0.30\). All the decimal comparisons here are strict rational inequalities, checkable by squaring positive numbers. Reflections interchange the rays and do not affect the argument.

**Exact cap allocation in the two-hit stratum.** Suppose slots \(i,i'\) hit, and call the remaining slot \(t\). Its full original sector \(S\cap\overline B(V_t,3/10)\) is now physically \(t\)-only, because neither of the other two inverse square masks can enter this closed disk. Its rigid image, the full \(60^\circ\) sector \(C_t\cap\overline B(Y_t,3/10)\), is contained in \(Q\) and in the physical target label \(t\). The two-dimensional interior is physically exclusive. The two boundary rays, which can be shared after transport, are asserted only as membership.

Each of the at most two cap triangles \(T_l\) has Euclidean diameter at most \(2(2-h)<0.278\). The earlier cap theorem already forces all of \(T_l\) to the unique owner \(j_l\) of both its rim wings unless the apex of the remaining foreign label is in \(T_l\). The two clipped vertices are adjacent and the two hit apices are close to their distinct antipodes, so neither hit apex can be in either cap. Thus a possible intruder is \(Y_t\), and only in one of the disjoint caps. If it is a genuinely different label than \(j_l\), the cone \(C_t\) misses the whole outer two-wing arc. In this case
\[
 \operatorname{int}(T_l)\cap\operatorname{int}(C_t)
       \subset U_t^Q,\qquad
 T_l\setminus C_t\ \subset A_{j_l}^Q\setminus(A_l^Q\cup A_t^Q).
\]
The first part, including its closure as membership, follows from \(\operatorname{diam}T_l<3/10\) and \(Y_t\in T_l\): the whole angular intersection is inside the forced sector. Every point in the second part has no other possible **physical** owner. The boundary rays are true transported source edges and may have both physical labels, so we do not call all of the closed intersection exclusive in the target. Its area is unaffected: the only possible ambiguity is on these two explicit straight lines. If the inserted angular region has interior, it is exactly the closed triangle cut out by the two rays through \(Y_t\) and the **one base line** of \(T_l\). Along either ray the first exit from \(T_l\) must be on that base because the outer two sides are disjoint from \(C_t\). This proves that both clipped corner-cap areas, not just one or two point samples, have explicit required assignments (up to finitely many boundary segments). At least one is wholly assigned to one foreign physical label.

For only one hit the \(0.30\) clearance is still valid against its particular inverse square at both other tips. The same exact bay colouring in a particular cap also follows if \(Y_k\in T_i\) and \(\operatorname{diam}(T_i)<L-2\), using the always protected radius \(L-2\) at \(V_k\). A simple sufficient condition is \(2\Delta/( \sqrt3-1)<L-2\) by the cap hypotenuse formula, since \(\cos2\gamma=\sqrt3-1\). At greater depths without a second hit, only the cap alternative in the linked theorem is asserted.

This is a necessary geometric/area structure, not by itself an exclusion of a posture or a proof of the unrestricted four-component bound.
