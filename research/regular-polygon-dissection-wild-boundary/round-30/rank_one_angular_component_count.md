# Finite component count in a rank-one angular/radius orbit

**Classical addendum to the [exact two-endedness note](rank_one_angular_two_ends.md).** Retain its assumptions and tagged physical conventions. Write \(E\) for the Borel saturated infinite physical orbit locus in \(\mathcal L^*\cap\{q\ne0\}\), and \(N_E(\theta,r)\) for the number of tagged points with angle \(\theta\) and focal radius \(r\). Let \(h=|T|\), \(M\ge1\) be the maximum absolute integer exponent of the oriented placement motions in the projective angular normal form, and \(b=2\) if reflections occur, \(b=1\) otherwise.

**Proposition.** For almost every pair \((\theta,r)\) with respect to \(d\theta\,dr\), only finitely many infinite actual components occur among all physical sheets at radius \(r\) and angles in the entire projective angular orbit of \(\theta\). Their number is a Borel, angular-invariant function \(c(\theta,r)\) on a saturated conull domain, and equals a function \(c(r)\) for almost every \((\theta,r)\). Moreover,
\[
                    |E|\ \ge\ \frac{\pi}{b h M}\int_0^\infty r\,c(r)\,dr .
\]
No measurable selector choosing one sheet or component representative globally on the entire angular orbit is needed or asserted.

## Proof

Discard parameter pairs whose angle/radius fiber is infinite, and also pairs supporting any planar-area exceptional point for the two-endedness theorem or its preceding two-sided exponent proof. The first set is parameter-null by the exact angular–radius counting formula and boundedness of the two-placement physical locus. For the second set, apply the same formula to a Borel null exceptional set of physical points: a nonempty fiber contributes at least one to the count, so the projection of that physical null set is parameter-null (one may take a Borel null envelope). Remove the countable angular saturation of both exceptions. In addition discard angles fixed by any nonidentity **projective** angular element: nonidentity rotations have none, and each reflection has at most two on \(\mathbb T_\pi\). This countable exclusion is invariant by conjugacy. Thus the angular action is free on the resulting conull Borel domain, independently of any nontrivial actual affine isometries in the kernel of the projective action.

Fix a remaining pair \((\theta,r)\). For every point \(v\in E\) at radius \(r\) with angle in the angular orbit of \(\theta\), there is a unique projective angular group element \(a_v\) sending \(\theta\) to \(\theta(v)\). Let \(s_\theta(v)=\varepsilon(a_v)n(a_v)\). If a physical component is rooted at one of its own vertices \(x\), the transformation formula in the two-endedness proof shows that \(s_\theta\) on this component differs from its root-oriented exponent \(s_x\) by a translation and possible sign reversal: use the angular element sending the external base \(\theta\) to \(\theta(x)\). Thus \(s_\theta\) is unbounded on both sides on each such infinite component, and its jumps along physical edges have absolute size at most \(M\).

Every one of these components hits the fixed integer band
\[
                              0\le s_\theta\le M-1:
\]
take any finite path from a negative-height vertex to a nonnegative one in that component and consider its first nonnegative vertex. The band comprises at most \(b h M\) angles, corresponding to the maps
\[
          \theta\longmapsto \varepsilon\theta+\varepsilon k\alpha+\tau+b_\varepsilon,
       \qquad 0\le k<M,\quad \tau\in T,
\]
with the \(b\) allowed signs. Each of these angles has a finite physical fiber at radius \(r\). Thus every component meets a common finite set of tagged points; distinct components meet disjoint subsets of it. It follows pointwise that
\[
 c(\theta,r)\ \le\
 \sum_{\varepsilon,\,\tau,\,0\le k<M}
         N_E\big(\varepsilon\theta+\varepsilon k\alpha+\tau+b_\varepsilon,r\big).
\]

For Borelness, the relation of tagged points to pairs \((\theta,r)\) satisfying the finite-band constraint is Borel with finite sections on the retained domain. Enumerate these sections by countably many partial Borel functions (Lusin–Novikov), skipping duplicate values. Actual graph-connectivity of two enumerated tagged points is Borel by enumerating legal words. Count those enumerated points with no earlier point in their component, giving a finite Borel count, without choosing anything consistently across different roots. The count is invariant under the angular group because the entire angular orbit underlying the count is unchanged. On the conull domain it may be extended by zero off the domain. Irrational rotation by \(\alpha\), at each of almost every \(r\), is ergodic on \(\mathbb T_\pi\), so the invariant integer count is almost surely \(c(r)\) (take its measurable representative from the angular measures of the level sets).

Integrate the pointwise inequality in \(\theta\). Every angle map in the finite sum is an isometry of \(\mathbb T_\pi\), so the integrals of its summands all equal \(\int_{\mathbb T_\pi}N_E(\vartheta,r)\,d\vartheta\). Consequently for almost every \(r\),
\[
       \pi c(r)\ \le\ b h M\int_{\mathbb T_\pi}N_E(\vartheta,r)\,d\vartheta.
\]
Multiplying by \(r\), integrating in radius, and using the exact area formula proves the bound. The shorter band of width \(M\) uses two-sided unboundedness and connectedness; it does not require a Birkhoff occupancy argument or uniform fibers across angle/radius parameters.
