# Bounded transported area forces exact height-orbit cancellation at any rank-two projection

**Theorem.** Keep the finite linear group \(H\) and genuine fractional area identities of the [resonant height theorem](fractional_resonant_rim_heights.md). In any fixed unit direction \(w\), let \(D=\langle(Qw)\cdot b_i:Q\in H,\ i\rangle_\mathbb Z\), the actual additive subgroup of projected offsets. If it has rank at most two, then in **each coset of \(D\) in \(\mathbb R\)** the signed true-side lengths of the two hosts' \(H\)-averaged height profiles coincide. For two distinct equal-area regular polygons the signed integer multiplicities cancel in each coset **separately for each host**. In particular the scalar apothem charge of [the preceding paper](fractional_apothem_charge_excludes_balanced_even_pairs.md) belongs to \(D\) without *any* continued-fraction, Pisot, or rational-angle assumption on its generators. The theorem below uses the physical bound \(0\le p_i\le1\) on the compactly supported densities; it does not demand a bounded-variation density or any piece-boundary regularity.

## 1. One circle rotation accounts for all the measured shifts

For a unit \(v\) put \(X_v f(t)=\int_{v^\perp}f(tv+y)\,dy\), using length on that perpendicular line. For our fractional densities this gives bounded, compactly supported functions (a.e.), since their common support is bounded and the densities are at most one. The two marginal identities hold a.e. by Fubini, with
\[
 X_v(p_i\circ f_i^{-1})(t)=X_{Q_i^{-1}v}p_i(t-v\cdot b_i).
\]
Sum over \(v=Qw\), with multiplicity, and use the bijection \(Q\mapsto Q_i^{-1}Q\) of \(H\). The compactly supported piecewise affine function
\[
   F(t)=\sum_{Q\in H}\big(X_{Qw}1_S(t)-X_{Qw}1_T(t)\big)
\]
is thus a finite sum of translate differences \((1-\tau_d)G_d\) of bounded compactly supported functions, \(d\in D\), \(\tau_d G(t)=G(t-d)\). Values of \(F\) at finitely many breakpoints are immaterial. The jumps of a polygonal section, with right-minus-left convention, are exactly the negatives of the signed atoms \((\nu_e\cdot Qw)|e|\) at heights \((Qw)\cdot x_e\), over true sides perpendicular to \(Qw\); an ordinary vertex causes no value jump. This is a statement about the true polygons only.

If \(D=0\), \(F=0\) a.e., so each jump is zero. When \(D=u\mathbb Z,\ u>0\), periodize by \(u\). All the difference terms vanish, establishing the result in each coset. In rank two choose a basis \(u>0,v\), with \(v/u\) irrational, and periodize by \(u\) on the circle \(Y=\mathbb R/u\mathbb Z\). The periodized \(G_d\) remain bounded: there are only a uniformly bounded number of translates intersecting their support at any base point. A shift \(d=au+bv\) acts as translation by \(bv\) on \(Y\); the difference \(1-\tau_{bv}\) is \((1-\tau_v)\) times a finite sum of signed translates for every integer \(b\), positive, zero or negative. Consequently the periodized, finitely piecewise affine \(F_0\) is of the form
\[
                          F_0=G-G\circ T^{-1}\quad\text{a.e.},       \tag{1}
\]
where \(G\in L^\infty(Y)\) and \(Tz=z+v\bmod u\) is **one** irrational rotation. In particular the two-sided sums of \(F_0\) along some base orbit avoiding all breakpoints are bounded. Indeed exclude the translates of the null exceptional sets of (1), of the bound for \(G\), and of the breakpoints.

## 2. Splitting the finitely many jump orbits

We include the topological step because (1) provides only a measurable transfer and it is not legitimate to assert that \(G\) has one-sided limits. For any bounded function \(F_0\) as here with one-sided limits and continuous outside finitely many points, **the sum of all its jumps in each \(T\)-orbit is zero** if its two-sided sums are bounded along the generic orbit above.

Let \(E\) be the union of the full \(T\)-orbits of the finite list of breakpoints (empty means there is nothing to show). In the oriented circle split each point \(z\in E\) into neighbors \(z^-,z^+\). One concrete compact metric realization inserts an interval of positive length \(\ell_z\) at \(z\), with the countable lengths summing to a finite number, and removes its open interior, preserving both endpoints. The remaining closed subset of the enlarged circle is \(X\). There is a continuous order-preserving collapse \(\pi:X\to Y\) with exactly these double fibers. The rotation lifts to an order-preserving homeomorphism \(\widetilde T\), carrying the ordered endpoints to the corresponding endpoints over \(Tz\); for example extend linearly across each inserted interval on the enlarged circle, obtaining the order-preserving bijection there. The restriction to \(X\) is minimal: every nonempty relatively open part contains the complete inverse image of a nonempty open base interval (use a one-sided base interval near a split endpoint); and the orbit of every projected point under irrational rotation meets that interval. Distinct split gaps have lengths tending to zero along any sequence of distinct base points.

Lift \(F_0\) to the continuous function \(f\) on \(X\) by its left and right limits on each split pair. At all other base points use its continuous value. Continuity is precisely the one-sided continuity on the finite circular partition. Take the unique lift of the chosen base starting point outside \(E\). The two-sided orbit through \((x,0)\) for the skew product \((y,s)\mapsto(\widetilde T y,s+f(y))\) has bounded height by (1), hence has compact invariant closure. Inside select a nonempty minimal compact invariant set \(M\). It projects onto \(X\) by minimality of \(\widetilde T\). If a fiber of \(M\) contained two heights differing by \(b\ne0\), the two minimal sets \(M\) and \(M+(0,b)\) would intersect, hence agree; this is impossible for a vertically bounded nonempty set. Thus the projection is a continuous bijection from compact \(M\) onto Hausdorff \(X\), giving a continuous height \(U:X\to\mathbb R\) with \(f=U\circ\widetilde T-U\).

For \(z\in E\) set \(J(z)=U(z^+)-U(z^-)\). Uniform continuity and the shrinking split gaps give \(J(T^jz)\to0\) as \(j\to+\infty\) and as \(j\to-\infty\). Subtract the transfer equations at the two endpoints to obtain
\[
                  F_0(z^+)-F_0(z^-)=J(Tz)-J(z).
\]
Only finitely many terms on one orbit can be nonzero on the left. Telescoping over the entire orbit proves the required zero sum. These orbits of periodized breakpoints correspond exactly to the original real heights modulo \(D=u\mathbb Z+v\mathbb Z\). The sign convention in §1 yields the claimed equality of signed lengths. Irrational ratio of the true side lengths, proved with the two scale exceptions in the [resonant height paper](fractional_resonant_rim_heights.md#1-an-actual-near-period-test), separates the two integral counts in each coset. No set obtained in the circle construction is a substitute dissection piece.

## 3. Apothem and normal consequences

In the notation \(M_P=\#\{(Q,e):\nu_e=\pm Qw\}\), \(V_P=\sum_{Q,e}\nu_e\), let \(c_P,r_P\) be the center and apothem. Add each host's separate positive phase classes and subtract the negatives in the **abstract additive quotient** \(\mathbb R/D\). Matching multiplicities now gives the exact statement
\[
                        M_P r_P+V_P\cdot c_P\in D.                    \tag{2}
\]
An even host is balanced (\(V_P=0\)) at every tested true normal. Whenever both hosts have a true normal in the same \(H\)-orbit up to sign and are balanced, (2) puts both positive apothems in \(\operatorname{span}_\mathbb Q D\). Rank at most one is impossible for any unequal regular pair (their apothem ratio is irrational). At rank two, write \(D=\mathbb Zu+\mathbb Zv\); the irrational ratio \(r_S/r_T\) must be a rational fractional-linear function of \(v/u\) with nonzero determinant. Thus it generates exactly the same field over \(\mathbb Q\). **An arbitrary transcendental generator ratio is excluded** here, with no bounded-partial-quotient condition. A real quadratic generator ratio excludes all balanced pairs except possibly \(3,6\), by the apothem arithmetic of the [preceding paper, §3](fractional_apothem_charge_excludes_balanced_even_pairs.md#3-elimination-for-two-balanced-hosts). These statements prohibit the existence of a fractional allocation regardless of the center locations and common size.

For an odd host tested at one isolated outward normal modulo the finite group, with its negative also sampled and all stabilizer multiplicities equal, its own height atoms are just \(d\) and \(-d\), with opposite equal multiplicities. These must be the same \(D\)-coset, so \(2d\in D\) exactly. This is stronger than the real-quadratic necessary condition and is valid at every rank-two projection.

There is a useful group-only simplification (from the independent audit). If \(H\) contains a rotation \(R\) of order \(q\) through a primitive angle \(\theta\), then the finite-dimensional space \(W=\operatorname{span}_\mathbb Q D\) is stable under multiplication by \(2\cos\theta\):
\[
  2\cos\theta\ ((Qw)\cdot b_i) = ((RQw)\cdot b_i)+((R^{-1}Qw)\cdot b_i).
\]
Consequently \(W\) is a vector space over \(F_q=\mathbb Q(2\cos\theta)\), since the rational algebra generated by this algebraic scalar is the field itself. When \(q=5,8,10,12\), the real degree is two. Rank at most two with \(W\ne0\) then makes \(W=dF_q\) for any \(0\ne d\in W\). Thus **for each pair of distinct even regular polygons with a common tested normal orbit, such an \(H\) and rank at most two suffice by themselves to rule out every fractional allocation**. True rotations or mirrors are both allowed among the motions; no separate axial field-compatibility hypothesis remains in this formulation. At real degree greater than two any nonzero \(W\) necessarily has rank at least that degree; the rank-two criterion simply does not apply there. No general reduction of all plane-dense poses to rank two is asserted.
