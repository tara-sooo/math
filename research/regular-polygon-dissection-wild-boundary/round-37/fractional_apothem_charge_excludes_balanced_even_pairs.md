# A fractional apothem charge: even regular hosts cannot pass shared real-quadratic normal tests

**Geometric consequence.** Take any distinct equally sized-in-area regular polygons of even side counts \(n,m\ge4\). Use any three actual isometries with finite normalized linear group, allowing reversing maps. Suppose one can choose a tested true normal of each host such that the associated two finitely generated groups of projected offsets are both contained in one scalar multiple \(aF\) of a real quadratic field. Then **no fractional area allocation exists at all**, for *any* placement of the two centers or *any* common area. The tested directions need not coincide; it suffices, in particular, to have a common normal orbit with projected offsets in \(aF\). No connectivity, piece-boundary regularity, equality of bad sets, finiteness of physical components, or nonzero signed-normal defect is required. The angular and projected-offset hypotheses are genuine restrictions; we do not claim that all finite-angle or dense poses satisfy them.

The obstruction is a **first moment of separate host multisets on the phase circle**. It is not legitimate simply to weight a signed-normal flux by height when the poses have nonzero offsets. The near-period and cluster argument below supplies precisely the missing invariance.

## 1. Charge from the near-period polygon identity

Use [the fractional cluster-by-cluster height theorem](fractional_resonant_rim_heights.md) with \(f_i x=Q_ix+b_i,\ H=\langle Q_i\rangle\) finite and a tested unit vector \(w\). For a regular host \(P\), of center \(c_P\), apothem \(r_P>0\) and side length \(s_P\), consider all incidences \(j=(Q,e)\) with \(Q\in H\) and true outward normal \(\nu_e=\pm Qw\). For each take
\[
 \sigma_j=\nu_e\cdot Qw,\qquad a_j=(Qw)\cdot x_e,\qquad x_e\in e.
\]
Put \(M_P=\#\{j\}\), \(V_P=\sum_j \nu_e\). These depend only on the host and frame *orientations*. With at least one tested true side, \(M_P>0\). Define its scalar charge
\[
   L_P=\sum_j \sigma_j a_j = M_P r_P+V_P\cdot c_P.                 \tag{1}
\]
Indeed each summand equals \(\nu_e\cdot x_e=r_P+\nu_e\cdot c_P\). All coordinates and offsets have the same origin.

For every near-period sequence \(t_\ell\to\infty\) obeying
\[
 \max_{Q,i}\|t_\ell (Qw)\cdot b_i\|_{\mathbb R/\mathbb Z}=O(1/t_\ell)
\]
the existence of the fractional allocation implies
\[
                            \|t_\ell L_P\|_{\mathbb R/\mathbb Z}\to0. \tag{2}
\]
In fact the distinct regular side lengths have an irrational ratio as in the cited theorem. At every simultaneous cluster of the two hosts' phases the signed multiplicities therefore vanish for **each host separately** at each phase point. Add the positive elements of the finite multiset in \(\mathbb R/\mathbb Z\), and subtract all the negative ones. Their sum is zero, so all cluster values of \(t_\ell\sum_j\sigma_j a_j\) are zero. Compactness gives (2) along the entire near-period sequence. In particular no matching of atoms across different times is assumed.

For any even regular \(P\), as soon as \(Qw\) matches an unoriented true normal it meets both opposite sides and their two outward normals sum to zero. Hence \(V_P=0\), and the charge \(M_P r_P\) is **strictly positive and independent of the center**, even if the signed-normal count is already identically zero. More generally define the test to be balanced for this host if \(V_P=0\). It is balanced as soon as a nonidentity proper rotation belongs both to \(H\) and to the host's group of linear normal-star rotations: this rotation permutes all incidences, acting by left multiplication on \(Q\) and by its induced cyclic edge permutation. Its only fixed vector is zero. This includes some odd hosts.

## 2. From the limit to an actual additive subgroup

Write \(D_w=\langle (Qw)\cdot b_i\rangle_{\mathbb Z}\). The finiteness of both lists of generators is essential.

* For \(D_w=0\) every frequency is an exact period and (2) forces \(L_P=0\).
* For \(D_w=u\mathbb Z\) with \(u>0\), use \(t_j=j/u\). The unit phases \(e^{2\pi i jL_P/u}\) tend to 1, so their consecutive quotients give \(L_P\in u\mathbb Z\).
* Suppose \(D_w=u\mathbb Z+v\mathbb Z\) has rank two, where \(u>0\) and \(\alpha=v/u\) has bounded continued-fraction partial quotients. Then
\[
                                  L_P\in D_w.                          \tag{3}
\]
Indeed \(t_j=q_j/u\), using convergents \(p_j/q_j\) of \(\alpha\), satisfies the near-period bound, because \(\|q_j\alpha\|\le1/q_j\) and all projected offsets are fixed integer combinations of \(u,v\). Put \(x=L_P/u\), take \(m_j\in\mathbb Z\) nearest to \(q_j x\), and write \(\epsilon_j=m_j-q_j x\to0\). The convergent recurrence \(q_{j+1}=a_{j+1}q_j+q_{j-1}\) makes \(m_{j+1}-a_{j+1}m_j-m_{j-1}\) an integer tending to zero, since \(a_{j+1}\) is bounded. Hence it vanishes eventually. The same recurrence for the numerators, and \(p_jq_{j+1}-p_{j+1}q_j=\pm1\), imply \(m_j=Aq_j+Bp_j\) for fixed *integers* \(A,B\) eventually (solve at two consecutive terms, then iterate). Taking the limit gives \(x=A+B\alpha\). This proves (3), without a Pisot assumption.

In particular if \(D_w\subset aF\) with \(F\) a real quadratic field, its rank is at most two, and (3), or the relevant smaller-rank conclusion, applies. For rank two, \(v/u\) is a quadratic irrational and has bounded partial quotients. For completeness, for its integral quadratic polynomial the nonzero integer \(q^2 P(p/q)\) bounds \(|\alpha-p/q|\) below by \(c/q^2\) along convergents, on factoring \(P\) and bounding the displacement from the other conjugate above. Combined with \(|\alpha-p_j/q_j|<1/(a_{j+1}q_j^2)\), this bounds \(a_{j+1}\).

Without bounded partial quotients but still with rank \(\le2\), there is a weaker yet unconditional geometric assertion. Fix any one near-period sequence (from convergents if needed). The possible values of \(L_P\) form a subset of a **meagre null set** of the real line. For all large \(j\), (2) gives \(\cos(2\pi t_j L_P)\ge1/2\). For each \(N\) the set on which this inequality holds for all \(j\ge N\) is closed and has zero Lebesgue measure: a bounded positive-measure subset would contradict the Riemann--Lebesgue lemma applied to its indicator, since each of those cosine integrals is at least half its measure. The countable union is also meagre. Thus for a fixed orientation and offset system with a tested true normal of rank at most two, if \(V_P\ne0\), for fixed \(r_P\) all but a meagre null set of its axial center displacements rule out the allocation even if the other polygon is moved freely. If \(V_P=0\), a meagre-null set of possible **common size scales** replaces the axial condition. These are relative to the fixed motion offsets; scaling the entire configuration scales the offsets too.

## 3. Elimination for two balanced hosts

Suppose the source and target have tested directions (not necessarily the same) with \(M_P>0\), \(V_P=0\), and with their respective projected groups in a *common* \(aF\). Then (1)--(3) put both \(M_S r_S\) and \(M_T r_T\) in \(aF\), and hence \(r_S/r_T\in F\). An equal-area regular pair with side lengths \(s_n,s_m\) satisfies
\[
                           r_n/r_m=m s_m/(n s_n).
\]
Except for the pairs \(3,6\) and \(4,12\), the square of this positive number has a negative real conjugate by [CORE audited §6](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md); reciprocation and multiplication by a positive rational square do not alter that obstruction. It cannot be a square in any totally real field, in particular not in \(F\).

For \(4,12\) we have \((r_4/r_{12})^2=3(2-\sqrt3)\). If its positive root lay in a real quadratic field this field would contain \(\sqrt3\) and thus equal \(\mathbb Q(\sqrt3)\). Writing the root \(x+y\sqrt3\), \(x,y\in\mathbb Q\), gives \(x^2+3y^2=6,\ 2xy=-3\), whence \((x^2-3y^2)^2=9\) and \(x^2=9/2\) or \(3/2\). Neither is a rational square. So this pair is also excluded. For \(3,6\) the apothem ratio in this order is \(\sqrt{2/3}\), genuinely quadratic; the scalar field obstruction need not work. The original compact three-core question for this latter pair is already included in [Round 36's separate theorem](../ROUND-36.md); that theorem is not needed or claimed for the general fractional assertion here.

This proves the all-even-pairs conclusion in the opening, and the same implication for both balanced odd/even hosts except for \(3,6\). A concrete noncrystallographic plane-dense, zero-normal-defect family is given by source-relative motions \(1,g,h\), with \(g\) a primitive rotation about zero of order \(q=8,10,\) or \(12\), and \(h\) a translation by \(b\ne0\). Give each even host a true normal in the \(C_q\) orbit of \(b/|b|\); these can be positioned at **arbitrary centers and common area**, with \(b\) of arbitrary nonzero magnitude. Both projections lie in \(|b|\mathbb Q(\cos(2\pi/q))\) of real degree two. Yet the translation subgroup contains the dense \(b\mathbb Z[\zeta_q]\), and \(H\) contains \(-1\), so all ordinary signed-normal counts vanish for every host and direction. It is the apothem charge, not these counts or a topological assumption on the pieces, that forbids an allocation in all these poses.

For a single common rank-two projected subgroup of bounded type the geometric ratio, if both hosts are balanced, must more generally be a fractional-linear function over \(\mathbb Q\) of its generator ratio \(v/u\), by (3). This is a restriction on the actual relative poses, not a conclusion for unrestricted projected groups or arbitrary angles. In particular no normal test, alone, has been proved available for every pose in the original theorem.
