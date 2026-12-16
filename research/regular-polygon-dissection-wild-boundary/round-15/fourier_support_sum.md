# Fourier support-height congruence and an unconditional scale obstruction

**Paper theorem.** The Fourier direction argument of this round has an affine arithmetic consequence even when it does not separate actual affine-line orbits. With quadratic projected translations the signed sum of the physical support heights, separately for each regular host, belongs to the actual projected translation module. For aligned quartic cyclotomic groups this excludes new families with completely arbitrary core-frontier area.

## 1. Exact congruence, from approximate phases

Use the finite linear image \(P\), actual representatives \(g_Q\), densities, and Fourier coset identity in [Fourier direction balance](fourier_direction_balance.md). Fix a unit normal \(\eta\). Let
\[
 H=\{\eta\cdot\lambda:\lambda\in\Lambda\}.
\]
Assume that \(H\) is cyclic, zero, or is rank two with a basis \(a,b\) (\(a>0\)) for which \(b/a\) has bounded continued-fraction partial quotients. For each host \(D=S,T\), in the finite polygon sum \(\sum_Q\mathbf1_{g_QD}\) count with multiplicity every side with outward normal \(\eta\) or \(-\eta\). Denote its signed normal by \(\sigma_e=\nu_e\cdot\eta=\pm1\) and its physical support height by \(h_e=\eta\cdot x_e\) for any point \(x_e\) of the side. Then
\[
                  A_D=\sum_e \sigma_e h_e\ \in H. \tag{1}
\]
This is a signed *first sum of heights*. It is not the stronger claim that every affine orbit's signed count balances.

In rank two take \(t_j=2\pi q_j/a\), where \(q_j\) are the continued-fraction convergent denominators of \(b/a\). By the Fourier theorem, for **every** convergent phase subsequence with all \(e^{-it_j h_e}\) tending to limits, the Vandermonde argument yields cancellation for each equal-limit-phase class. The cancellation is separately true in \(S\) and \(T\) since their side-length ratio is irrational (CORE §6): an integer signed count on one host cannot cancel a nonzero integer count on the other. In each phase class the plus and minus multiplicities of host \(D\) therefore agree. In particular the product of the limiting positive phases equals the product of the limiting negative phases. Compactness of all finitely many phases, without any need to pick a common matching permutation, gives
\[
 e^{-it_j A_D}\longrightarrow1
 \qquad\text{along the full convergent sequence.}                  \tag{2}
\]

The following elementary lemma converts (2) to exact membership. Write \(u=b/a\) and \(x=A_D/a\). If \(\|q_j x\|_{\mathbb R/\mathbb Z}\to0\), let \(c_j\) be the nearest integer to \(q_jx\). With the partial quotients \(d_j\) uniformly bounded, the integer
\[
        c_{j+1}-d_{j+1}c_j-c_{j-1}
\]
tends to zero, by the identical recurrence for \(q_j\). It is eventually zero. The adjacent convergent pairs \((p_j,q_j)\) have determinant \(\pm1\), so matching the initial two \(c_j\) gives integers \(u_0,v_0\) for which \(c_j=u_0q_j+v_0p_j\) on the eventual recurrence. Divide by \(q_j\) and take limits to get \(x=u_0+v_0u\). Thus \(A_D\in H\). In particular bounded partial quotients hold for a quadratic irrational \(u\): if \(p/q\) is near \(u\), its nonzero value in the integral quadratic minimal polynomial has modulus at least \(1/q^2\), and factoring that polynomial gives \(|u-p/q|\ge c/q^2\). The convergent upper bound \(1/(d_{j+1}q_j^2)\) bounds the next partial quotient.

For \(H=a\mathbb Z\) use \(t_j=2\pi j/a\), now with exact phases on \(H\); compactness again gives (2). The ratio of consecutive limits forces \(e^{-2\pi i A_D/a}=1\). For \(H=0\) use both \(t_j=j\) and \(t_j=\sqrt2\,j\), giving \(A_D=0\). All proofs hold for any chosen actual representatives. If the orientation stabilizer in \(P\) is trivial and a host has just one positive and one negative side occurrence, (1) does identify their two oriented support lines in one actual orbit: a translation in \(\Lambda\) with the required normal projection exists by the definition of \(H\). No common correspondence is asserted for several occurrences.

## 2. Apothem norm obstruction

Suppose \(P\) has a cyclic rotation subgroup of order \(q\ge2\). It may also include reflections. Use complex axes in which the actual translation subgroup \(\Lambda\) is contained in \(vK\), with \(v>0\), \(K=\mathbb Q(\zeta_q)\) imaginary quadratic over its real quadratic subfield \(F\). Thus \(q\in\{5,8,10,12\}\). The scale assumption is automatic in the all-direct two-generator normalized situation: choose the center of one nontrivial rotation generator as origin, put the other generator's nonzero offset on the positive real axis, and compose/invert in the ring \(v\mathbb Z[\zeta_q]\). If that offset is zero, all word offsets vanish in those axes and this already gives the common-center case. For a mixed group the one-scale translation hypothesis is explicit, not automatic.

An outward unit normal of a host is **aligned** if, in those axes, \(\eta=w/|w|\) for \(w\in K^\times\). Equivalently \(\eta^2\in K\): the forward implication is \(\eta^2=w/\bar w\), and for \(\eta^2\ne-1\) use \(w=1+\eta^2=2\operatorname{Re}(\eta)\eta\) up to changing its sign; the purely imaginary case uses \(w=\pm(\zeta_q-\bar\zeta_q)\). The projection module satisfies
\[
 H\subset \frac{v}{|w|}F.
\]
Indeed \(\eta\cdot(vz)=(v/|w|)\operatorname{Re}(\bar w z)\). Its rank is consequently at most two; in rank two any basis ratio is quadratic irrational. This supplies exactly the assumptions of §1.

Choose an actual lift \(a\) of the generator \(\zeta_q\) of the rotation subgroup. It is a rotation of finite order \(q\); let \(o\) be its center and use origin \(o\) for physical support heights. Translation vectors are unchanged under the change of origin. Choose actual representatives \(a^k\), \(0\le k<q\), and, if needed, \(a^k b_0\) for one reflection-class representative \(b_0\). Let \(n\) be the side count of a host \(D\), \(r_D\) its apothem, and \(d=\gcd(n,q)\). In either family of representatives and for either sign of a prescribed normal, the number of qualifying copies is zero or \(d\): the sets of normals are cosets of the roots of unity of orders \(n,q\), and any nonempty intersection is a coset of their common subgroup of order \(d\). The displacement of the image of the host center is a fixed vector rotated by the \(q\) rotations (start with the center of \(D\) or of \(b_0D\)); its sum over every qualifying family is zero when \(d>1\), because these rotations form a coset of the order-\(d\) group. Each positive occurrence contributes \(+r_D\) to the signed height sum, and each negative occurrence also contributes \(+r_D\), after summing away the center terms. As \(\eta\) is itself an outward normal of \(D\), there is at least one occurrence. Thus for a positive integer \(M_D\) we obtain, by (1),
\[
                    M_D r_D\in H.
\]
For all-direct \(q\) even, \(M_D=2d\). An analogous formula with the actual multiplicity is sufficient if \(P\) includes reflections. No assertion about the numerical value of the original placement center is needed.

It follows that \(r_D/v\in |w|^{-1}F\) and
\[
 (r_D/v)^2\in N_{K/F}(K^\times):
 \qquad (r_D/v)^2=f^2/(w\bar w)=N_{K/F}(f/w) \quad(f\in F^\times).
\]
Such a norm is positive under both real embeddings of \(F\), since \(K\) is totally imaginary and its conjugation is complex conjugation. If **both** hosts have an aligned outward normal and each side count has gcd greater than one with \(q\), their squared apothem ratio is therefore in the norm group \(N_{K/F}(K^\times)\), in particular belongs to \(F\) and is totally positive. This obstruction assumes neither zero area nor finite length of any core boundary, no finite-order pair of affine maps, and no claim of almost-everywhere finite return.

## 3. Concrete exclusions and remaining scope

For equal area, \(r_m^2/r_n^2=n\tan(\pi/n)/(m\tan(\pi/m))\). The ratio of squared side lengths is the same apothem ratio multiplied by \((\tan(\pi/m)/\tan(\pi/n))^2\). Tangents belong to a finite real cyclotomic field (write them in a cyclotomic field and note that they are fixed by complex conjugation). Their squares are positive under every embedding. Therefore the negative-conjugate part of CORE §6 excludes **every side-count pair except possibly** \(\{3,6\}\) and \(\{4,12\}\) under the assumptions of §2: lift a negative-conjugate embedding to a common cyclotomic field, where a totally positive apothem square ratio times a nonzero tangent square cannot become negative. This uses CORE's negative-conjugate statement, not its separate smaller-field argument for the two exceptions.

In particular:

| Linear rotation order | Host pair | Apothem-square ratio | Obstruction |
| --- | --- | --- | --- |
| 8 | square / octagon | \(2(\sqrt2-1)\) | conjugate negative |
| 10 | pentagon / decagon | \(2/\sqrt5\) | conjugate negative |
| 12 | triangle / square | \(4/(3\sqrt3)\) | conjugate negative |
| 12 | square / hexagon | \(\sqrt3/2\) | conjugate negative |
| 12 | triangle / dodecagon | \(4(2-\sqrt3)/\sqrt3\) | conjugate negative |
| 12 | hexagon / dodecagon | \(2\sqrt3(2-\sqrt3)\) | conjugate negative |

Both exceptions meet the gcd condition at \(q=12\); \(\{4,12\}\) also meets it at \(q=8,10\) but fails field membership there. For \(q=12\), if the aligned normals can be chosen with \(w_S\bar w_S\) and \(w_T\bar w_T\) in the same square class in \(F^\times\) (e.g. from the same \(C_{12}\) direction class), the proof gives \(r_S/r_T\in F\) itself. This excludes both exceptions under that additional alignment: the squared ratios \(2/3\) and \(3(2-\sqrt3)\) are each in the square class of 2 in \(F=\mathbb Q(\sqrt3)\), where 2 is not a square. The norms do not exclude the exceptions with arbitrary different allowed normal scales: 2 is the norm of \(1+i\) in \(K=\mathbb Q(i,\sqrt3)\). Neither hypothesis on aligned normals nor the gcd condition has been derived for a general all-wild dissection. Generic unaligned normals in the full rank-four modules are not addressed here.
