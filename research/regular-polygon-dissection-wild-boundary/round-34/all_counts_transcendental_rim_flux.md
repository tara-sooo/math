# All side counts, every host pose: a quantitative infinite-rim theorem for free-angle direct motions

**Theorem.** Normalize the three motions to \(1,g,h\), all orientation-preserving. Assume that at least one relative move has nonidentity linear part, that the relative angular subgroup has no nonidentity root of unity, and that the complex field
\[
                 K=\mathbb Q(u,v),\qquad u=\operatorname{lin}g,\quad v=\operatorname{lin}h
\]
is linearly disjoint over \(\mathbb Q\) from the finite cyclotomic fields (it suffices that it be purely transcendental over \(\mathbb Q\)). The hypotheses hold for two algebraically independent angular multipliers, and for a translation paired with a transcendental rotation. No assumption whatsoever on the two host orientations, either host position, the rotation centers, tangent translations or the relative position of a side line and the ambient group is added. In a three-core witness for **any distinct pair of equal-area regular polygons**, including two even polygons, the combined arclength of ordinary true-rim sites in **infinite actual physical components** is at least
\[
 \delta_{n,m}=\min_{\substack{|a|\le n,\ |b|\le m\\a,b\in\mathbb Z,\ (a,b)\ne(0,0)}}|a s_n-b s_m|>0 .
\]
Here \(s_n,s_m\) are the two actual side lengths; the bound scales with them and does not depend on the poses. This is **not** an exclusion of witnesses with infinite actual rim components. It says neither that the infinite sites are all exclusive nor that they contain an entire interval. Angular genericity is only relative to the free input motions, never to a family of actual dissections.

## 1. Separation of the two integral side masses

The [audited core proof, §6](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md) already establishes \(s_n/s_m\notin\mathbb Q\). Here is a short independent alternative for *this rational conclusion alone*. Take \(n<m\), \(A=\pi/n,B=\pi/m\). A rational side ratio forces \(t=\tan A/\tan B\in\mathbb Q\) by the equal-area formula. Then \(q=\sin(A+B)/\sin(A-B)=(t+1)/(t-1)>1\) is rational. Set \(a=e^{i(A+B)},\,b=e^{i(A-B)}\). The relation
\[
                  a-a^{-1}-q b+q b^{-1}=0
\]
has no nonempty proper vanishing subsum: neither sine is zero and the absolute coefficients of a mixed pair differ. By [Mann's theorem on irreducible rational relations between roots of unity](https://doi.org/10.1112/S0025579300005210), every ratio of two roots in a four-term such relation has order dividing \(2\cdot3\). In particular \(a/b=e^{2iB}\) and \(ab=e^{2iA}\) have orders \(m,n\) dividing 6. The sole distinct pair \((3,6)\) has side ratio \(\sqrt6\), still irrational. This proves the claimed positive minimum without repeating the stronger real-cyclotomic scale separation from the core proof.

In the [finite-rim affine-flag theorem](finite_rim_flag_flux.md), let \(\mathcal A_G(P)\) denote the signed vector on cooriented affine side-line orbits (outward minus inward), counted with arclength. Each coordinate of \(\mathcal A_G(S)-\mathcal A_G(T)\) is \(a s_n-b s_m\) with the indicated integer bounds. Consequently a zero vector requires that **each host's own entire affine profile vanishes separately**. In that event, in each host each outward supporting line must be carried by *some actual group element* onto an inward supporting line of the same polygon; these are not required to be one common isometry, nor to be legal moves at any specified point. Conversely, if the profile difference is nonzero, its coordinate \(c\ne0\) has magnitude \(\ge\delta_{n,m}\), and the reversed orbit is distinct and has coordinate \(-c\). The finite-rim theorem gives at least \(\frac12\|\mathcal A_G(S)-\mathcal A_G(T)\|_1\ge\delta_{n,m}\) of combined infinite rim. The argument from this paragraph applies to arbitrary motions; the rest proves nonvanishing throughout the stated direct-angle regime.

An odd regular outward normal cannot be rotated to an inward normal of the same star by the identity or by an irrational-angle rotation: the required multiplier is \(-\zeta_n^k\), a nonidentity root of unity for odd \(n\). Thus a single odd host already suffices. This paragraph allows odd-order torsion as long as the half-turn is absent. From here consider **two even hosts**.

## 2. Consecutive strip translations impose a quartic of special shape

Change common origin to the center of the indicated nontranslation rotation and interchange \(g,h\) if necessary. We can write \(g(z)=uz,\ h(z)=vz+t\). If \(t=0\) every word fixes one common center and its only pure translation is zero; no nonzero strip width can be realized. Otherwise the translations of all affine group elements, and in particular all pure translations, belong to \(tK\): this is immediate by composing/inverting the two generators. Complex conjugation preserves \(K\), because the two multipliers have modulus one.

In an even regular \(k\)-gon an outward-to-inward linear alignment is a root-of-unity rotation. The angular assumption forces the identity; so the other support is precisely the opposite parallel side, and its affine transfer must be a **pure translation**. If the profile vanishes there must, for every side normal \(e^{i\theta}\zeta^j\), \(\zeta=e^{2\pi i/k}\), be a vector in \(tK\) whose projection in that normal has the polygon's width \(d_k=2r_k>0\). Changing sign of the translating word if necessary gives the same positive convention for each. Thus there are \(x_j\in K\setminus\{0\}\) with
\[
 Z x_j\zeta^{-j}+\bar Z\,\bar x_j\zeta^{j}=1,
 \qquad Z=\frac{t\,e^{-i\theta}}{2d_k}.
\]
No special choice of \(\theta\) or of host center has occurred: the width identity is invariant under translating the host.

Use the three rows \(j=0,1,2\) with columns \(x_j X^{-j},\bar x_j X^j,1\). At \(X=\zeta\) the determinant vanishes by the last equations. After multiplying by \(X^2\), it is a nonzero polynomial in \(K[X]\) of degree 4: the two outer terms are nonzero scalar products of \(x_0,\bar x_2\) and \(x_2,\bar x_0\); the only exponents are \(0,1,3,4\). In particular its \(X^2\) coefficient is zero. Linear disjointness means the cyclotomic polynomial \(\Phi_k\) remains irreducible over \(K\). Therefore \(\varphi(k)\le4\); among even \(k\ge4\), only \(4,6,8,10,12\) qualify. This short list follows directly from the Euler product for \(\varphi\): possible primes are \(2,3,5\); an exponent of 2 is at most 3, that of 3 at most 1, that of 5 at most 1; the product bound gives the displayed list. For 10 and 12 the respective monic quartics \(X^4-X^3+X^2-X+1\) and \(X^4-X^2+1\) have nonzero middle coefficient, impossible.

For \(k=8\), rows 0 and 2 of the two unknowns are linearly independent. Otherwise their common right-hand side 1 makes the rows identical, giving \(x_2=\zeta^2 x_0=i x_0\notin K\). Solving those two equations gives \(Z,\bar Z\in K(i)\). In row 1 the left side then belongs to \(\zeta_8 K(i)\) since \(\zeta_8^{-1}/\zeta_8\in K(i)\). It cannot equal 1 because \([K(\zeta_8):K]=4\). This leaves only \(k=4,6\).

## 3. Even square and hexagon cannot both have zero affine profiles

For either \(k=4\) or \(6\), rows 0 and 1 are independent for the same reason: equality would require \(x_1=\zeta_k x_0\), whereas \(\zeta_k\notin K\). Thus the quantities \(Z_k,\bar Z_k\) for the two hosts belong to \(K(\zeta_k)\subset K(\zeta_{12})\). The two host phases may be different; \(|Z_k|^2=|t|^2/(4d_k^2)\).

By linear disjointness there is an automorphism \(\sigma\) of \(K(\zeta_{12})\) fixing \(K\) pointwise and sending \(\zeta_{12}\mapsto\zeta_{12}^5\). It commutes with complex conjugation: on \(K\) conjugation stays in \(K\), and on the cyclotomic part this is commutativity of the cyclotomic Galois group. Every nonzero \(Z_k\bar Z_k\) therefore remains a strictly positive real number under \(\sigma\). Ratios of the two squared widths would have to do so as well. But the equal-area formulas \(d_k^2=4A/[k\tan(\pi/k)]\) give \(d_4^2/d_6^2=\sqrt3/2\), and \(\sigma(\sqrt3)=-\sqrt3\). Contradiction.

This excludes simultaneous zero profiles for the last pair and proves the stated all-pairs uniform infinite-rim bound. The line profile uses **actual group** transformations, not arbitrary translations whose projection happens to have the required width; enlarging the true translation parts to \(tK\) in the contradiction was only a necessary test. The determinant, root-of-unity argument, final positivity contradiction, and absolute-length lower bound have been independently audited. This is not the missing exclusion of infinite, wild three-core configurations.
