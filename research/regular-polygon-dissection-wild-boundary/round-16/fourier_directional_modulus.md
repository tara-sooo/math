# Fourier direction balance beyond projected rank two under a directional density modulus

This is a conditional extension of the Round 15 Fourier almost-period argument. It gives a roughness requirement on supported transported densities in genuinely unaligned rank-four directions. It is not a proof that the required regularity follows from arbitrary compact dissections.

Let \(G\) be the finitely generated actual affine group, \(P\) its finite orthogonal image, and \(\Lambda\) its translation subgroup. Assume \(\Lambda\) has rank \(r\ge3\) and dense closure in the plane. Keep the supported integrable allocation densities \(\rho_i\) of R15, the finite actual representatives \(g_Q\), and the defects \(\lambda_{Q,i}\in\Lambda\) defined by
\[
 g_Q f_i=\tau_{\lambda_{Q,i}}g_{Q Q_i}.
\]
For a prescribed unit normal \(\eta\) define \(\sigma=1-1/(r-2)\). Suppose every
\(\psi_{Q,i}:=(g_{Q Q_i})_*\rho_i\) with \(\lambda_{Q,i}\ne 0\) satisfies
\[
      \|\psi_{Q,i}(\,\cdot+h\eta)-\psi_{Q,i}\|_{L^1}
              =o(|h|^\sigma),\quad h\to0.
      \tag{1}
\]
Then the R15 signed linear direction-orbit balance holds in direction \(\eta\): for each of the two equal-area regular parents of distinct side counts, its number of outward normals in \(P\eta\) equals its number in \(-P\eta\). No alignment assumption on \(\eta\) is made. In rank four the threshold in (1) is a half-power. In rank three it is simply ordinary \(L^1\) translation continuity, recovering the prior case. This conclusion concerns only linear direction orbits; it gives neither exact affine line balance nor the R15 support-height congruence on this sequence.

## 1. Higher-rank strip approximation

Take a \(\mathbb Z\)-basis \(\lambda_1,\dots,\lambda_r\) of the actual translation module with \(\lambda_1,\lambda_2\) real independent. Let
\[
 L^\vee=\{\xi:\xi\cdot\lambda_1,\xi\cdot\lambda_2\in2\pi\mathbb Z\}.
\]
Fix \(C>0\) and a unit \(\tau\perp\eta\). As in R15, the strip \(0\le \xi\cdot\eta\le H,\ |\xi\cdot\tau|\le C/2\) has at least \(c_C H\) points of \(L^\vee\) for all large \(H\): a rational strip direction contains a lattice progression, and an irrational one follows by equidistribution in a lattice basis. For each of these points take the remaining \(r-2\) normalized phases modulo \(1\). Partition their torus into \(M^{r-2}\) equal cubes, with \(M\) a sufficiently small constant times \(H^{1/(r-2)}\). Two points are in the same cube. Their nonzero difference \(\xi\in L^\vee\) then has
\[
 |s|:=|\xi\cdot\tau|\le C,\qquad
 |t|:=|\xi\cdot\eta|\le H,\qquad
 \max_{1\le i\le r}\|\xi\cdot\lambda_i/(2\pi)\|
            \le K_C H^{-1/(r-2)}.
\]
These differences escape bounded sets as \(H\to\infty\): in bounded subsets of \(L^\vee\) there are finitely many points, and dense \(\Lambda\) admits no nonzero exact annihilator. Reverse the sign if necessary so \(t\to+\infty\), and replace \(H^{-1/(r-2)}\) by the weaker \(t^{-1/(r-2)}\). Every one of the finitely many actual coset defects has a phase-error bound of this order, because it is an integer combination of the chosen basis.

## 2. Little-o at the critical rate suffices

For any frequency \(\xi=t\eta+s\tau\), translation by \((\pi/t)\eta\) multiplies the Fourier transform at \(\xi\) by \(-1\). Thus
\[
 |\widehat\psi(t\eta+s\tau)|
 \le \tfrac12\|\psi(\cdot+(\pi/t)\eta)-\psi\|_1
 =o(t^{-\sigma})
\]
uniformly in \(s\), by (1). The same statement holds at any fixed positive multiple \(m\xi\), with \(t\) replaced by \(mt\). Multiplying the R15 Fourier coset identity at \(m\xi\) by \(mt\), each nontrivial defect term tends to zero for any fixed \(C\): the defect is \(O_C(t^{-1/(r-2)})\), and \(\sigma+1/(r-2)=1\). Terms of zero defect are identically zero, no matter how rough their density.

Choose \(C_j\downarrow0\), and along each fixed-\(C_j\) sequence choose a sufficiently large frequency to make the bound small for the finitely many multiples \(m\le j\) and the finitely many terms. This gives \(s_j\to0\) and the same leading polygon-side limit as in R15 at every fixed \(m\). The Vandermonde argument then gives precisely the asserted linear direction balance. In an odd-order rotation group with an odd-sided parent this contradicts the charge at any outward normal where (1) holds. Thus every such outward normal must violate (1) for at least one actual nontrivial coset-defect density.

## 3. Sufficient regularity and the one-density case

For \(0<\sigma<1\), a bounded-support directionally fractional \(H^\sigma\) density in direction \(\eta\) has (1). The Fourier-square characterization in that direction and dominated convergence give
\[
 \|\psi(\cdot+h\eta)-\psi\|_2^2/|h|^{2\sigma}\longrightarrow0:
\]
the multiplier quotient tends to zero pointwise and is dominated by a constant times \(|\xi\cdot\eta|^{2\sigma}\). Bounded support (also after all small translates) passes this estimate to \(L^1\) by Cauchy--Schwarz. Directional \(BV\), with translation modulus \(O(|h|)\), also suffices for all the exponents here. The assumptions can be made on the original \(\rho_i\) in the finitely many pulled-back directions \((Q Q_i)^{-1}\eta\).

In the all-direct cyclic case, if one actual nonidentity rotation \(g\) generates the whole linear image, it has the same finite affine order \(q\). Use actual representatives \(g^0,\ldots,g^{q-1}\) after normalizing the first motion to the identity. The identity and \(g\) labels then have zero coset defect for every representative. Only the remaining label's allocation density is involved, tested in the finite rotated directions. For example, in the \(C_5\) triangle example with outward normal \(\eta=e^{i\pi/4}\) (full projected rank four), any feasible supported allocation must fail the little-o half-power modulus for that label in at least one of those rotated directions, assuming this choice of representatives. This is compatible with the R15 number-theoretic \(1/t\) barrier: the new proof needs only the weaker \(t^{-1/2}\) strip error and pays for it with density decay.

The theorem is about a supported allocation, not merely the topological character of a piece's frontier. When overlaps have positive planar area, finite perimeter of a closed indicator by itself must not be substituted for the needed estimate on the actual fractional density. Nothing here establishes any fractional directional regularity of a general all-wild witness.


## 4. Quantitative nonvanishing of the critical translation tail

Suppose the finite coset polygon sums have nonzero total signed side length \(\Gamma=\sum_{e=1}^{k}\gamma_e\) in the chosen parallel-normal direction, counting both parents with their respective host signs. For any unit phases \(z_e\) define \(A_m=\sum_e\gamma_e z_e^m\). The polynomial \(\prod_{e=1}^k(z-z_e)\) has constant coefficient of modulus one and each coefficient bounded by the corresponding binomial coefficient. Summing its value at the \(z_e\) with weights \(\gamma_e\) therefore gives
\[
        |\Gamma|\le (2^k-1)\max_{1\le m\le k}|A_m|.
\]
This requires no separated phase subsequence. Choose one fixed \(C>0\) small enough that, for \(1\le m\le k\), the side-integral errors from the transverse frequencies \(|s|\le C\) are less than half the resulting lower bound. This is possible uniformly in the main frequency: on a fixed parallel side the transverse factor differs from one by at most \(m|s|\) times the maximum absolute transverse coordinate of the side. Contributions of nonparallel sides tend uniformly to zero as \(t\to\infty\) in the strip. The divergence formula then lower-bounds the maximum \(|mt(\widehat{P_T}(m\xi)-\widehat{P_S}(m\xi))|\) by a positive constant for all sufficiently large strip frequencies. Here \(P_S,P_T\) denote the finite coset polygon sums.

Use the escaping near-annihilators of §1 for that fixed strip. The finite identity and the defect error bound give, at all sufficiently large chosen frequencies,
\[
 \max_{\substack{1\le m\le k\\ (Q,i):\,\lambda_{Q,i}\ne0}}
       |\widehat{\psi}_{Q,i}(m\xi)|\ \ge c_C t^{-\sigma}.
\]
At least one fixed density and fixed \(m\) occur infinitely often. The half-period translation estimate at this multiple forces a strictly positive limsup of \(|h|^{-\sigma}\|\psi(\cdot+h\eta)-\psi\|_1\) for that density. This is a quantitative critical roughness obstruction; it does not require the decay hypothesis of §2 as a premise.
