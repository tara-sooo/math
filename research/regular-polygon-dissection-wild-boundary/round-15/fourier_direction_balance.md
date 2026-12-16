# Fourier almost-periods force signed direction-orbit balance

**Paper theorem for actual three-motion geometry with finite orthogonal image.** It uses only a supported fractional area allocation. No bound on \(\mathcal H^1\), null-area assumption, point-germ return, or cyclic bad-support hypothesis is needed.

Let \(G\) be the actual normalized group, \(P\subset O(2)\) its finite group of linear parts, and \(\Lambda\subset\mathbb R^2\) its translation subgroup. For a unit normal \(\eta\), balance holds under either of these hypotheses:

1. the additive normal projection \(\eta\cdot\Lambda\) has \(\mathbb Q\)-rank at most two; or
2. \(\Lambda\) has rank three and closure \(\mathbb R^2\).

For a host \(D\), put \(c_D^+(\eta)=\#\{e:\nu_e\in P\eta\}\) and \(c_D^-(\eta)=\#\{e:\nu_e\in -P\eta\}\), where \(\nu_e\) is its outward side normal. For equal-area regular hosts of distinct side counts, the conclusion is
\[
c_S^+(\eta)=c_S^-(\eta),\qquad c_T^+(\eta)=c_T^-(\eta).
\]
These are **linear direction-orbit** balances, not balances on each affine line orbit. The result is informative when \(P\eta\ne -P\eta\). An all-direct order-five group with an odd-sided host and an aligned rank-two normal is excluded as a consequence, without any restriction on bad area.

## 1. Finite Fourier coset identity

Use D2/R8 exact supported densities \(\rho_i\), all integrable on a bounded set, with \(\sum_i\rho_i=\mathbf 1_S\) and \(\sum_i (f_i)_*\rho_i=\mathbf 1_T\) almost everywhere. They exist for true compact covers even when closed seams have positive area. Pick actual coset representatives \(g_Q\), of linear part \(Q\in P\). For each \(Q,i\) write
\[
g_Q f_i=\tau_{\lambda_{Q,i}}\,g_{Q Q_i},\qquad
 \lambda_{Q,i}\in\Lambda,
\]
where \(Q_i\) is the linear part of \(f_i\), and \(\tau_\lambda\) denotes translation. The difference of the Fourier transforms of the two **finite** sums of host indicator images under the \(g_Q\) is
\[
\sum_Q\widehat{\mathbf 1_{g_Q T}}(\xi)
-\sum_Q\widehat{\mathbf 1_{g_Q S}}(\xi)
=\sum_{Q,i}\big(e^{-i\xi\cdot\lambda_{Q,i}}-1\big)\,
          \widehat{(g_{Q Q_i})_*\rho_i}(\xi).
\]
The subtraction uses the permutation \(Q\mapsto Q Q_i\) at each label. This identity needs neither Følner orbit sums of a dense group nor the individual generator offsets to be actual translations. The finite coset factors \(\lambda_{Q,i}\) genuinely belong to \(\Lambda\). Each Fourier transform on the right tends to zero by Riemann–Lebesgue.

## 2. Near-normal almost-annihilators

Write \(\xi_j=t_j\eta+s_j\tau\), where \(\tau\perp\eta\), \(t_j\to+\infty\) and \(s_j\to0\). We require
\[
 t_j\big(e^{-i \xi_j\cdot\lambda_{Q,i}}-1\big)
       \widehat{(g_{Q Q_i})_*\rho_i}(m\xi_j)\longrightarrow0
\]
also with the exponential evaluated at \(m\xi_j\), for every fixed positive integer \(m\). It suffices to have phase errors \(O(1/t_j)\), or errors \(O_{C_j}(1/t_j)\) for a shrinking transverse bound \(C_j\), selecting frequencies large enough for Riemann–Lebesgue to absorb the known constant. Finite generation of \(\Lambda\) follows from finite index in the finitely generated actual group.

**Projected rank at most two.** Work on the exact ray \(s_j=0\). In rank zero all phases vanish; in rank one use multiples of \(2\pi\) divided by a nonzero basis projection. In rank two take a positive basis projection \(\alpha\) and another \(\beta\), and let \(t_j=2\pi q_j/\alpha\), where \(q_j\) are consecutive-convergent denominators of \(\beta/\alpha\) or any infinite Dirichlet sequence with \(\|q_j\beta/\alpha\|\le 1/q_j\). Integer combinations of basis projections then have the required error; taking any fixed multiple only multiplies the fixed error constant.

**Plane-dense translation rank three.** Choose a \(\mathbb Z\)-basis \(\lambda_1,\lambda_2,\lambda_3\) of \(\Lambda\) with \(\lambda_1,\lambda_2\) real-linearly independent. Let \(L^\vee=\{\xi:\xi\cdot\lambda_1,\xi\cdot\lambda_2\in2\pi\mathbb Z\}\). For every fixed \(C>0\), the strip \(0\le\xi\cdot\eta\le H,\ |\xi\cdot\tau|\le C/2\) has at least \(c_C H\) such lattice points for all large \(H\), with \(c_C>0\). If the strip axis is rational for \(L^\vee\), use its nonzero parallel lattice vector; otherwise use equidistribution of the irrational slope in any lattice basis, restricting the fractional part to a small interval and staying away from the two longitudinal endpoints. Pigeonhole their third phases \(\xi\cdot\lambda_3\bmod 2\pi\) to get a nonzero difference with \(|s|\le C,\ |t|\le H\) and third error \(O_C(1/H)\). Its first two phases are exact. Such differences escape every bounded set as \(H\to\infty\), since in a bounded set there are only finitely many lattice differences and no nonzero one exactly annihilates all \(\Lambda\) (it is dense). Flip the sign to \(t>0\). The error is \(O_C(1/t)\). Do this for \(C_j\downarrow0\) and choose \(H\) sufficiently large at each step so the finite family of Fourier transforms at \(m\xi_j\), \(1\le m\le j\), is small enough to absorb the constants. This gives the asserted near-normal sequence. The plane-density or nonannihilator device is used here only for escape, not for the low projected-rank proof.

The result is that for every positive integer \(m\), the finite Fourier coset difference at \(m\xi_j\), multiplied by \(mt_j\), tends to zero.

## 3. Polygon side limit and linear balance

Apply the divergence theorem to the constant-vector derivative of \(e^{-i\xi\cdot x}\). In the Fourier transform of a polygon \(D\), the contribution of side \(e\) is proportional, with the common factor \(1/(i|\xi|^2)\) up to sign, to
\[
(\xi\cdot\nu_e)\int_e e^{-i\xi\cdot x}\,ds(x).
\]
After multiplying by \(mt_j\) at \(\xi=m\xi_j\), every side whose normal differs from \(\eta,-\eta\) has vanishing contribution: the integral along its tangent is \(O(1/t_j)\) for fixed \(m\). The other sides give, up to a single harmless common nonzero factor,
\[
 (\nu_e\cdot\eta)L_e e^{-i m t_j h_e}+o(1),\qquad h_e=\eta\cdot x_e\quad(x_e\in e),
\]
because \(s_j\to0\) and there are finitely many fixed polygon copies. The signed difference contains all these sides in the two finite host sums (a side of the second host has the opposite host sign).

Pass to a subsequence with every \(e^{-it_j h_e}\) converging to \(z_e\) on the unit circle. If \(\gamma_e\) is the signed side length just described, the limiting equations give \(\sum_e\gamma_e z_e^m=0\) for every positive integer \(m\). Group equal \(z_e\)'s. The Vandermonde matrix using exponents 1 through the number of distinct values is invertible (the values are nonzero). Thus every grouped coefficient vanishes, in particular \(\sum_e\gamma_e=0\). This last total does not require knowing how the limit phases group individual affine support levels.

Each original host side with outward normal in \(P\eta\) appears with outward normal \(\eta\) in \(|\operatorname{Stab}_P(\eta)|\) coset copies; analogously for \(-\eta\) and \(-\eta\) copies. Therefore the total gives
\[
 L_S(c_S^+-c_S^-)=L_T(c_T^+-c_T^-).
\]
For unequal regular equal-area hosts their side-length ratio is irrational by CORE §6, so each integral count difference must vanish separately. This proves the balance. It would be invalid to infer cancellation separately for each actual affine-line orbit: a subsequence of almost-periods can identify phases of different affine orbits.

## 4. A full-density exclusion and exact scope

If \(P\) is an odd-order rotation group and a regular host has odd side count, take \(\eta\) an outward normal of that host. No other outward normal of it lies in \(-P\eta\): reversing one combines \(-1\) with an odd-order root of unity, giving an even-order rotation, absent from \(P\). Thus the first count is positive and the second is zero. Under either almost-period hypothesis this is impossible for distinct hosts, even for a fractional allocation.

For example normalize a direct order-five case in the axes of its one offset scale \(v\), so \(v\) is real. If the odd host has a unit normal with \(\eta^2\in\mathbb Q(\zeta_5)\) in complex notation, its projected rank is at most two: normalized translation vectors lie in \(\mathbb Q(\zeta_5)\), and \(z+\eta^2\bar z\) belongs to the fixed subspace of the \(\mathbb Q\)-linear involution \(z\mapsto\eta^2\bar z\). This subspace has dimension two since multiplication by a nonzero purely imaginary field element exchanges its two eigenspaces. Multiplication by \(\bar\eta/2\) gives the real normal projections. The aligned odd-side case is therefore excluded with **no area or finite-complementary-pair condition on a third core**. This geometric family includes full-plane-dense relative groups and improves the previous conditional side-charge exclusions in that regime. It does not exclude order five for arbitrary normals: the actual generic projected rank can be four. When \(P\eta=-P\eta\) the linear count may be tautologically balanced, and neither this result nor the old affine-orbit estimates have thereby been strengthened to a complete proof.
