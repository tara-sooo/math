# Squared-moment costs: weighted displacements, mass floors, and folded lines

These are geometric necessary conditions for an exact supported area allocation, stronger than merely forbidding an exact common fixed point. In the formulas use common area \(A\), host side counts \(m<n\), and normalized first motion \(\mathrm{id}\). Let \(R_m,R_n\), \(B=R_m+2R_n\), the central radial moments \(s,t,a,b\), and the positive radial constant \(\epsilon_*\) be as in [the two-radial-moment estimate](robust_common_center.md). Put
\[
T=2(R_m+R_n),\qquad \rho=\sqrt{s/2}-\sqrt{t/2}>0.
\]
Every nonempty overlap gives \(|f_i(0)|\le T\) in the source-centroid-at-zero coordinates. Select a coupled normalized area law \((X,Y)\) with actual label \(i\) of probability \(\lambda_i=\mu_i(S)/A\), so \(Y=f_iX\) on that label. The earlier supported transport supplies this even for positive-area seams.

## 1. Weighted common-center bound

The radial proof uses the \(L^2\) norm of the difference of squared radii. For \(r=|p|\) its actual bound is
\[
 \bigl\||X-p|^2-|Y-p|^2\bigr\|_2
 \le 2(r+B)\left(\sum_i\lambda_i|f_i(p)-p|^2\right)^{1/2}.
\]
It follows from the pointwise bound on each edge and the label probabilities; the difference of the means and that of the standard deviations are also bounded by this norm. Therefore the entire radial estimate holds with
\[
 \left(\sum_i\lambda_i|f_i(p)-p|^2\right)^{1/2}\ge\epsilon_*
 \quad\text{for every }p.
\]
In particular if only one of the three labels moves a given center, that label has mass at least \(\epsilon_*^2/|f_i(p)-p|^2\). A sharp center optimization for two direct rotations with centers \(o_2,o_3\) and weights \(w_i=2|\sin(\theta_i/2)|\) is
\[
 |o_2-o_3|^2
 \frac{\lambda_2w_2^2\,\lambda_3w_3^2}
      {\lambda_2w_2^2+\lambda_3w_3^2}
 \ \ge\ \epsilon_*^2.
\]
This is the minimum of the weighted squared distance sum, at the weighted mean of the centers. It is stricter than the unweighted bound when either rotating material transports little mass. The weights concern transported area or the closed supports, not the open interior area.

## 2. An explicit mass floor when the complementary pair is direct

To bound the mass of label 3, suppose motions 1 and 2 have the same orientation sign and hence normalize to \(\mathrm{id}\) and a direct motion \(f_2\). Label 3 may reverse. Write \(w=\|Q_2-I\|=2|\sin(\theta_2/2)|\), and \(\eta=\rho/(2R_m)>0\).

If \(w\ge \eta\), \(f_2\) is a nonidentity rotation about \(o_2\) with \(|o_2|\le T/\eta\). At \(p=o_2\) only label 3 moves the center, by at most \(2|o_2|+T\). Thus
\[
 \lambda_3\ \ge\ \epsilon_*^2/[T^2(1+2/\eta)^2].
\]

If \(w<\eta\), choose a unit normal \(n\) perpendicular to \(f_2(0)\) (arbitrary if that offset is zero). On label 2 the projected displacement is at most \(wR_m\); on label 3 it is at most \(2B\); label 1 does not change the projection. The difference of the projected standard deviations of the two hosts is exactly \(\rho\), whatever \(n\) and the two centroids. The \(L^2\) coupling bound yields
\[
 \rho^2\le\lambda_2 w^2R_m^2+4B^2\lambda_3
 \le \rho^2/4+4B^2\lambda_3,
 \qquad
 \lambda_3\ge 3\rho^2/(16B^2).
\]
The minimum of these two explicit bounds is a uniform positive mass floor. In an all-direct normalized situation every label has this bound after relabeling and renormalizing. For mixed orientations it applies at least to the label whose complementary motions have the same sign.

For a related explicit *pair separation*, normalize one of two proposed coalescing motions to the identity and let \(\tau=\sup_{x\in S}|f_jx-x|\) for the other. If the remaining third motion has a fixed point \(p\), it preserves radius about \(p\), and label \(j\) changes that radius by at most \(\tau\). The same radial standard-deviation estimate yields \(\tau\ge\epsilon_*\). If the remaining motion is a nonzero translation, its perpendicular projection is unchanged, so \(\tau\ge\rho\). Thus for all-direct motions the pair separation in sup physical displacement on the source is explicitly at least \(\min(\epsilon_*,\rho)\). This is more specific than compact existential separation; a remaining glide is not covered by the same projection argument.

## 3. Folded-line gap for any pair with at least five sides

Assume now \(m,n\ge 5\). Fix a unit normal \(e\). Let \(s_0,t_0\) and \(a_0,b_0\) be the second and fourth **central projected** moments normal to \(e\). Rotation symmetry kills harmonics of orders 1 through 4 not divisible by the side count, therefore the projected third central moments are zero and
\[
 s_0=s/2,\quad t_0=t/2,\quad a_0=3a/8,\quad b_0=3b/8.
\]
In particular \(\Delta_0=s_0-t_0>0\), and shape kurtosis satisfies
\[
 a_0-3s_0^2=\tfrac38(a-2s^2)>\tfrac38(b-2t^2)=b_0-3t_0^2.
\]
The restriction to at least five sides matters: a triangle can have a central cubic harmonic and a square can have a central quartic harmonic.

For any real \(\zeta\), consider distances to the line \(e\cdot x=\zeta\), i.e. the absolute value of the signed projection relative to the line. Let \(H_S=(e\cdot X-\zeta)^2\), \(H_T=(e\cdot Y-\zeta)^2\). With \(u=\zeta^2,\ v=(e\cdot c_T-\zeta)^2\), direct moment expansion gives
\[
 E H_S=u+s_0,\quad
 \operatorname{Var}H_S=4u s_0+a_0-s_0^2,
\]
and analogously for the target. Put
\[
 \beta_0=(a_0-3s_0^2)-(b_0-3t_0^2)+2\Delta_0^2>0.
\]
If the folded distributions were equal, then \(v-u=\Delta_0\) and their squared-projection variances would differ by \(4\Delta_0 u+\beta_0>0\), a contradiction. This is a two-even-moment obstruction valid for *every* direction and reflecting line, including arbitrary orientations and translations of the target.

More quantitatively denote by \(d_e(\zeta)\) the \(L^2\) discrepancy of the two **absolute** normal distances in any area coupling. For \(r=|\zeta|\), the squared differences have \(L^2\) norm at most \(2(r+B)d_e(\zeta)\), and therefore this also bounds discrepancies of means and standard deviations. With \(\delta=(v-u)-\Delta_0\), the variance difference is \(4\Delta_0u+\beta_0-4t_0\delta\). By the same triangle bound as in the radial estimate, the sum of the squared-projection standard deviations is at most \(Kr+L\), where \(K,L\) are those of the radial proof. Consequently, for \(C_0=\max(K,(L+4t_0)/B)\),
\[
 d_e(\zeta)
 \ \ge\ \frac{4\Delta_0r^2+\beta_0}{2(r+B)(Kr+L+4t_0)}
 \ \ge\ d_*:=\frac{\min(4\Delta_0,\beta_0/B^2)}{4C_0}>0 .
\]
The bound holds uniformly for every reflecting line relative to the normalized, overlapping hosts.

If all actual linear parts preserve the normal line (send \(e\) to \(e\) or \(-e\)), the actual signed-normal displacement relative to \(e\cdot x=\zeta\) is constant up to the sign on each label: with \(s_i=\pm1\), its magnitude bound is \(|e\cdot f_i(0)+(s_i-1)\zeta|\). Their weighted root-mean-square is therefore at least \(d_*\). In particular a glide fixing that line setwise preserves the absolute normal distance. If \(f_1=\mathrm{id}\) and \(f_2\) is a glide whose reflecting line is the chosen line, only label 3 can contribute to the norm discrepancy, by at most \(2B\) pointwise regardless of its linear orientation. This gives an explicit \(\lambda_3\ge(d_*/(2B))^2\) for such a mixed pair of fixed side counts \(m,n\ge5\).

These bounds rule out exact and approximate one-line preservation and show certain small-mass regimes are geometrically impossible, without zero area assumptions. They are not claimed uniformly over arbitrary side counts, and the folded-moment proof has not been extended here to the special triangle or square shapes.
