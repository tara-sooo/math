# Two radial moments give a uniform away-from-common-center bound

Paper theorem for each fixed pair of distinct regular side counts, with common positive area \(A\). This is stronger than the assertion that the actual motions have no *exact* common fixed point. It excludes an explicit open region of the continuous motion parameters. It does not exclude all normalized configurations.

Assume an exact compact-core dissection, no summability or null-area assumption on core boundaries, with actual Euclidean isometries \(f_i\). Normalize one nonempty core's motion to the identity. Normalize the source centroid to zero, use the smaller side count \(m<n\) as source (swap the placements if necessary), and denote the regular hosts' circumradii by \(R_m,R_n\). In particular there is a point in \(S\cap T\), so the target centroid \(c\) has norm at most \(R_m+R_n\), and both hosts lie inside the ball of radius \(B:=R_m+2R_n\) centered at zero.

For any center candidate \(p\), put
\[
 \epsilon_p=\max_i |f_i(p)-p|.
\]
The conclusion is \(\epsilon_p\ge \epsilon_*(m,n,A)>0\) for every \(p\), with the explicit \(\epsilon_*\) below. All orientation signs are allowed.

## 1. Boundary-area-safe coupling and exact radial formulas

R8 §2.1's closed-core supported coupling proof applies without its special canonical coordinates. The relative isometry group is amenable (translations are abelian and the orthogonal quotient is a subgroup of a finite extension of an abelian group). Exact covers and disjoint interiors give an actual bijective assignment on the dense invariant complement of the translated frontiers. Using Følner sets gives the compact-set Hall inequality on the closed relation \(\bigcup_i\{(x,f_i x):x\in A_i\}\); the dyadic transport and weak-limit proof of R8 then supplies the area coupling. One need not split the coupling into labels here (so coincident points of different edge graphs cause no issue). After normalizing by \(A\), take coupled uniform \(X\in S,Y\in T\) on that relation. Each of its edges gives
\[
 \left||X-p|-|Y-p|\right|\le \epsilon_p,
\]
since \(|f_i X-f_i p|=|X-p|\). Thus with \(r=|p|\), the two squared radii \(D_S,D_T\) differ pointwise by at most \(2(r+B)\epsilon_p\).

Let \(s=M_{2,m}\), \(t=M_{2,n}\), \(a=M_{4,m}\), \(b=M_{4,n}\), where \(M_{k,j}\) is the \(k\)-th radial moment about the centroid of the uniform area law of the regular \(j\)-gon of area \(A\). Set \(u=|p|^2=r^2,v=|p-c|^2\). Regular polygon rotational symmetry gives zero first moment and zero radial-vector moment, with covariance equal to \(sI/2\) or \(tI/2\). Expanding powers of the squared radius gives
\[
 E D_S=u+s,\quad E D_S^2=u^2+4us+a,\quad
 \operatorname{Var}D_S=2us+a-s^2,
\]
and likewise with \(v,t,b\) in the target. In particular orientations do not enter these formulas, even for a triangle.

## 2. Two strict shape inequalities

For a regular \(j\)-gon write \(\alpha=\pi/j\), \(z=\tan^2\alpha\), and \(\rho\) for its apothem, so \(\rho^2=A\alpha/(\pi\tan\alpha)\). Integrating in radial sectors bounded radially by \(\rho/\cos\theta\) for \(-\alpha\le\theta\le\alpha\) gives
\[
 M_{2,j}=\frac{\rho^2}{2}(1+z/3),\qquad
 M_{4,j}=\frac{\rho^4}{3}(1+2z/3+z^2/5).
\]
The identity follows by substituting \(w=\tan\theta\) after integrating radially.

Both \(M_{2,j}\) and \(M_{4,j}-2M_{2,j}^2\) strictly decrease with \(j\ge3\) at fixed area. Here is one common proof, which also establishes strictness uniformly at the triangle endpoint. The Euler product for sine gives
\[
 x\cot x=1-\sum_{\ell\ge1}d_\ell x^{2\ell},\quad d_\ell>0,\qquad
 k(x):=x^2\csc^2x=1+x^2/3+x^4/15+\sum_{\ell\ge3}c_\ell x^{2\ell},
 \quad c_\ell>0
\]
for \(|x|<\pi\); use the logarithmic derivative for the first series, and the squared reciprocal of the product for the second. From \(\tan x=\cot x-2\cot 2x\),
\[
 \alpha(\cot\alpha+\tfrac13\tan\alpha)
   =1+\sum_{\ell\ge2}\frac{4^\ell-4}{3}d_\ell\alpha^{2\ell}
\]
is strictly increasing in \(\alpha\in(0,\pi/3]\). It equals \(2\pi M_{2,j}/A\). In addition direct subtraction and the identity \(\sec^2\alpha=4\csc^2(2\alpha)-\csc^2\alpha\) give
\[
 \frac{90\pi^2}{A^2}\bigl(M_{4,j}-2M_{2,j}^2\bigr)
  =\alpha^2(\tan^2\alpha-10-15\cot^2\alpha)
  =k(2\alpha)-16k(\alpha)+4\alpha^2
  =-15+\sum_{\ell\ge3}(4^\ell-16)c_\ell\alpha^{2\ell}.
\]
This series is also strictly increasing on the same range. Since \(\alpha\) strictly decreases with side count, both claims follow.

In particular define
\[
 \Delta=s-t>0,\qquad
 \beta=(a-2s^2)-(b-2t^2)+\Delta^2>0.
\]
If the first two even radial moments of the two hosts about some point were equal, the second moment would give \(v=u+\Delta\), and then the fourth moment difference would equal \(2\Delta u+\beta>0\). This proves a shorter two-moment version of the exact common-center obstruction, independently of high-order distribution singularities.

## 3. Explicit quantitative bound for every \(p\)

Write \(\sigma_S,\sigma_T\) for the standard deviations of the squared radii. Under any coupling,
\[
 |\sigma_S-\sigma_T|\le
 \|(D_S-E D_S)-(D_T-E D_T)\|_2
 \le \|D_S-D_T\|_2
 \le 2(r+B)\epsilon_p.
\]
Also \(\delta:=v-u-\Delta\) obeys \(|\delta|\le2(r+B)\epsilon_p\) by the means. Exact algebra gives
\[
 \sigma_S^2-\sigma_T^2=2\Delta r^2+\beta-2t\delta.
\]
Putting these together,
\[
 2\Delta r^2+\beta
 \le 2(r+B)\epsilon_p(\sigma_S+\sigma_T+2t).
\]

For a centered regular host of radius \(R\), the standard deviation of its squared distance to a point \(q\) is at most \(R^2+2R|q|\), by the triangle inequality on the centered terms of \(|X-q|^2=|X|^2-2q\cdot X+|q|^2\). As \(|p-c|\le r+R_m+R_n\), this yields
\[
 \sigma_S+\sigma_T\le K r+L,\quad
 K=2(R_m+R_n),\quad
 L=R_m^2+R_n^2+2R_n(R_m+R_n).
\]
Consequently with \(C=\max(K,(L+2t)/B)\),
\[
 2(r+B)(K r+L+2t)
 \le 2C(r+B)^2 \le 4C(r^2+B^2).
\]
An explicit area-scaled global lower bound is therefore
\[
 \boxed{\epsilon_*(m,n,A)=\frac{\min(2\Delta,\;\beta/B^2)}{4C}.}
\]
Every constant can be computed over the real algebraic numbers, since \(\tan(\pi/j)\) is algebraic and the circumradius formula uses the prescribed area and algebraic trigonometric constants. The bound scales as \(\sqrt A\). The point-dependent rational bound before the last estimate may be sharper.

For two normalized direct nonidentity rotations about \(o_2,o_3\), write \(w_i=2|\sin(\theta_i/2)|\). Then \(|f_i p-p|=w_i|p-o_i|\), and the minimum of their maximum over \(p\) is \(w_2w_3|o_2-o_3|/(w_2+w_3)\) by the triangle inequality, attained at the weighted division point of the segment. Thus
\[
 |o_2-o_3|\ge\epsilon_*(1/w_2+1/w_3).
\]
If the center of \(f_2\) is put at zero and \(f_3(z)=\zeta z+\nu\), then \(|\nu|\ge\epsilon_*(1+w_3/w_2)\). This can be used as a continuous-parameter lower bound before exact support/Hall or finite-rank line-capacity tests. Equal-side-count same-square fixtures are not constrained here, because both strict shape gaps vanish there.

