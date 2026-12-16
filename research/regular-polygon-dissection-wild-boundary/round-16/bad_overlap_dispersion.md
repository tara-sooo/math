# Quantitative dispersion of triple bad overlap for distinct hosts

**Paper theorem.** In the fully wild regime, the three closed bad sets cannot all be nearly the same in both placements. This gives host-sensitive restrictions even when the common bad locus has positive area, and separates the hypothesis of an exact dissection of distinct regular hosts from models without a positive away-from-common-center bound. It does not assert that the triple bad locus has zero area.

Let \(P=S,T\) be the two equal-area distinct regular hosts, and normalize the actual motions as \(f_1=\mathrm{id}, f_2,f_3\). Write \(B_{P,i}\) for the **closed** non-local-connectivity locus of the frontier of placed core \(i\), \(B_P=\bigcup_i B_{P,i}\), and \(J_P=\bigcap_i B_{P,i}\). All \(B_{P,i}\) are nonempty in the all-three-non-Jordan regime, \(f_i B_{S,i}=B_{T,i}\), and each point of \(B_P\) belongs to at least two of the \(B_{P,i}\), by R2 WILD-LOCUS. Use the Round 14 uniform bound \(\varepsilon_*=\varepsilon_*(m,n,A)>0\):
\[
                     \max_i |f_i(p)-p|\ \ge\ \varepsilon_*
                     \qquad(p\in\mathbb R^2).
\]
It applies without an area assumption on any seams.

## 1. An integral and pointwise support deficiency

Let \(C_P=\operatorname{conv} B_P\), \(C_{P,i}=\operatorname{conv} B_{P,i}\); these are nonempty compact convex sets, possibly lower-dimensional. For a unit normal \(\nu=(\cos\theta,\sin\theta)\) put
\[
 \delta_{P,i}(\theta)=h_{C_P}(\nu)-h_{C_{P,i}}(\nu),\qquad
 \delta_P(\theta)=\max_i\delta_{P,i}(\theta).
\]
For every \(\theta\) at least two of the \(\delta_{P,i}\) vanish: take a support-maximizing point directly in the compact \(B_P\) and use double bad incidence. Thus \(\delta_P=\sum_i\delta_{P,i}\) pointwise.

The Steiner point formula
\[
                   s(C)=\frac1\pi\int_0^{2\pi}h_C(\nu)\nu\,d\theta
\]
is equivariant under every actual isometry, including reflections. Indeed a translation adds \(a\cdot\nu\) to the support function, whose contribution is \(a\) by the integral of the rank-one matrices \(\nu\nu^{\mathsf T}\); orthogonal equivariance follows by the change of angular variable. It need not be shown to lie in \(C\) for this argument. Let \(s_P=s(C_P)\) and \(s_{P,i}=s(C_{P,i})\). By rigidity, \(f_i(s_{S,i})=s_{T,i}\). Consequently
\[
 |f_i(s_S)-s_T|\le\frac1\pi\int(\delta_{S,i}+\delta_{T,i}),\qquad
 |s_S-s_T|\le\frac1\pi\int(\delta_{S,1}+\delta_{T,1}).
\]
The second inequality uses \(f_1=\mathrm{id}\). Choose an \(i\ne1\) realizing the maximum displacement at \(s_S\). Adding and using nonnegative deficiencies, of which at most one is positive per placement and direction, yields
\[
 \boxed{\displaystyle
 \frac1\pi\int_0^{2\pi}(\delta_S+\delta_T)\,d\theta\ \ge\ \varepsilon_* .}
\]
In particular some normal in some placement has a deficient label with support gap at least \(\varepsilon_*/4\). Knowing only that all three hulls coincide in each placement would already contradict the away-from-common-center conclusion.

If \(J_P\ne\varnothing\), \(\operatorname{conv}J_P\subset C_{P,i}\) for every \(i\). If both triple sets are nonempty, the Hausdorff distance between \(\operatorname{conv}J_P\) and \(C_P\) is therefore at least \(\varepsilon_*/4\) in one placement, using the support-function formula for Hausdorff distance of compact convex sets. In particular the triple bad set cannot generate the hull of the full bad locus in both placements. If some triple set is empty, that qualitative failure is automatic. The statement does not require these hulls to have interior or any particular number of extreme points.

## 2. A positive-area triple share cannot approach one in both placements

Use planar Lebesgue area and let \(b_P=\operatorname{area}(B_P)>0\), \(j_P=\operatorname{area}(J_P)\), \(b_i=\operatorname{area}(B_{P,i})\), independent of \(P\) because of actual motion. First assume all \(b_i>0\); in particular this holds if at least one \(j_P>0\). Put
\[
 d_P=\operatorname{diam}(P),\qquad p_{P,i}=b_P-b_i.
\]
The missing sets \(B_P\setminus B_{P,i}\) are exactly the pair-only loci of the two other labels and are pairwise disjoint. Thus \(\sum_i p_{P,i}=b_P-j_P\).

Let \(c_P\) be the area centroid of \(B_P\) and \(c_{P,i}\) the area centroid of \(B_{P,i}\). We have \(f_i(c_{S,i})=c_{T,i}\), and
\[
 \left|c_P-c_{P,i}\right|
 =\left|\frac1{b_P}\int_{B_P\setminus B_{P,i}}(x-c_{P,i})\,dx\right|
 \le d_P\,\frac{p_{P,i}}{b_P},
\]
since \(c_{P,i}\) lies in the convex host. As above, choose a displacement-maximizing \(i\ne1\) at \(c_S\), pass from \(f_i(c_S)\) to \(c_T\) via the \(i\)-centroids, then from \(c_T\) to \(c_S\) via the identity centroids. This proves
\[
 \boxed{\displaystyle
    d_S\left(1-\frac{j_S}{b_S}\right)
       +d_T\left(1-\frac{j_T}{b_T}\right)\ \ge\ \varepsilon_* .}
\]
Therefore in at least one placement the pair-only portion of bad area has relative share at least \(\varepsilon_* /(d_S+d_T)\). If some \(b_i=0\) then \(j_S=j_T=0\) and the pair-only share is already one wherever \(b_P>0\). If both total areas are zero the centroid estimate is not used; the independent support bound still applies. If a positive-area triple locus occurs then both total bad areas are positive, by transport of each \(B_i\). The same weighted argument works with any finite isometry-invariant Borel measure of these sets for which the displayed masses and centroids are defined.

These conclusions make no assertion that the remaining pair-only locus transports as a whole, and they need not leave an open Euclidean subset inside a bad boundary. They are compatible with sizeable triple sets: what they rule out is almost complete overlap in **both** placements with the quantitative pair-dependent gap. In particular a congruent-host obstruction with no positive uniform displacement bound does not test this invariant.
