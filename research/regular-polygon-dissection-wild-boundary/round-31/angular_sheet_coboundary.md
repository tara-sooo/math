# Angular/radius sheet count is an integer rotation coboundary

**Classical necessary invariant.** Use any Borel saturated subset \(E\) of the \(q\ne0\) straight-through actual bad locus which has the R30 measurable fractional matching (for example the infinite locus or its triple-bearing components after the generic null removals). Assume the projective angular group has irrational rank one, torsion \(T\), and rotation step \(\alpha\in\mathbb R/\pi\mathbb Z\). Reflections are allowed. The focal radius \(r\) is invariant on every actual edge. Write \(N_{E_P}(\vartheta,r)\) for the finite tagged physical sheet count for placement \(P=S,T\), after removing and angular-saturating the null exceptional parameter pairs. Let \(\mathcal E=\{+\}\) if there are no reflections and \(\mathcal E=\{+,-\}\) otherwise; choose \(b_+=0,b_-=\beta\) from a reflection \(\vartheta\mapsto-\vartheta+\beta\).

For almost every radius, define integer folded counts
\[
 H_P(\theta)=\sum_{\varepsilon\in\mathcal E,\ \tau\in T}
         N_{E_P}(\varepsilon\theta+\tau+b_\varepsilon,r),\qquad
 D_r=H_S-H_T .
\]
These are integrable in angle for a.e. \(r>0\) by the exact angular/radius area formula. The claim is that for almost every \(r\) there exists an integer-valued integrable function \(J_r\) on the angle circle such that
\[
                  D_r(\theta)=J_r(\theta)-J_r(\theta-\alpha)
                      \quad\text{for almost every }\theta .
\]
This is stronger than equality of the integrated sheet populations and does not require a measurable integral matching.

## Labeled flux proof

Let \(w_i(x)\) be the actual fractional matching weight of label \(i\) at source \(x\). Extend it by zero to source points outside its permitted incidence and let \(W_i(\vartheta,r)\) be the sum of \(w_i(x)\) over the finitely many source sheets with parameters \((\vartheta,r)\). These are Borel counts obtained by enumerating finite sections. The balancing identities for \(w_i\), valid area-a.e., hold simultaneously on all sheets of almost every parameter pair by the counting formula (a Borel null area's projection has null parameter measure). Saturation removes any exceptions at angular translates too. Put
\[
  w_{i,\varepsilon}(\theta)=\sum_{\tau\in T} W_i(\varepsilon\theta+\tau+b_\varepsilon,r).
\]
If the projective angle action of \(f_i\) has sign \(\sigma_i\) and integer exponent \(n_i\), its expression is
\(\vartheta\mapsto\sigma_i\vartheta+n_i\alpha+\tau_i+b_{\sigma_i}\).
Composition with \(\varepsilon\theta+\tau+b_\varepsilon\) gives the \(\sigma_i\varepsilon\) target sign and sends the torsion fiber bijectively to the corresponding target torsion fiber based at \(\theta+d_{i,\varepsilon}\alpha\), where \(d_{i,\varepsilon}=\sigma_i\varepsilon n_i\). The reflection constants combine to \(b_{\sigma_i\varepsilon}\), as in the usual normal form. Exact incidence transport then gives the identities
\[
 H_S(\theta)=\sum_{i,\varepsilon}w_{i,\varepsilon}(\theta),\qquad
 H_T(\theta)=\sum_{i,\varepsilon}w_{i,\varepsilon}(\theta-d_{i,\varepsilon}\alpha).
\]

Put \(Uu(\theta)=u(\theta-\alpha)\). For an integer \(d\), factor \(I-U^d=(I-U)P_d(U)\), with \(P_0=0\), \(P_d=\sum_{k=0}^{d-1}U^k\) when \(d>0\), and \(P_d=-\sum_{k=d}^{-1}U^k\) when \(d<0\). Thus
\[
 D_r=(I-U)\ell_r,\qquad
 \ell_r=\sum_{i,\varepsilon}P_{d_{i,\varepsilon}}(U) w_{i,\varepsilon},
 \quad
 \|\ell_r\|_1\le\sum_{i,\varepsilon}|n_i|\,\|w_{i,\varepsilon}\|_1 .
\]
Since \(D_r\) is integer almost everywhere, \(\exp(2\pi i\ell_r)\) is invariant under irrational rotation. It is constant a.e. by ergodicity, so subtracting a constant fractional part in \([0,1)\) gives the claimed \(J_r\) (the constant can be chosen measurably in \(r\) via the normalized angular mean of that unit complex number).

## Testable consequences

For every positive integer \(N\), the angle-window discrepancy is
\[
 \sum_{k=0}^{N-1}D_r(\theta-k\alpha)
                      =\ell_r(\theta)-\ell_r(\theta-N\alpha).
\]
Thus these discrepancies are uniformly \(L^1\)-bounded by \(2\|\ell_r\|_1\), and even uniformly integrable (translate the common integrable function on the probability or finite angular measure space). They need not be uniformly pointwise bounded, since the physical sheet multiplicity, while finite a.e., need not be uniformly bounded. A special case with essentially bounded sheet counts at that radius does give an \(L^\infty\) transfer and uniform essential bounds.

In Fourier variables on the angle circle of length \(\pi\), for \(k\ne0\)
\[
        \frac{\widehat D_r(k)}{1-e^{-2ik\alpha}}
                               =\widehat{\ell_r}(k)\ \longrightarrow 0
                                    \quad (|k|\to\infty).
\]
In particular along denominators \(k\) with close angular returns, \(|\widehat D_r(k)|=o(|1-e^{-2ik\alpha}|)\). This is an obstruction to any proposed direction/radius sheet count model that violates this balance. It comes solely from exact angular transport and the measurable fractional matching, not from any no-triple, whole-carrier, tangent-opening, or piecewise regular angular-count hypothesis. The invariant is not itself an exclusion of the remaining dissection class.

### A two-step profile ruled out even by the \(L^1\) condition

In a direct torsion-free angular model, suppose at a set of radii of positive measure the difference were \(D_r=+1\) on one half-circle and \(-1\) on the other (with any angular translate of that profile). For odd angular frequencies \(k\) its Fourier magnitude is \(2/(\pi |k|)\) under normalized angular measure. Infinitely many denominators \(q_j\) of the convergents to \(\alpha/\pi\) are odd, since consecutive denominators are coprime. Along these, \(|1-e^{-2iq_j\alpha}|\le 2\pi/q_j\), so the necessary Fourier quotient is bounded below by \(1/\pi^2\) in magnitude. This is impossible for every irrational \(\alpha/\pi\). This example uses the \(L^1\) coboundary condition directly; no general classification of finite-jump count profiles or bounded remainder theorem is assumed.
