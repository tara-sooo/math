# Two inexpensive analytic filters for the small-period transverse fibers

In the proper nondiscrete normalization, use source hexagon, target square, and transverse host-axis motions \(1,g,h\) with \(g(x,y)=(x+a,y+d)\), \(h(x,y)=(x+b,-y)\), \(d>0\). As usual one may independently center the horizontal coordinates of each host, obtaining three effective horizontal shifts \(r_i\) but the same transverse actions. The source and target are nonhorizontal, so all horizontal section lengths and interval endpoints where nonempty vary continuously, and geometric overlap lengths are continuous even at a degenerate or empty overlap. No assumption on areas of the three closed core boundaries is used.

These are necessary tests, not an exclusion of all remaining pitches. The second test concerns exact supported fractional allocations, not sufficiency for connected interiors.

## 1. Opposite-edge saturation and an isolated-level separator

Let \(w_S(y),w_T(y)\) be the horizontal section widths. Define
\[
 D(y)=w_S(y)+w_S(-y)-w_T(y)-w_T(-y),\qquad
 F(y)=\sum_{k\ge0}D(y-kd),\qquad R(y)=-y-d.
\]
The local sums are finite. The folded periodization identity gives \(\sum_{j\in\mathbb Z}D(y+jd)=0\). Since \(D\) is even, \(F(R(y))=-F(y)\). Let \(G(y)\) be the actual mass of the g label in the source slice, using a supported area allocation as in R8 and then Fubini. The R8 level-flux cut at height \(y=nd+t\) is exactly
\[
                      G(y)-G(R(y))=F(y) \quad\text{a.e.}
\]
This formula is valid for all heights by taking nonexceptional phases in \((0,d)\); the duplicated signs at limiting phases can be used only by a one-sided limit.

Let \(U(y)\) be the length of the overlap of the actual horizontal source interval at \(y\) with the target interval at \(y+d\) shifted back by \(r_g\). Any sharper upper bound justified on a one-sided phase neighborhood can be used in its place. Because the actual density is bounded by one, 
\[
 \max(0,F(y))\le G(y)\le \min\{U(y),\, U(R(y))+F(y)\}.
\]
In particular if \(F(y_0)=-U(R(y_0))\) (including \(F=0\) and zero mirrored availability), \(g\) is absent from its **open core** at the physical source height \(y_0\), although the raw overlap \(U(y_0)\) may be positive. Indeed an interior point of that core gives an open rectangle, on which its supported density equals one a.e. because no other closed core meets its interior. For almost all nearby slices this supplies a uniform positive lower bound on \(G\), contradicting the limiting upper bound zero. Unlike an open missing band, the obstruction can occur at a single limit level. More generally zero mass in every feasible limiting solution of any sound mass/moment relaxation gives the same conclusion, by taking a convergent sequence of bounded phase data from that rectangle.

If \(F(y_1)>0\) and \(F(y_2)>0\) at continuous or one-sided limits with \(y_1<y_0<y_2\), then nearly adjacent Fubini slices have positive \(g\) mass. Compactness and support give points of the closed \(g\) core strictly below and above \(y_0\), and regular closedness gives open-core points on those two sides. A connected open core cannot avoid the intervening level. This is different from the R8 saturation inference forcing another label to miss a full \(g\) slice: here saturation on the *opposite* edge forces \(g\) itself absent. The same positive-support argument works whenever a sound limiting mass/moment system uniformly forces that label to carry positive mass on those heights. It does not infer that the positively allocated slice is an interior interval or that its boundaries have zero area.

There is also an exact moment interpretation:
\[
 G(y)=F_+(y)+C(y),\qquad C(R(y))=C(y),\qquad
 0\le C(y)\le \min\{U(y)-F_+(y),\,U(R(y))-F_+(R(y))\}\quad\text{a.e.}
\]
So every odd integral moment of \(G\) about \(-d/2\) is prescribed by the polygon data:
\[
 \int \psi(y)G(y)\,dy=\tfrac12\int\psi(y)F(y)\,dy
 \quad\text{if }\psi(R(y))=-\psi(y).
\]
For instance \(\psi(y)=y+d/2\) agrees with the global signed second vertical moment, since only the upward translation changes \(y^2\). The symmetric remainder specifies exactly the ambiguity left by the scalar net-flux equations and edge capacities, not by the full slot matching problem.

## 2. Finite exact edge-mass LP plus global horizontal first moment

Normalize vertical coordinates by \(d\), or keep the phase interval \(0<t<d/2\). On each nonexceptional phase construct the finite slot graph of R8/R10, with all source and target widths as row and column marginals. For each allowed edge \(e\) by any of the three labels (not just \(g\)), impose the capacity equal to the actual overlap length of its source interval and its shifted-back target interval. Let \(m_e\) be the edge mass. The feasible set is a bounded finite transportation polytope, and carries all actual Fubini phase masses.

For each phase minimize and maximize the single linear objective
\[
                W_t=\sum_e r_{\operatorname{label}(e)}m_e
\]
over that polytope. Denote these extremal values \(W^-(t),W^+(t)\). Each edge shifts horizontal first moment by exactly \(r_i m_e\), so summing all transported densities and integrating over phases gives the necessary condition
\[
 \int_0^{d/2}W^-(t)\,dt\ \le\ 0\ \le\
 \int_0^{d/2}W^+(t)\,dt
\]
if the two horizontal coordinate origins are their respective host centroids (or replace zero by the prescribed global first-moment difference in uncentered coordinates). It constrains phase masses jointly through the one globally shared horizontal shift per label. It can be applied without computing any horizontal moment variable at an individual slot.

For a fixed exact algebraic geometry and exact algebraic center/shift parameters, branch at the finitely many affine endpoint crossings in the bounded slot list. Widths and all overlap capacities are piecewise affine in \(t\). For the LP include nonnegative slack variables in the capacities and remove redundant equality rows. Each candidate feasible basis is affine in \(t\) until it hits a feasibility endpoint; optimum changes only when a pair of affine costs cross. Thus feasibility can be tested exactly on a finite piecewise-affine subdivision, and the displayed integrals are exact algebraic numbers. Whole bounded parameter boxes can instead be expressed semialgebraically by finite basis/branch elimination; the cost coefficients depend on the horizontal parameters, so the branch endpoints need not be jointly affine in them. There is no phase sampling premise.

For clarity the test is *exact* for its stated relaxation. Given feasible polytope at all phases and a required integral between the two extremes, choose measurable piecewise basis extremizers (break ties by a fixed order), then use the same convex interpolation factor at every phase to hit the required integral. This constructs edge masses satisfying overlap capacities, vertical slot marginals, and the one global horizontal moment, but not necessarily horizontal marginal measures. It is an intermediate test between sampled vertical/g-overlap constraints and the full local first-moment system of R19. No residual geometry is claimed excluded in this note.

