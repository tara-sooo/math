# Exact horizontal moment certificates for the proper-nondiscrete fibers

The residual proper-nondiscrete hosts are a nonhorizontal hexagon and square, with moves in units of the period \(d\):
\[
 \mathrm{id},\quad g(x,y)=(x+a,y+1),\quad h(x,y)=(x+b,-y).
\]
One may independently center horizontal coordinates on the two hosts; the same formulas then use three effective horizontal shifts \(r_i\), with transverse maps unchanged. This note gives a new exact test and a complete hierarchy for **supported fractional geometry** at these motions. It does not certify fractional impossibility for the full remaining period list; exact connected pieces or any genuinely possible fractional configuration remain a separate question.

## 1. First moments and sharp subset-capacity bounds

At every nonexceptional phase \(0<t<1/2\), use the R8/R10 slots \(y=\pm(n+t)\), with finitely many \(n\) sufficient over all bounded center positions. The source/target horizontal sections in each slot are compact intervals, possibly empty or degenerate. For an allowed edge \(e=(u,i,v)\) from source slot \(u\) to target slot \(v\) under label \(i\), let
\[
 I_e=P_u\cap(Q_v-r_i).
\]
This is a necessary actual horizontal support in source coordinates; one may use smaller outer intervals or finite unions if an independently sound physical propagation proves them necessary. By R8's supported fractional allocation and Fubini, for almost every phase each edge carries a density between zero and one on \(I_e\), and the slot source and shifted-target marginal densities are exactly the uniform indicators of their section intervals. This uses no additivity of closed core interiors.

Introduce \(m_e,z_e\) for the mass and first horizontal moment of the edge in its source coordinates. At every source slot the sums of \(m_e,z_e\) over outgoing edges equal respectively its interval width and its interval integral of \(x\). At every target slot the analogous terms are \(m_e,z_e+r_i m_e\). In addition, for an edge supported in a nondegenerate \([l,r]\), the exact first-moment bounds are
\[
 0\le m_e\le r-l,\quad
 l m_e+\tfrac12m_e^2\le z_e\le r m_e-\tfrac12m_e^2.
\]
These are sharp for an isolated edge: mass \(m\) put uniformly at density one on the bottom or top interval of length \(m\) attains the extremum. To prove the lower bound subtract the interval of lowest mass from the density: the signed difference has mass zero, is nonpositive below the cutoff and nonnegative above, so its first moment is nonnegative. The upper bound follows by negation. A degenerate edge has both moments zero.

More generally, for any subset of incident edge labels at one slot, the sum of their densities is at most one and is supported in the union \(U\) of their actual allowed supports (in that slot's coordinates). Its combined mass is bounded by the length of \(U\); its combined moment is bounded by the integrals over the lowest or highest *mass-length* portions of \(U\). These are piecewise-quadratic inequalities for interval unions, found by sweeping sorted intervals. They are additional to checking each individual edge alone. They retain the labeled shifts and horizontal positions, unlike a vertical-only mass flow. For fixed geometry, all these tests are semialgebraic after branching on the finitely many support endpoints.

A simple strict example versus the width-only relaxation (not a claim of strictness versus every R10 deletion) uses one reflected column, no \(g\) capacity, source intervals \([-3,-2],[-3,-1]\), target intervals \([-2,-1],[-3,-1]\), with identity shift zero and reflection shift \(+1\). All widths balance per column, each slot is covered by the union of its geometric possibilities in each direction, and there is a fractional solution of just the per-edge width-capacity transportation equations. But the identity edge from the first slot to its target has zero length. The width equations force two units of total reflected mass (one unit each way), so the total first moment must increase by two; the actual target minus source total moment is one. The moment test correctly rejects it. This example is a finite interval diagnostic, not a regular-polygon parameter set.

## 2. Higher-moment hierarchy: exact fractional completeness

Fix a global closed bounded horizontal interval \(J\) containing all source and target slice coordinates. For degree \(D\), introduce a real linear functional \(L_e\) on polynomials of degree at most \(D\) for every edge. Require
\[
 0\le L_e(p)\le \int_{I_e}p(x)\,dx
       \quad\text{for all real polynomials }p
       \text{ of degree }\le D\text{ with }p|_J\ge0 .
\]
For each source interval impose the marginal identity against each monomial through degree \(D\). For each target interval use the translated polynomial \(p(x+r_i)\) on its incoming edge. This is a finite-variable first-order formula over the reals; degree-bounded polynomial positivity on \(J\) is expressed by one quantified scalar variable. Integrals of monomials on endpoints selected by finite algebraic branches are exact algebraic expressions. Thus for each permitted (algebraic) pitch and orientation, the entire parameter test \(\forall t\in(0,1/2)\,\exists(L_e)\) is semialgebraic. The existing compressed list and period bound give finitely many such pitches/orientations; this proposal replaces all-phase sampling by exact logic, not by an additional floating-point sweep.

At fixed parameters and phase, if all degrees are feasible, there is an actual edge-density allocation. Indeed each finite moment coordinate is bounded by domination and \(|x^k|\le\sup_J|x^k|\). A diagonal compactness argument gives consistent full-degree functionals, preserving each fixed-degree constraint. Positivity and domination extend from polynomials to continuous functions by uniform approximation (for a nonnegative continuous function, approximate and add the uniform error to the polynomial). The Riesz representation theorem on \(J\) gives nonnegative edge measures dominated by Lebesgue restricted to \(I_e\); hence these are genuine densities there. Equality of all marginal moments gives the exact marginals by the same polynomial approximation. Conversely an actual edge allocation directly satisfies all these tests.

At fixed full motion parameters, if the exact edge-density problem is feasible in every phase, these fibers assemble to a global supported fractional allocation without a measurable-selection premise. Partition \((0,1/2)\) into intervals of mesh tending to zero and choose one phase in each. Freeze a feasible collection of horizontal edge measures from that reference phase throughout its small phase interval, but keep the true slot height functions and transverse maps for the phase being integrated. The two marginals then have frozen section intervals in horizontal x and the correct thin height intervals; their measures converge to the host area restrictions by continuity of horizontal slice endpoints/widths of these nonhorizontal convex polygons, away from the zero-width or exceptional phase endpoints (which are null). The compactly supported coupled measures have a weak limit. Each edge remains exactly the designated isometry during freezing; the uniform compactness and convergence of marginals therefore give a supported global area coupling on the union of actual allowed geometry edges. Conversely global supported fractional area densities disintegrate on almost every phase. Compactness of the finite moments and continuity of the interval integrals extend their feasibility to all interior phases, sufficing for the hierarchy.

## 3. When a genuinely finite certificate exists

For fixed pitch and orientations, restrict centers and effective shifts to the usual compact outer domain furnished by R8/R11 from nonempty geometric label overlaps. Before any optional propagated supports, each \(I_e\) is the intersection of the genuine section intervals with a fixed shift; its polynomial integrals vary continuously with parameters and phase, vanishing continuously when it becomes empty. Finite moment variables are uniformly bounded on this domain. Therefore feasibility at any fixed phase and degree is a closed parameter condition, and failure is open jointly in parameters and phase.

If this compact domain admits **no** supported fractional area coupling at any parameter point, some finite degree \(D\) and finitely many rational phases already rule out the whole domain. For each parameter, completeness supplies a failed finite-degree test at some phase; openness gives a rational phase with the same failure nearby. These neighborhoods cover the domain, so take a finite subcover and the maximum of their degrees (higher-degree feasibility always implies lower-degree feasibility). Repeat over the finite geometry list if needed. Conversely a fractionally feasible parameter defeats every such certificate. The argument makes no effective bound on the witness degree or number of phases, and no implication that fractional allocations give connected cores. The small-period residual is not excluded here.

