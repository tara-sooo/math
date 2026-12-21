# Marked affine jumps and a current on the actual three-core frontier

**Status:** classical necessary conditions, not a proof of the four-component bound. No area-zero seam, locally connected boundary, absence of reflections, or finite perimeter is assumed in §§2–4. Section 1 also gives an analytic result under a *single-density BV* hypothesis, without a topological hypothesis on the allocation. The finite-angular-image energy estimate is specifically identified in §4. The independent native auditor checked the affine extension, finite-class mass transport, small-scale quantifiers, and the finite-rank shell estimate, including the one-**flag** marker condition. No Lean verification is asserted.

Normalize the three placements to \(1,g,h\) by an isometry of the target, let \(G\) be their countable affine group, and write \(a x=Q_a x+b_a\). A fractional allocation has bounded densities \(p_i\ge0\), \(q_i=(f_i)_*p_i=p_i\circ f_i^{-1}\), with \(\sum_i p_i=1_S,\ \sum_i q_i=1_T\) a.e. In an *actual* regularized dissection use an allocation supported on the original three closed cores and their images; its existence is the earlier [supported allocation result](../ROUND-08.md), not an assumption that the overlaps have zero area.

## 1. A single BV density forces marked affine-edge balance

Fix an orbit \(\mathcal L=G L\) of **unoriented affine lines**. On the associated marked flags \((x,n)\), where \(x\) is on a line of \(\mathcal L\) and \(n\) is a choice of its unit normal, let \(\Phi(x,n)\) be bounded Borel, odd in \(n\), and invariant under \((x,n)\mapsto(a x,Q_a n)\). Thus, in particular, this test may depend on the position *along* the actual line. For scalar \(b\in BV(\mathbb R^2)\) put
\[
 F_\Phi(b)=\int_{J_b:\ x+n_b(x)^\perp\in\mathcal L}
        (b^+(x)-b^-(x))\,\Phi(x,n_b(x))\,d\mathcal H^1(x).
\]
Here \(x+n^\perp\) denotes the affine line with normal \(n\) through \(x\). This integral is bounded by \(\|\Phi\|_\infty |D^j b|(\mathbb R^2)\). Reversing an individual normal changes neither the integrand nor the test set. Common vector-valued traces on the union of the jump sets give linearity up to a rectifiable null set, just as in the [R33 directional proof](../round-33/bv_angular_jump_obstruction.md). \(F_\Phi\) is invariant under all allowed isometries, including reversers.

**Theorem.** If any one of the three allocation densities is BV, then \(F_\Phi(1_S)=F_\Phi(1_T)\) for all these tests. The other densities need not be BV. This statement does not need circle-free core frontiers.

Choose the frame and notation so the singled-out density is \(u=p_h\). Renormalizing by another one of the moves applies a member of \(G\) to \(T\) and leaves \(G\) unchanged: new generators are \(f_j^{-1}f_i\), include \(f_j^{-1}\), and generate all original \(f_i\). Subtract the transport equations to get
\[
 d=1_S-1_T-u+u\circ h^{-1}=w-w\circ g^{-1}\in BV,\qquad w=p_g .
\]
If \(g\) has finite order, sum \(d\) over a period and apply \(F_\Phi\). If \(g\) is a nonzero translation or a glide with nonzero drift, \(g^{-N}\) moves a bounded neighborhood of \(\mathrm{supp}(w)\) off that support for one sufficiently large \(N\). Telescope there; after multiplying by a cutoff equal to one on the support, \(w\) is globally BV. Both cases give \(F_\Phi(d)=0\).

It remains to treat an irrational rotation \(g\) about \(o\). Use the [R33 single-density polar slicing lemma](../round-33/single_bv_density_proof_draft.md) and its [split-circle jump argument](../round-32/angular_endpoint_rim_balance.md): for a.e. radius the angular slice is BV and a bounded rotation coboundary, so its scalar angular jumps are absolutely summable and sum to zero **in each rotation orbit**. The argument needs the split continuous representative of the sliced BV function with its two one-sided traces; it does not assume \(w\) is BV. For the affine weight, remove the null set of radii coming from failures of slicing and all transverse-tangent mismatches between \(J_d\) and its countably many rotated copies; rectifiable sets at a.e. point of their intersection have the same approximate tangent, and the radius map is Lipschitz. At selected radii, transverse angular jumps have the planar two traces, and any other jump in the same \(g\)-orbit has its *affine* tangent line obtained by that actual rotation. The coefficient
\[
                    \Phi(x,n)/(n\cdot e_\theta(x))
\]
is independent of the two normal choices and is the same on this angular orbit. Nontransverse selected points have \(\mathcal H^1\)-measure zero: on each candidate affine line tangency to a centered circle can occur only at the foot of the perpendicular from \(o\) (omit \(o\)). The countable family suffices. Coarea along the rectifiable jump locus has radius Jacobian \(|n\cdot e_\theta|\). The angular jump equals the planar jump oriented by \(n\), multiplied by \(\operatorname{sign}(n\cdot e_\theta)\). Thus coarea recovers \(F_\Phi(d)\) from the angular jumps weighted by the displayed coefficient. Absolute convergence of this weighted integral follows from the planar variation bound; orbitwise cancellation gives zero. This completes the proof. No exclusion of \(-I\) from the linear group is required.

**Marked slabs and endpoints.** Fix a coorientation \(n\) on a representative \(L\). Suppose its full setwise stabilizer preserves \(n\), and its restriction to the coordinate of \(L\) consists of translations in a discrete subgroup \(D\) (possibly zero). Transport each contributing host side to \(L\) by an actual isometry, and write \(\varepsilon_e=\pm1\) for its normal sign and host sign combined. Every bounded \(D\)-periodic Borel test on \(L\) extends consistently to an invariant odd \(\Phi\) on \(\mathcal L\). Consequently, with the transported intervals \(I_e\) and \(\pi_D:L\to L/D\),
\[
 \sum_e\varepsilon_e(\pi_D)_*(1_{I_e}\,ds)=0,\qquad
 \sum_e\varepsilon_e(\delta_{\pi_D(\mathrm{left}\, I_e)}
              -\delta_{\pi_D(\mathrm{right}\, I_e)})=0 .
\]
The second identity is distributional differentiation of the first in an oriented coordinate on \(L/D\); it is not an assertion that the pieces are polygons. A tangential reflection generally restricts the tests further and cannot be ignored in this endpoint conclusion. For the simpler unweighted obstruction, if a host side has no *other* host side in its supporting-line orbit and its stabilizer does not reverse the normal, it has a nonzero discrepancy, without the tangential-discreteness assumption. This can apply with two **even** hosts and with mixed orientations.

In [kanicoro0's four-translation paper](https://github.com/kanicoro0/regular-polygon-four-translations/blob/78c2bb806cd3a7f0906d1ee198c0c29d89ad4eb8/paper/main.tex), finite triangular refinements justify cancellation and permit quadratic endpoint tests on an abstract rational quotient. Such a refinement is not available on a wild compact frontier, the quotient forms need not produce measurable densities, and distinct translations are not connected components. The marked endpoint implication above is obtained by a different, measurable affine-line argument under its stated assumptions. It does not import the external classification to this setting.

## 2. A weak half-disk jump current with no BV assumption

Now assume an exact regularized three-core dissection, with each core frontier containing no complete circle. The latter follows in the all-three-non-Jordan lane from [R16](../round-16/slit_contact_dynamics.md). In this section no density is assumed to have classical traces. Fix one actual orbit \(\mathcal O\) of **cooriented affine lines**, let \(Z=\coprod_{(L,n)\in\mathcal O}L\), and give \(Z\) the counting-times-arclength measure \(\mu\). Include both placement tags on two copies of \(Z\); the actual \(f_i\) are measure-preserving bijections between those copies. Set
\[
 \delta_r b(x,n)=\mathop{\rm avg}_{B_r(x)\cap\{(y-x)\cdot n>0\}} b(y)
                 -\mathop{\rm avg}_{B_r(x)\cap\{(y-x)\cdot n<0\}} b(y).
\]
Take **any** sequence \(r_k\downarrow0\). Simultaneously extract weak-* \(L^\infty(Z,\mu)\) limits \(v_{S,i},v_{T,i}\) of the differences for the six densities; the predual is separable and all values have absolute value at most one. These limits are transported exactly along each actual edge modulo null sets, since the half-disks are equivariant. Discard one invariant saturation of null exceptional sets and choose Borel representatives. Every \(v_{P,i}\) vanishes off its actual frontier. Indeed the supported density is zero a.e. off the closed core and one a.e. on the material interior (no other regular closed owner meets that interior); the differences vanish eventually on compact subsets of these open regions.

The source-positive/target-negative divergence of the three edge currents is
\[
 D(S,z)=\sum_i v_{S,i}(z),\qquad D(T,z)=-\sum_i v_{T,i}(z).
\]
It is the signed half-disk difference of the true host indicators in the limit, hence is \(0\) except on coincident true side intervals and there is \(+1\) or \(-1\) as given by the coorientation and tag. True vertices and transverse intersections are null on each of the countably many lines. In particular \(D\) is \(L^1\). Let \(W:Z\to\mathbb R\) be any bounded Borel weight invariant under \(G\), the same on the two tags. The marked polygon charge is the finite integral of \(WD\) over both tags.

**Theorem.** If the marked charge is nonzero, then for *every* allocation supported on the actual cores, every weak cluster limit as above and every single label \(h\),
\[
                     \int_Z |Wv_{S,h}|\,d\mu
                   = \int_Z |Wv_{T,h}|\,d\mu=\infty .
\]

**Proof.** Retain only the nonzero edges of the two other labels. Every component is finite outside a null saturation. Otherwise the locally finite degree-at-most-two graph has an alternating simple ray. Its interior points belong to both incident frontiers. At even times the tagged points follow successive powers of a single relative isometry. A nonzero translation or glide is unbounded; a finite-order map repeats the entire flag; an irrational rotation off its pivot puts an entire circle in a closed frontier. The positions equal to an irrational pair pivot, and their saturations, form a null set: there are only countably many line copies and actual words. This rules out infinite two-label flag components. Isolated vertices are finite components too.

If the displayed integral were finite, the divergence of the weighted \(h\)-current would be \(L^1\) with global integral zero by equality of the two endpoint integrals. The remainder \(WD-\mathrm{div}(Wv_h)\) is \(L^1\) and has sum zero on each of the finite components: the two retained labels cancel internally. Its global integral is zero as well. To see this even when \(\mu(Z)=\infty\), apply mass transport to the finite-class averaging kernel \(1_{\{y\in C(x)\}}/|C(x)|\). Class averaging preserves the integral of an \(L^1\) function because the relation is generated by countably many measure-preserving partial bijections; disjointize the word graphs, or use the symmetric kernel and Tonelli on the positive and negative parts. This contradicts the assumed charge. \(\square\)

**Quantifiers before taking limits.** Enumerate \(\mathcal O\). For every \(M\) there is a finite prefix \(F\) and \(r_0>0\) such that for every \(0<r<r_0\)
\[
                 \sum_{(L,n)\in F}\int_L |W(z)\delta_r p_h(z)|\,ds>M.
\]
Otherwise choose \(r_j\to0\) with the first \(j\) lines bounded by \(M\). On each fixed prefix use weak-* lower semicontinuity of the bounded-weight absolute integral and pass to the diagonal cluster limit: every finite prefix would be bounded by \(M\), a contradiction. Coordinates can be restricted to a common disk containing the host plus a one-unit collar. The target version follows either by transport or the same argument. No pointwise limits were taken. This obstruction is about actual one-sided *density contrast*, not just the length of a closed topological frontier. For a BV density, the a.e. one-sided trace theorem on each line recovers its jump difference and bounds the total absolute line-orbit mass by \(2|D^j p_h|\) (at most two coorientations per line), so the new argument also reproves the one-density obstruction in the circle-free actual-core setting without polar slicing.

## 3. Unit flux from almost every unmatched rim root

Assume now that a true side line \(L\) has trivial setwise stabilizer in \(G\), and its orbit contains no other occurrence of a true host side line (including the other tag). Parametrize a compact nondegenerate interval of its ordinary rim by \(x(t)\). Different group elements give different image lines. Thus the slice over \(t\) of the state space may be written \((P,a x(t),Q_a n)\) indexed by \(P\) and \(a\in G\). For a.e. \(t\) all countably many required current identities hold simultaneously, and the only nonzero divergence on this fiber is one unit, up to sign, at its rim root. Transverse coincidences have zero length and have been deleted.

Fix a label \(h\). In the nonzero-current component of this root contract the finite two-label components of the other labels. The resulting multigraph, omitting zero edges, has finite degrees, since every component was finite. A finite contracted ball around the root has total divergence \(\pm1\), so there is at least one crossing \(h\)-edge at each radius, and the net oriented current across each such cut has absolute value one. The cuts of different graph radii are edge-disjoint. For a.e. **individual** \(t\),
\[
              \sum_{a\in G}|v_{S,h}(a x(t),Q_a n)|=\infty .
\]
The flux is in the component actually reached from the rim, not extraneous circulations. For \(K\) successive cuts the sum of absolute \(h\)-currents is at least \(K\). Self-loops after contraction do not contribute to a cut.

These reached sites can be localized to true straight contact intervals. For a finite nonbacktracking word starting on the original side interval, its legal root set is a finite union of closed intervals or points. At the first step use the [R16 closed-owner trace bound on a slit arc](../round-16/slit_contact_dynamics.md). Each surviving subinterval maps into the chosen frontier. At the next switch, intersect this arc with the next closed owner, again a finite union by the same bound; two distinct incident closed owners put the resulting interval in both frontiers. Induct, allowing zero-length intervals. The endpoints of all such word intervals form only a countable exceptional set. Away from it, any reached nonroot interval-switch used by a nonzero current path is in the relative interior of genuine transported straight contact intervals, not just a Cantor subset of a line.

## 4. Finite linear image: energy cost of the rooted current

Retain the hypotheses of §3. Suppose in addition that \(G\) has finite orthogonal image, and its finitely generated translation kernel \(\Lambda\) has rank \(r>2\) and spans the plane. In particular this includes applicable full-plane-dense finite-image groups. Here \(\Lambda\) is finitely generated because it has finite index in the finitely generated \(G\). Constants may depend on the fixed motions and hosts.

There is a **uniform** bound on the sizes of the two-label components used in §3. For any pair the linear part is of finite order. The relative motion itself is finite order unless it is a translation or has a positive glide drift; in the latter cases bounded physical positions bound the number of successive steps uniformly by their diameter and that fixed drift. Thus the contracted graph has bounded degree. Distance \(N\) in that graph can be lifted to actual group words of length at most \(C(N+1)\) (cross one \(h\)-edge and traverse a uniformly bounded two-label component at each stage).

For fixed root \(x(t)\), the number of group elements of word length \(\le A\) with \(a x(t)\) in the bounded host region is at most \(C(A+1)^{r-2}\), uniformly in \(t\). Choose fixed representatives for the finite linear cosets and a \(\mathbb Z\)-basis for \(\Lambda\) whose first two vectors are linearly independent over \(\mathbb R\) (reorder any basis). The translation coordinates of a word of length \(A\) are \(O(A)\): rewrite prefixes using the finitely many coset defects. After fixing the last \(r-2\) coordinates and a coset, the allowable first two form a translate of a plane lattice intersected with a uniformly bounded disk, hence give \(O(1)\) choices. This bounds both tagged host counts up to a constant.

Write \(m_k\) for the number of \(h\)-edges crossing the contracted graph ball of radius \(k\). On the dyadic block \(N\le k<2N\), bounded degree, disjoint cuts, and the last growth estimate give \(\sum m_k\le C N^{r-2}\). For every \(q\ge1\), the unit net flux and Hölder, then Jensen (or Hölder again), give
\[
 \sum_{k=N}^{2N-1}\sum_{e\in\mathrm{cut}_k}|v_h(e)|^q
 \ \ge\ \sum_{k=N}^{2N-1}m_k^{\,1-q}
 \ \ge\ \frac{N^q}{(\sum_{k=N}^{2N-1}m_k)^{q-1}}
 \ \ge\ c_q N^{\,q-(r-2)(q-1)} .
\]
For \(r=4,q=2\) each dyadic block costs at least a fixed positive amount: the accumulated **square** current through \(h\) to radius \(N\) is at least \(c\log N\) for \(N\) large. In general the \(q\)-energy diverges for \(1\le q\le(r-2)/(r-3)\) when \(r>3\), and for every finite \(q\ge1\) when \(r=3\). No uniformity across different poses or in the side counts is intended.

## What is still missing

A full-plane-dense witness need not satisfy the unique-rim or the finite-linear-image hypotheses. Even where they hold, the lower bounds on weak current do **not** furnish any upper bound for non-BV, wild core densities. In particular no contradiction with a general supported fractional allocation, no two-sided pointwise trace theorem, no finite perimeter conclusion, no example between distinct regular hosts, and no full four-component proof follow here. The independent next task is a geometric feasibility or actual-owner restriction, not a relabeling of this infinite current as an impossibility.