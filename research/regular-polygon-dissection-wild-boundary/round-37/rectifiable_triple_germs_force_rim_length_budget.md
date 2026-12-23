# A rectifiable owner at the true triple forces a length budget on the opposite host

Let \(S,T\) be the two convex polygonal hosts of a regularized three-core realization; write \(A_i^H=\overline{U_i^H}\), \(F_i^H=\partial A_i^H\) for each closed labeled material and its frontier. The rigid maps preserve these pairs exactly. Write \(K_H=\bigcap_i A_i^H=\bigcap_iF_i^H\) and let \(l_H\) be the true-rim arclength owned by two or three labels. The only prior topological finiteness needed in the length conclusions is the finite number of compact connected components of the physical \(K_H\) [R14](../round-14/finite_contact_ledger.md). No hypothesis below bounds or rules out infinite physical full or bad-only orbits. All Euclidean isometries are allowed.

**One-sided theorem.** Assume at each \(p\in K_S\) just *one* participating frontier, whose label may depend on \(p\), lies locally in a rectifiable embedded arc. More precisely there exist an open neighborhood \(O_p\) and a compact injective rectifiable arc \(\Gamma_p\) such that \(F_{i(p)}^S\cap O_p\subseteq\Gamma_p\). A finite straight star with arms disjoint except at the center is equally admissible. Then both true triples have finite \(\mathcal H^1\), all their connected components are points or finite-length dendrites in the three-wild-core setting, and
\[
        \mathcal H^1(K_T)+l_T\ \le\ \mathcal H^1(K_S)+l_S .
\]
If both tags satisfy the local hypothesis, this is an **equality**. A single locally Jordan owner of unknown length is not sufficient for the argument. A rectifiable curve containing only the triple itself, not a local part of the relevant frontier, is not the hypothesis either.

**Particular unconditional application of a finite corner itinerary.** If the entire \(K_S=\{p\}\) and any one of the triangle-tip walks of [the first-triple theorem](triangle_tip_first_triples_and_corner_scattering.md) reaches \(p\), then
\[
             0<\mathcal H^1(K_T)\ \le\ l_S-l_T .
\]
Indeed the arriving owner has a genuine two-straight-ray frontier there, and [at least one tagged true triple is nondegenerate](full_orbits_recur_to_infinite_physical_triples.md). The tag \(S\) in this formula need not be the triangle. In particular a receiving singleton whose tag has no positive shared-rim interval is impossible, even if its full graph branches infinitely elsewhere. If both shared rim lengths coincide, no triangle tip may first hit such a singleton. The opposite triple is rectifiable, not necessarily polygonal. When those three tip walks all end at that singleton, as in the hypothetical pure-tripod residual, this supplies the local connectedness needed in the [straight-triple theorem](triangle_square_unconditional_straight_triple.md) without its macroscopic word-cover argument for that step; the macroscopic-word bound is still needed later for the identity cycles.

## 1. The exact source of the first-order difference

We include the short bilateral three-tube identity, contemporaneously obtained by the general-synthesis investigator, to specify precisely which tubes are transported. Let \(N_rD=\{x:\operatorname{dist}(x,D)\le r\}\), \(F_H=\bigcup_iF_i^H\), and
\[
 C_H(r)=\bigcap_iN_rF_i^H,\qquad
 E_H(r)=\{x:\text{exactly one of the }N_rF_i^H\text{ contains }x\}.
\]
These are generally **not** \(N_r K_H\) and the tube of the exclusive rim. Pointwise multiplicity gives
\[
  \sum_i |N_rF_i^H|=2|N_r F_H|+|C_H(r)|-|E_H(r)|
\]
with planar Lebesgue area. Within \(N_rH\), the part not in \(N_rF_H\) is the disjoint union of the inward erosions \(\{x\in U_i^H:\operatorname{dist}(x,F_i^H)>r\}\). Indeed inside one open material the nearest frontier of the union is its own; outside the host the nearest host points lie on its true boundary, in \(F_H\). The three erosion areas, and the three individual frontier-tube areas, match exactly across tags. Since \(|N_rH|=|H|+r\operatorname{per}(H)+\pi r^2\), it remains only to estimate \(E_H(r)\).

At an interior site on a material frontier, that site is also on at least one other material's frontier by closedness and coverage. Thus the nearest frontier of a point of \(E_H(r)\) must be on the true rim. In the normal coordinates of each open ordinary side, its two-sided strip at each exclusive point is, after rescaling its width by \(r\), entirely in \(E_H(r)\) for all sufficiently small \(r\), since the other two closed frontiers have positive clearance there. At a multiple-owner point the entire normal interval of radius \(r\) belongs to at least two tubes. The overlapped or omitted strips at finitely many polygon vertices have area \(O(r^2)\). Dominated convergence over each side gives \(|E_H(r)|/(2r)\longrightarrow\operatorname{per}(H)-l_H\). Therefore, with the stated signs,
\[
 \frac{|C_S(r)|-|C_T(r)|}{2r}\longrightarrow l_T-l_S.             \tag{1}
\]
For \(r\downarrow0\) these intersections decrease to \(K_H\), so the two triple areas agree, with no assumption that any frontier is area-null.

## 2. From near-triple tubes to real arclength

For any compactly supported nonnegative continuous \(\phi\), and embedded compact rectifiable arc \(\Gamma\), one has
\[
 \limsup_{r\downarrow0}\frac{1}{2r}
 \int_{N_r\Gamma}\phi\,d{\cal L}^2
 \le\int_\Gamma\phi\,d{\cal H}^1 .                              \tag{2}
\]
In the unweighted bound, a polygonal path of length \(L\) has tube area at most \(2rL+\pi r^2\): begin with the starting disk and add each segment sweep. The same bound applies to any arc of length \(L\), by inscribed polygonal approximation in Hausdorff distance (use an arbitrarily slightly enlarged radius). Subdivide a rectifiable simple arc into finitely many small-diameter subarcs, weight each by the supremum of \(\phi\) nearby, take \(\limsup\), and refine. Injectivity ensures arclength multiplicity one in (2). The same bound holds for a finite star of rectifiable arcs with disjoint interiors, by summation.

Every \(C_H(r)\) concentrates near \(K_H\): for each open neighborhood of that compact set it is eventually contained in the neighborhood, by compactness and nesting. On a relatively compact open patch inside \(O_p\),
\(C_S(r)\subset N_r\Gamma_p\) locally for small \(r\); any closest point on the named frontier is within the original patch \(O_p\). Finitely many patches cover \(K_S\), so \((2r)^{-1}{\cal L}^2|_{C_S(r)}\) has uniformly bounded total masses. Every weak limit \(\nu\) is supported on \(K_S\). On each smaller patch \(\nu\) is bounded above, as a measure, by \({\cal H}^1|_{\Gamma_p}\) by (2). Since it is supported on \(K_S\), it is bounded above there by \({\cal H}^1|_{K_S}\). Partitioning among a finite cover of patches avoids double-counting overlaps. Thus
\[
          \limsup_{r\downarrow0}|C_S(r)|/(2r)\le{\cal H}^1(K_S).
                                                                    \tag{3}
\]
The right side is finite. For finite \(K_S\) only the simpler version is needed: restrict all the chosen arcs to arbitrarily short subarcs around the finitely many points, or apply (2) with shrinking cutoffs; the right side is zero.

For completeness, for a compact set \(K\) with finitely many connected components and \(K\subset \mathbb R^2\), the following lower bound suffices:
\[
         \liminf_{r\downarrow0}|N_rK|/(2r)\ \ge\ {\cal H}^1(K).     \tag{4}
\]
If the left side is finite, take a sequence \(r_j\downarrow0\) on which it is bounded. A maximal \(r_j\)-separated net in \(K\) has \(O(1/r_j)\) points, by the disjoint disks of radius \(r_j/2\) inside its tube. This already proves finite \({\cal H}^1(K)\). Each connected component \(D\) is rectifiable: take a maximal separated net of \(D\); the graph joining centers within \(3r_j\) is connected (the relative open balls of radius \(1.4r_j\) cover \(D\) and cannot disconnect it). A spanning tree has uniformly bounded length; tour it twice at bounded speed on a fixed parameter interval. Its image approaches \(D\) in Hausdorff distance, whence a uniformly convergent subsequence supplies a Lipschitz surjection onto \(D\).

Here are details for the exact constant one in (4). A compact countably rectifiable set, up to an \({\cal H}^1\)-null set, can for each \(\epsilon>0\) be covered by countably many graph pieces \(E\) with \(|\pi_e(x-y)|\ge |x-y|/(1+\epsilon)\) for one line direction \(e=e(E)\). This usual one-dimensional rectifiability fact also follows directly from a Lipschitz parametrization: discard null images of the zero-speed and nondifferentiability sets by the one-dimensional area formula, sort the remaining parameters by approximate tangent-direction cones, positive lower speed, and a uniform small radius for their differentiability errors; use countably many shorter parameter intervals. Inner regularity gives finitely many pairwise disjoint compact subpieces covering arclength up to arbitrarily small error. For such a piece its length is at most \((1+\epsilon)|\pi_e(E)|\); over every point of this projection a normal slice of the tube has length at least \(2r\). The finitely many compact pieces are separated, so for small \(r\) their tubular area lower bounds add. Let the omitted length and \(\epsilon\) decrease to zero. This proves (4), also covering the case \(\mathcal H^1(K)=\infty\) by the preliminary packing argument.

As \(N_rK_H\subset C_H(r)\), (3)–(4) make the limit for \(S\) equal to \({\cal H}^1(K_S)\). Equation (1) gives a finite limit for \(T\), to which (4) now applies; this is the stated inequality. The rectifiability construction gives local connectedness for each component (a continuous image of an interval is a compact locally connected continuum); the known cofrontier prohibition of any Jordan loop then makes the component a dendrite. If \(T\) also satisfies the local envelope premise, reverse the roles of the tags for equality.

## 3. What the inequality does and does not remove

The [bilateral finite-bad length transfer](bilateral_true_triple_length_transfer.md) proves equality and a wordwise Borel transport under the quite different assumption that all bad-only physical components are finite. We neither assume that condition nor construct such a wordwise matching. Instead we test only the geometry of one participating frontier locally at each triple point on *one* tag. Without that premise the nearby triple tubes could have an extra first-order contribution not measured by the length of \(K_S\). This computation does not equate \(\cap_iN_rF_i\) with \(N_r(\cap_iF_i)\), force a height-independent lower bound on the length of a straight three-owner interval, or imply the four-component theorem.