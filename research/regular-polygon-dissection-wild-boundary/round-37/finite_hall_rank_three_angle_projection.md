# Finite point-Hall ranks and robust disk witnesses reduce to three angles

## Status and scope

Fix two convex polygonal hosts \(S,T\) in the plane and three unknown isometries \(f_i z=U_i z+t_i\) from the source plane to the target plane. Fix an integer \(k\ge1\). Reflections are allowed. On each of finitely many orientation charts, the following *exact projected feasibility problem* is a finite Boolean combination of signs in the **three angle parameters only**, of degree at most \(42(2k-1)\) in each parameter separately:

* Is there a choice of all six real translation coordinates for which the full **closed geometric point graph** has no Hall deficiency with at most \(k\) sources, on either tag?

There is no generic-position, angle-rank, connected-core, plane-dense, or rim-avoidance hypothesis in this assertion. The same conclusion applies to the strictly interior, rim-clear finite point test, and to the explicit library of robust, variable-radius disk tests in §3. It does not say that the three-angle sign problem has an empty feasible set, or that the various libraries have the same feasible set. For fixed algebraic polygons the signs involve only algebraic coefficients and rational arithmetic in the chart parameters. No bound on the **number** of signs, or on effective running time, is implicit.

**Comparison with earlier results.** [Round 30](../round-30/quantitative_hall.md) already places a minimal finite witness on a bounded word tree and gives a first-order test, the almost-everywhere all-depth criterion and quantitative approximation. The earlier [two-disk projection](three_angle_projection_for_two_disk_hall.md) already eliminates a two-dimensional strict receiver and six translations. What is added here is: the two eliminations are complete for **all physical point witnesses of each fixed rank**, even coincident word images at a singular point or witnesses on a true closed edge; the projection still works for open area obstructions when the target coincidences are replaced by small relative errors; and the common disk radius can be removed *without introducing an additional angular degree factor*. A short reduced library for ordinary ranks through five is given in §4. No existing global impossibility is assumed in the projections.

## 1. One movable root, including singular point and edge cases

Consider first the source tag. For a finite set \(X\subset S\), \(N(X)=T\cap\bigcup_i f_iX\) consists of distinct physical target points, not words. Choose an inclusion-minimal deficient subset of size \(p\le k\). If \(p=1\), its only vertex has no neighbor. Otherwise deleting any one source shows \(|N(X)|=p-1\). No target can have only one incident source in \(X\), by the same deletion argument. The bipartite graph on \(X,N(X)\) is connected: different connected components have disjoint source sets and disjoint neighbor sets, so a deficit in their sum gives a smaller failing set.

Choose a rooted labeled spanning tree on these \(p+(p-1)\) numbered vertices. All its directed edges use one of the three known labels forward or backward according to tag. Thus the source centers have the form \(u_j=\phi_j(x)\), the target centers \(v_l=\psi_l(x)\), where \(x\in\mathbb R^2\) is the unique free spatial root and the words have at most \(2p-2\) letters. Enumerate all finite choices of these trees, including the isolated source. Impose:
1. Each \(u_j\) is in closed \(S\), each \(v_l\) in closed \(T\).
2. The source points are distinct in pairs and the target points are distinct in pairs. Express a point disequality as a finite disjunction of strict signed coordinate inequalities.
3. For every \(j,i\), either \(f_i u_j\) lies strictly outside a chosen closed facet half-plane of \(T\), or \(f_i u_j=v_l\) for some \(l\). An equality here means **two equalities at \(x\)**, not identity of affine words. A closed target-boundary point belongs to \(T\) and cannot use the outside alternative.

The tree ensures each listed target is reached. Conversely these conditions give a deficiency of \(p\) versus \(p-1\), regardless of whether the candidate graph is inclusion-minimal. Distributing the finite disjunctions gives finitely many mixed weak and strict systems in one two-dimensional root. Run the same construction with the tags interchanged and the indicated inverse isometries. If a positive-area stencil is wanted instead, require all sources and targets inside their true hosts and use the strict outside alternatives: all source disks of a sufficiently small common radius are inside and disjoint, and exact coincident image centers give the **same** disks. This latter assertion works even for a coincidence at an exceptional root. A closed point witness on a rim without clearances is *not*, merely by this argument, a positive-area obstruction or an obstruction to an arbitrary compact-material realization.

Write \(\Theta=(U_0,U_1,U_2)\), \(\tau=(t_0,t_1,t_2)\), and \(d=2k-1\). Every selected row can be written \(A_r(\Theta)x+B_r(\Theta)\tau+c_r(\Theta)\ge0\), or with \(>0\). Indeed a length-\(L\) rigid word has linear part polynomial in the entries of the \(U_i\) of separate degree at most \(L\) for each isometry, and offset affine in \(\tau\) with coefficients of the same degree bound. This includes the inverse letter \(U_i^T(z-t_i)\). The final \(f_i\) adds at most one letter. There are no products of a root coordinate with a translation coordinate. True host normals, including unit normals, are fixed constants.

## 2. Removing the root, then all translations, with strict signs preserved

For a mixed system \(A_r x+b_r\ge0\) or \(>0\), and \(J\) the subset of strict rows, feasibility means that each nonnegative extreme dependence \(\lambda A=0\) satisfies
\[
 \lambda b\ge0\quad\text{if }\operatorname{supp}\lambda\cap J=\varnothing,
 \qquad
 \lambda b>0\quad\text{otherwise}.
\]
For the converse, apply closed Farkas after subtracting a common \(\epsilon>0\) from every strict right-hand slack: on the finitely many extreme rays meeting \(J\), take \(\epsilon\) smaller than the minimum of the positive ratios \(\lambda b/\sum_{r\in J}\lambda_r\). Rays missing \(J\) are unchanged, and if no ray meets \(J\) any sufficiently small positive \(\epsilon\) works. Necessity follows by evaluating at a feasible point. This treats singleton zero-normal constraints and systems with no dependencies.

In dimension \(m\) an extreme ray has positive support of size \(s\le m+1\) and rank exactly \(s-1\) there. Otherwise a positive vector on that support could be perturbed in two opposite directions inside the dependence cone. Enumerate \(s-1\) coordinate columns and the alternating row-deletion determinants, with either common sign. Require all resulting weights to be positive and to annihilate *all* \(m\) columns. Size one uses weight one and zero normal. These divide-free tests recover every extreme ray including on singular angular charts.

For the two-dimensional root the weights thus have separate angular degree \(\le2d\); the weighted constant \(\lambda b=\lambda(B\tau+c)\) has degree \(\le3d\) and is affine in the translations. A pattern has no root if some such dependence has negative weight sum on the constants, or nonpositive sum when a strict row participates. Select a failing dependence for each candidate pattern, on both tags. Equivalently this is a finite disjunction of systems of mixed inequalities in the **same** six translations together with angular sign tests. This ordering does not allow a new translation for every pattern.

Apply the same criterion to a selected mixed system in dimension six. Cofactors have separate degree at most \(18d\); testing annihilation, support signs and the final scalar has degree at most \(21d\). On each quarter-circle chart use \(0\le z_i\le1\), a fixed quarter rotation, a fixed determinant sign, and \(((1-z_i^2)/(1+z_i^2),2z_i/(1+z_i^2))\). Clearing positive denominators gives degree at most \(42d\) separately in each of \(z_0,z_1,z_2\). Equality strata and endpoints have not been deleted. Polynomial degree is not the number of configurations. No scalar area variable occurs.

## 3. Near-coincident receivers: a physical area test stable under perturbation

Use the same rooted trees, now as a *library of explicit area tests*. Pick \(\rho>0\). Require each source disk of radius \(\rho\) centered at \(u_j\) to lie strictly inside \(S\). For each pair of sources choose a signed coordinate difference greater than \(2\rho\), ensuring disjointness. For every edge \(i\) of every such source choose either:
* the image center lies outside one fixed unit facet support of \(T\) by more than \(\rho\), so its whole disk misses \(T\); or
* its two coordinate differences from one of the \(p-1\) centers \(v_l\) have absolute value less than \(\rho/(4p)\).

The target centers need not lie inside \(T\), nor do the enlarged target disks have to be mutually disjoint. All genuine image area in \(T\) is in a union of at most \(p-1\) disks of radius at most \((1+1/(2p))\rho\) since \(\sqrt2<2\). Its area is at most
\[
 (p-1)(1+1/(2p))^2\pi\rho^2
   =\bigl(p-(3p+1)/(4p^2)\bigr)\pi\rho^2
   <p\pi\rho^2 .
\]
For \(p=1\) there are no possible receiver alternatives. This is a strict Borel area violation, not just a failure at individual points. Any strictly rim-clear point witness of §1 supplies this test on its own tree by making \(\rho\) sufficiently small: take a positive radius smaller than all source clearances and pair separations and all strict outside clearances. Equality with an incident receiver then satisfies the strict relative-error test. Since there are only finitely many strict inequalities, the area contradiction persists in a neighborhood of that pose, even if an equality between different rigid words at the root ceases to hold. Conversely a near-coincident disk certificate need *not* give a point-cardinality violation of the same rank at the perturbed pose.

The coefficient of \(\rho\) in every single row is a fixed number, independent of \(\Theta,\tau,x\): use the original unit normals, the fixed coordinate separation, and the fixed factor \(4p\). For a sign pattern, rewrite as lower and upper affine bounds on \(\rho\), including \(0<\rho\); pair every lower bound with every upper bound, with the correct strictness. This eliminates \(\rho\) with **no increase in the angular degree** (there are no variable denominators). If a side of the interval is unbounded it supplies no pair. Apply §2 to the remaining two-dimensional root and six translations. The same degree \(42(2k-1)\) describes exactly whether there is some translation choice avoiding this *specified sufficient area library*. This does not purport to rule out every possible polygonal area cut or to replace the physical constraints on connected materials.

## 4. Smaller ordinary templates through rank five

In the [plane-dense residual group](../ROUND-28.md), the [rank-five source peeling theorem](source_singleton_peeling_through_hall_rank_five.md) supplies a shorter alternative for ordinary group sites (not a replacement for §1 at singular points). Start with an inclusion-minimal deficiency of \(p\le5\). Remove a source \(u_1\) having only one remaining neighbor \(v_1\) and reserve that target, continuing until a sole isolated source remains. Minimality is inherited at each step: a proper deficient set in the reduced problem, augmented by the removed source, would have been proper and deficient before the step. In each current graph with more than one source the removal target has at least two incident sources, so \(v_j\) is also the image of some later \(u_{m(j)}\), \(m(j)>j\).

Conversely root at \(u_p=x\). Work backwards: choose the parent \(m(j)\) and two different labels \(a_j,b_j\), then set
\[
 v_j=f_{a_j}(u_{m(j)}),\qquad u_j=f_{b_j}^{-1}(v_j),\quad j=p-1,\dots,1.
\]
The labels differ since the sources are distinct and the isometries injective. Check the same distinctness and host predicates; every other allowed image of \(u_j\) must be one of \(v_1,\ldots,v_j\), and all allowed images of \(u_p\) must have been reserved. This is a valid Hall failure whenever the tests pass. Before splitting facet and signed-coordinate alternatives, at most \((p-1)!\,6^{p-1}\) lists are needed at that rank (31,104 at rank five). This completeness result concerns ordinary physical point witnesses in a plane-dense triple; the finite-rank algorithm for closed hosts in §§1–2 needs no such hypothesis. The independently checked [rank-two triangle–square control](triangle_square_all_two_point_hall_is_insufficient.md) and [rank-five/six sharp control](source_singleton_peeling_through_hall_rank_five.md) are not negated by either projection.

**Strategic use.** Search angular boxes or test a proposed regular-host obstruction using the smallest justified library; keep real-material crossing and disjoint-open-packet constraints when the geometric Hall library survives. A positive-radius disk cut refutes fractional area transport at that pose; an ordinary/closed point test or a surviving finite-rank test is not a construction of a dissection. The full triangle–square and general polygon cases remain open here.
