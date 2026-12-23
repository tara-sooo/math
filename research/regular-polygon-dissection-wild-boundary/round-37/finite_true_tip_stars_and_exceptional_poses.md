# When one true tip is finite: exceptional regular-host poses and forced translational stars

**Statement and limits.** This concerns hypothetical three-regularized-core dissections of distinct equal-area regular \(n\)- and \(m\)-gons. All point components are **actual full tagged components**: their edges require incidence with the closed material in its correct placement. An abstract group word alone need not be legal. We allow reversing movers and make no assumption on boundary measure, length, smoothness, or local connectivity. We obtain an all-tip infinitude criterion for, in particular, the triangle–square case. This does **not** prove that case impossible.

Identify the two coordinate planes by normalizing one mover to the identity. Let \(G\) be the countable group of the two relative movers, \(\Lambda\) its linear image, and \(\zeta=\exp(2\pi i/n)\). Assume
\[
                         \gcd(n,2m)=1.                                      \tag{1}
\]
   
## 1. One physically finite source tip puts *all* source tips in one finite component

For a finite actual component \(O\), choose a common positive radius at every site, excluding all nonincident closed masks and giving each true host its exact angular sector. The sums of the sector areas in both tags agree: sum the core-supported fractional measures of Round 8 in the disks, pairing each incident material with its isometric image, and conversely. This works even when the realized holonomy at the finite component is infinite. Equivalently use [the fixed-radius Hall audit](strict_fixed_radius_hall_and_physical_theta.md). Counting \(a,b\) true source and target vertices of \(O\), all ordinary/interior sector angles are multiples of \(\pi\). The true angles give
\[
                 2a/n-2b/m\in\mathbb Z,\qquad n\mid a .
\]
Thus \(a>0\) implies \(a=n\). For \((3,4)\), \(a=3\) and \(b\) is even. This angle budget itself is already in [the vertex budget](vertex_leaf_budget_and_infinite_true_corners.md). Below we extract its consequences for the actual relative movers and the **entire** source star.

## 2. Fixed group, fixed scale: describe the exceptional source poses

Fix \(G\) in the given coordinate plane and the source side length \(s>0\); vary its center and orientation, as well as any compatible target. Three consecutive counterclockwise vertices \(p_0=p,p_1,p_2\) in a common component must be joined by some \(\gamma,\eta\in G\). Setting \(\omega=1+\zeta\), we need
\[
             \eta p-p=\omega(\gamma p-p),\qquad |\gamma p-p|=s.             \tag{2}
\]
The first side vector and \(p\) reconstruct the ordered regular host. The countable union over \(\gamma,\eta\) is explicitly stratified:

* Two translations require a first translation vector \(t\) of length \(s\), and a second \(\omega t\). The side direction is fixed and the source center unrestricted **in (2)**. For \(n=3\) these generate the correct triangular lattice. For \(n>3\) this condition only concerns the first three vertices.
* If only \(\gamma\) is a translation, the side direction is fixed; the second displacement equation either has one solution or none for direct \(\eta\), and for reversing \(\eta\) at most a line parallel to its axis.
* If \(\gamma\) reverses orientation, its displacement vector ranges along a straight line (the glide component along the axis is fixed). The norm equation permits at most two vectors. Each fixes the side direction and leaves at most one possible line of \(p\)'s parallel to the axis.
* If \(\gamma\) is a nonidentity direct rotation, the norm equation fixes a circle centered at its rotation center. The other equation is real-affine in \(p\): if not identically satisfied it has at most two solutions on the circle (at most one when both maps are direct). If identically satisfied, \(\eta\) must be direct and the multipliers satisfy \(v=1+\omega(u-1)\), \(|u|=|v|=1\). The two circles in the \(u\)-plane have different centers since \(\omega\ne0,1\). Their only intersections are \(u=1,\zeta\), which give \(v=1,\zeta^2\). Therefore \(u=\zeta\), and substituting the fixed center of \(\gamma\) shows \(\eta=\gamma^2\) with the same center. The source is centered at this order-\(n\) rotation center, with arbitrary orientation in (2).

Consequently the exceptional set is Haar-null in three-dimensional source pose space. For purely direct maps, removing the countable fixed-orientation translational planes and the countable pencils at order-\(n\) centers leaves only countably many *individual* exceptional poses. Reversals also allow the countable families of lines at fixed orientations above. On the complement all \(n\) source vertices have infinite **actual** full components, not necessarily distinct. We do not assert feasibility at any exceptional pose. The fixed group is an actual subgroup of the same common coordinate plane, not a group silently conjugated when the source pose changes.

## 3. A finite component with finite realized holonomy forces actual translation vectors

In the unoriented direction circle \(\mathbb R/\pi\mathbb Z\), let \(\Pi_S\) be the coset of \(\pi\mathbb Q/\pi\mathbb Z\) containing all true source edge directions. Put \(\Lambda_S=\{Q\in\Lambda:Q\Pi_S=\Pi_S\}\). If (1) holds, \(\Lambda_S=\{I\}\), and one source vertex has a finite actual component with finite **realized** linear holonomy, then \(G\) contains the pure translation by **every** difference of two true source vertices. This is much more restrictive than existence of rotations or glides taking the vertices to each other. It concerns transformations in \(G\), not legality on an entire piece.

To prove this, take at each site in that finite component the full finite family of realized charts from a common base. Every incident edge permutes the two associated frame sets. Take small common-radius disks as in §1. On each open angular cell of the pulled-back true host rays the sums of the framed true host indicators agree between the two tags: at a generic point in that cell avoiding the finitely many pulled-back owner frontiers there is a unique incident open owner at each included site, and forward and backward transport give a bijection. We need density of these sample points, not zero area of the true frontiers.

Differentiate the finite angular step functions and push the jumps to the unoriented direction circle. A plane or ordinary rim point contributes zero. At a true CCW polygon vertex, with the two successive unoriented edge lines \(L^-,L^+\), a chart with linear part \(Q\) contributes
\[
             \det(Q)\,[\delta_{Q^{-1}L^+}-\delta_{Q^{-1}L^-}].
\]
Restrict the equality to one rational-angle coset \(C\), and apply the additive map taking a finite integer sum of point masses to the sum in \(\mathbb R/\pi\mathbb Z\). The chart determinant cancels the possible sign reversal of the turning angle. Writing \(a_C,b_C\) for source and target **framed** vertex counts in \(C\), we have \(2a_C/n-2b_C/m\in\mathbb Z\), whence \(n\mid a_C\). This local direction identity is [Round 34, §2](../round-34/finite_vertex_budget_for_fixed_motion_angles.md).

Choose any \(C\) with a source occurrence. Two source charts counted there satisfy \(Q^{-1}\Pi_S=Q'^{-1}\Pi_S=C\), hence \(Q'Q^{-1}\in\Lambda_S\). Their linear parts therefore agree. The same base, physical position and linear part determine an affine chart uniquely: physical vertices are counted at most once in \(C\). Thus \(0<a_C\le n\), so \(a_C=n\). Comparing the chart at one vertex with that at any other produces an element of \(G\) with identity linear part and their exact difference vector as translation. No global angular finiteness is involved.

For \((3,4)\) the finite **physical pure tripod** in the corner first-hit alternative has trivial realized return frames: the full graph is a tree and every backtrack cancels as an isometry. If \(\Lambda_S=1\) and the correctly aligned/scaled triangular translation pair is absent, this excludes the pure-tripod alternative and leaves the straight-triple alternative. It does not exclude a straight triple.

## 4. A host-position independent arithmetic obstruction to *any* finite true tip

Use [Round 34, §1](../round-34/finite_vertex_budget_for_fixed_motion_angles.md): a genuine direct rotation is centered at zero; the nonzero translation part of the other generator is a positive real \(\beta\) in the chosen axes. Write \(u,v\) for the multipliers of the two linear parts (conjugated input allowed for the second). Put \(K=\mathbb Q(u,v)\), \(V=\beta K\). Conjugation preserves \(K\); all word offsets belong to \(V\) and \(V\) is \(G\)-invariant. This assertion is conditional on that normalization, not an assertion that a group of parallel translations has a rotation generator.

**All-tip criterion.** If in addition to (1) we have \(\zeta\notin K\) and \(\Lambda_S=\{I\}\), **all \(n\) true source vertices have infinite actual full components**, for every host center, scale, and placement satisfying these conditions.

For suppose one is finite. Its component contains all by §1. Three successive such vertices cannot all belong to \(V\), since dividing two nonzero differences would give \(1+\zeta\in K\). At a vertex outside \(V\) the ambient stabilizer has at most two elements: any nontrivial direct rotation \(z\mapsto az+t\) has center \(t/(1-a)\in V\), while two distinct reversals fixing that vertex would produce such a rotation. Base this same finite component there. The realized return frames are finite, so §3 applies. The prescribed translations between the three consecutive vertices would be in \(V\), again giving \(1+\zeta\in K\), a contradiction. In particular, for two algebraically independent direct angular multipliers the angle field is purely transcendental, with only rational algebraic constants, and the generated angular group is torsion-free. Hence this covers every source orientation in that lane (including the triangle). It does not say that all possible movers have such angles.

A supplementary conclusion for **all-direct** movers does not require \(\Lambda_S=\{I\}\). If \(\zeta\notin K\) and a source vertex is finite, then the source center and all its vertices belong to the countable set \(\beta K(\zeta)\). Represent the first three as \(p,p+A(\zeta-1),p+A(\zeta^2-1)\). Actual connecting direct words give
\[
 A(\zeta-1)=(u_1-1)p+t_1,\qquad A(\zeta^2-1)=(u_2-1)p+t_2,\quad
             u_i\in K,\ t_i\in\beta K.
\]
If \(u_1=u_2=1\), dividing the two translation vectors gives the impossible \(1+\zeta\in K\). Otherwise the system is nonsingular over \(K(\zeta)\): a singularity with \(u_1\ne1\) would give \((u_2-1)/(u_1-1)=1+\zeta\), and with \(u_1=1\) it requires \(u_2=1\). Consequently \(A,p,p-A\in\beta K(\zeta)\). This refinement needs no finite-holonomy direction argument.

**Not inferred.** The set of infinite physical components can be nonempty. Nothing above identifies them with bad-only components or declares a limiting word legal. These are necessary restrictions in the original wild-boundary problem, neither the full triangle–square theorem nor a Lean proof.
