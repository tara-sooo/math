# Two irreducibility tests for common wild support, including infinitely branching trees

These results continue [the parity and crystallization argument](common_bad_support_crystallization.md). Let $B$ be the common nonempty closed bad locus of the three target labels in a hypothetical distinct-host three-core witness, and $D$ the source union of the three closed bad loci. No condition is imposed on triple badness at the source. Then:

1. $B$ cannot be a single **dendrite**, equivalently a nonempty connected locally connected set in this setting. It may be infinitely branched or of infinite length.
2. Write $B$ as its at most three components, as in the preceding note. No component of **maximum** rigidly invariant strictly inclusion-increasing weight can be an **indecomposable continuum**. In particular $B$ cannot be a single indecomposable continuum, however wild. More generally one can choose *any* such weight for which the component in question is a maximizer; ties are allowed.

These are exclusions of actual one-sided profiles, not merely boundary-cover tests and not the four-component theorem. The signed rim defect may vanish, and the rigid motions may reverse orientation.

## 1. An invariant weight

For compact nonempty $J\subset\mathbb R^2$ use
\[
 w(J)=\int_0^\infty e^{-r}|J+\overline{B}(0,r)|\,dr-
             \int_0^\infty e^{-r}\pi r^2\,dr .
\]
The weight is isometry invariant and strictly increasing under strict compact inclusion: for a point of the larger set a positive distance from the smaller, a whole disk about that point is newly covered at every sufficiently small positive radius. It is Hausdorff continuous. Indeed if $d_H(J_n,J)\to0$, for fixed $r>0$ sandwich parallel sets between those of $J$ at radii $r\pm d_H$; their areas converge for almost all $r$ by monotonicity of the parallel-area function. All the sets lie in one fixed bounding disk before enlargement; its enlarged area times $e^{-r}$ is integrable. Dominated convergence applies. Singletons have weight zero.

## 2. A weighted center for an arbitrary compact dendrite

For $x,y$ in a dendrite $E$ write $[x,y]_E$ for its unique embedded connecting arc (a point if $x=y$). Each subcontinuum of $E$ contains these arcs between its own points. The arc is Hausdorff continuous in its endpoints: by uniform local connectedness, near endpoints can be connected to the original endpoints by arcs of arbitrarily small diameter. By unique arcs, each of the two endpoint-to-endpoint arcs is contained in the other enlarged by the two short connectors. These standard tree facts use compact local connectedness, not rectifiability.

Set
\[
 R_E(p)=\max_{x\in E} w([p,x]_E),\qquad r(E)=\min_{p\in E}R_E(p).
\]
Continuity and compactness give the maximum, minimum and continuity of $R_E$. Its minimizer $o(E)$ is unique. For if $p\ne q$ both minimize, take $z$ in the relative interior of $[p,q]_E$. For each $x$, $[z,x]_E$ is a **proper** subset of at least one of $[p,x]_E,[q,x]_E$ (separate the two directions from $z$ towards $p,q$). Hence its weight is strictly less than $r(E)$ for every $x$. The maximum in $x$ is attained, contradicting minimality. The definition transports under every ambient Euclidean isometry. A singleton gives the same definition.

**Double-cover center lemma.** Suppose three compact subdendrites $C_1,C_2,C_3$ of a compact dendrite $D$ cover $D$ at least twice at every point, and $r(C_1)=r(C_2)=r(C_3)=r$. Then their three centers coincide.

For $x\in D$ let $H_x=\{p\in D:w([p,x]_D)\le r\}$. It is compact and contains every subarc from $x$ to one of its points, hence is a connected subtree. Any two $x,y$ have a common owner $i$ because each has at least two of three owners. Both subarcs from $o(C_i)$ to $x,y$ lie inside $C_i$; thus $H_x,H_y$ meet. Subtrees of a dendrite satisfy finite Helly: one may take witnesses for finitely many pair intersections, join them in the finite tree they span, and use the finite-tree Helly property there (root the tree and choose a subtree with deepest first point). Compactness now gives a point $p$ in **all** $H_x$.

If $p$ were outside some $C_i$, let $q$ be its gate in $C_i$, the first point of $C_i$ reached on the arc to any of its points. The gate is independent of that point by the unique-arc property and arc-convexity of $C_i$. For every $x\in C_i$, $[q,x]$ is a proper subarc of $[p,x]$, hence $w([q,x])<r$. Compactness and continuity in $x$ again give a strict improvement, impossible. Thus $p\in C_i$ for every $i$ and minimizes each of the three functionals. Uniqueness proves the lemma.

Now, if the common target support $B$ is a dendrite, the source copies $C_i=f_i^{-1}B$ are three congruent dendrites. Their union $D$ is connected by double bad coverage: two disjoint connected components of this finite union would each require at least two whole constituent copies. A connected finite union of compact locally connected continua is locally connected (or join their Peano parametrizations at the finitely many necessary intersection witnesses). Its only possible Jordan curve from [R16 §1](../round-16/slit_contact_dynamics.md) is the whole true rim, excluded by [the existence of an exclusive source point](../round-34/both_hosts_exclusive.md) and double bad coverage. Thus $D$ is itself a dendrite, and the lemma applies. The three $f_i$ carry the common source center to the same target center $o(B)$. Their normalized group fixes a point, impossible. Any connected locally connected common $B$ is a dendrite to start with since it lies in a non-Jordan cofrontier containing no Jordan curve.

The argument is *not* applied to arbitrary dendroids: continuity of connecting arcs can fail without local connectedness. Nor does it say a common subdendrite of three larger supports is impossible.

## 3. Maximum indecomposable components must be shared whole

Choose a component $C$ of the target $B$ of maximal weight, and suppose it is indecomposable. Let its rigid congruence type occur $d\in\{1,2,3\}$ times among the target components. For each tag and label these bad components are proper subcontinua of their cofrontiers: in the target each lies in the full three-core contact, which cannot contain any one whole cofrontier ([R34 §1](../round-34/intrinsic_layers_and_triple_axes.md)); transfer by the original material map. Hence they are nonseparating, as is every proper compact subset of such a cofrontier.

Take a source component $C'$ of the chosen type for label $i$. It is covered by the finitely many components $E$ of the other two bad sets, by double coverage. Each $C'\cap E$ has at most four components. Indeed $C',E$ individually are nonseparating plane continua, whereas the open complement of $C'\cup E$ in the sphere has at most four connected components: each meets one of the four connected open colors (exterior or one material interior) by density; each such color lies in a single component. When the intersection is nonempty, reduced Čech Mayer–Vietoris and Alexander duality give exactly the number of complementary components of $C'\cup E$ for the number of components of $C'\cap E$. Use the same field coefficients and the elementary compact-quasicomponent counting as in the [R14 ledger](../round-14/finite_contact_ledger.md).

An indecomposable continuum cannot be a union of finitely many proper subcontinua. For example in any finite presentation take a minimal subcover; its finite intersection graph is connected. A leaf of a spanning tree leaves a connected union of the other sets, so a minimal cover of size at least two gives a decomposition into two proper subcontinua. Applying this to the components of the intersections gives $C'\subset E$ for some other material. Strict inclusion would raise the weight beyond its maximum. Consequently $C'=E$. Every physical source copy of this component type, as a material component, occurs in two or all three labels. Two different such physical copies are disjoint: their two-or-more-element label sets intersect, and different components of one label are disjoint.

The same proof of simultaneous sharing for a rigid **test subcontinuum** has a useful special case requiring no maximizing weight. If an indecomposable continuum has precisely one rigidly congruent copy *as a subset of* the common $B$ (different isometries giving the same subset count only once), each source label contains its one copy. The same finite-intersections proof with the test continuum shows that it belongs wholly to a second label. Thus all three copies coincide and furnish a fixed nonempty compact set after normalization. We need not assume this uniqueness for the maximum-component theorem.

## 4. Counting two- and three-label copies; the four-point case

Let $a$ be the number of source physical copies of the chosen type with three labels. Each label then has $d-a$ two-label occurrences left; the three source pair counts must be equal to $(d-a)/2$. Therefore:

* For $d=1$, necessarily $a=1$.
* For $d=2$, $a=2$ or $a=0$.
* For $d=3$, $a=3$ or $a=1$.

When $a=d$, all three source labels have exactly the same union of the copies; their three motions send it to the same target union. The normalized group preserves a nonempty compact set, impossible for dense translations. If $d=2,a=0$, there are three pair occurrences. Exactly as in [the circle-center lemma and triangular-lattice proof](common_bad_support_crystallization.md), the distinct centers of the three disjoint congruent continua in the source form the vertices of an equilateral triangle, and the normalized group preserves its lattice. This too is impossible.

Finally let $d=3,a=1$. In the source let $O$ be the smallest-enclosing-disk center of the triply shared copy, and $A,B',C$ the centers of the three doubly shared copies. All four points are distinct by the disjoint-congruent-continuum circle-center lemma in the preceding note. Each of $OAB',OB'C,OCA$ is isometric, as a three-point set, to the same target triple of centers.

Write $r_A,r_{B'},r_C$ for the distances from $O$; write $s_{AB'},s_{B'C},s_{CA}$ for the remaining distances. If all three $r$'s are equal and positive, congruence gives all three $s$'s equal. Thus $A,B',C$ form an equilateral triangle and $O$ is their circumcenter. In each of the three triples, $O$ is the unique vertex with both incident sides of length $r$ (the other side is $\sqrt3r$), so all three motions take $O$ to the same target point.

Otherwise opposite edges have equal lengths:
\[
 s_{AB'}=r_C,\qquad s_{B'C}=r_A,\qquad s_{CA}=r_{B'}.
\]
To check this, subtract the common edge length $r_A$ from the equal multisets of the two triples containing $O,A$. This gives $\{r_{B'},s_{AB'}\}=\{r_C,s_{CA}\}$, with cyclic versions. If the three $r$'s differ, each comparison is forced. If just two coincide, the two comparisons involving the unequal pair force all three identities. This also covers the possibility that a triple was initially collinear.

A planar four-point configuration with distinct vertices and equal opposite distances is a rectangle. Translate the centroid to zero and write the vertices in the Hadamard form $u+v+w,u-v-w,-u+v-w,-u-v+w$ using the three signed averages. Each opposite-length identity kills the scalar product of a different pair of $u,v,w$. In the plane the three are pairwise orthogonal only if at least one is zero; two zero would give repeated vertices. The four points are therefore the four corners $\pm u'\pm v'$ of a nondegenerate rectangle with perpendicular nonzero $u',v'$. Each triple of corners of a rectangle uniquely determines the missing fourth, via the right angle and the parallelogram rule. The three motions consequently send the whole source rectangle to the same target four-point set. Their normalized group preserves a finite set, again impossible. This completes the proof in all cases.

**Scope.** The component-count input is a theorem about equal entire bad supports in one tag, not about a subset of the triple. A general common bad continuum may be neither a dendrite nor indecomposable and may lack a unique indecomposable test subset. Multiple common dendrite components are not covered by the single-dendrite conclusion. No Lean formalization is asserted.