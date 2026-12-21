# A two-tag omega-defect identity and the forced inward bank

**Paper result; no bound of four is claimed.** Use the regularized three-core model in the two placements $S,T$, with $U_i^s$ the connected open interior and $A_i^s=\overline{U_i^s}$ the closed core. Write $U_0^s$ for the open exterior of the host. Neither a null boundary nor genericity is assumed; reflected motions are allowed.

### 1. Equality in the entire body plane

Let an infinite word have alternating tags at times $r$, consecutive full Euclidean frames $g_r$, and label $l_r$ on the edge from $r$ to $r+1$. Thus $g_{r+1}$ is left-composition by the appropriate label isometry, which carries its open core exactly to its partner. Assume passing labels $l_{r-1},l_r$ are different and the frames are precompact, as on a nonbacktracking actual ray with a bounded physical anchor. For each tag $s$, take the compact omega-limit $\Omega_s$ of $(g_r,l_{r-1},l_r)$ at that tag. Keep the two chronological labels $a,b$ in order; let $k(a,b)$ be the unused material. Put
$$
 E_s=\bigcup_{(g,a,b)\in\Omega_s}
    g^{-1}(\overline{U_0^s}\cup A^s_{k(a,b)}).
$$
These sets are closed by compactness of the frame/label parameter.

**Theorem.** $E_S=E_T$.

The countable union of pullbacks of all actual material frontiers and host rims by the actual frames is meagre. At each body point $z$ off this union exactly one open material or the open exterior occurs in each placement of $z$. Let $x_r(z)$ indicate open membership in the material of edge $l_r$ at its source; exact transport gives the same membership at its destination. At a node put $q_r=1-x_{r-1}-x_r$. The passing labels differ, so $q_r$ is the $0,1$ indicator of the unused open material or exterior. Now
$$
 q_{2j}-q_{2j+1}=x_{2j+1}-x_{2j-1}.
$$
Hence matching sums of deficits on the two tags differ by at most one. Infinitely many deficits on one tag force infinitely many on the other, at the same body point.

For a cluster $(g,a,b)$ of the source tag, if $gz$ is in its unused open material or exterior, this membership persists on a neighborhood of $z$ on infinitely many actual frames with this pair. At every generic point of that neighborhood the other tag therefore has infinitely many deficits; a convergent subsequence gives membership in its closed set $E_T$. Generic points are dense and $E_T$ is closed. Taking the closure of each source open defect gives the indicated closed defect, by regular closedness. Thus $E_S\subset E_T$, and the reverse follows symmetrically.

### 2. Recurrence in each tag of the same actual ray

The [full-frame collision lemma](frame_collision_and_corners.md) gives a frame approached by two different unordered passing pairs in one tag of a physical nonrepeating ray in an all-non-Jordan witness. Otherwise disjoint compact pair clusters plus equal entering labels propagate close late frames with identical exits forever. The resulting eventual period is excluded: translations and nontrivial glides are unbounded; finite order repeats the anchor; infinite-order rotation gives a circle in a fixed wild frontier, or repeats its center. A nondegenerate coherent set also supplies a point away from a rotation center. At a collision the two pairs put the entire coherent set in all three closed frontiers. Here a coherent compact $C$ means its actual frame images lie in both passing frontiers throughout the ray.

In particular every $y\in C$ (or just the physical anchor for a point-ray) lies in both omega defect sets. In **each** tag some limit frame sends $y$ either to its true rim or to its full triple: all cluster positions are in the host and in the two passing frontiers. This concerns each individual ray and does not assert any visit to the rim or a common opposite-tag limit frame for different $y$. For an infinite actual component of $y$, its limit sites remain infinite by the finite-component saturated-neighborhood lemma [R34](finite_orbit_accumulation_and_coherent_carriers.md). Thus a tag with no infinite rim sites must supply a genuine infinite triple there.

### 3. Remove the exterior by the convex hull

Suppose $C$ is noncollinear and put $D=\operatorname{conv}C$. Every cluster sends $D$ into its convex host; the open set $\operatorname{int}D$ maps into its open interior. No exterior defect can contribute there.

Fix $y\in C$. Suppose no $T$ cluster sends $y$ to a triple. All $T$ cluster unused materials then miss the image of $y$, since the two passing closed owners are present. By compactness there is a uniform $r>0$ such that every such unused material misses its frame image of $B(y,r)$. Thus $B(y,r)\cap\operatorname{int}D$ is disjoint from $E_T=E_S$. At any $S$ collision frame $g$ of pairs $\{i,j\},\{i,k\}$ this implies
$$
  g[B(y,r)\cap\operatorname{int}D]\subset U_i^S.
$$
Indeed its open image misses both other closed cores and is inside the host. Thus to avoid a true opposite-tag triple, the hull-inward region must be a genuine singleton of the **common collision label**. Along the interior of a supporting side this gives a half-disk, at a polygonal convex vertex the inward sector, upon shrinking. Shared inward material, or a different inward singleton color, forces a genuine $T$ triple at $y$, with no rim substitute. The roles of the tags are interchangeable.

Also, if the cluster linear parts cannot carry the direction of a side about its interior point $y$ to any true $T$ side direction, it cannot land on the $T$ rim: a two-sided segment about it lies inside the convex host. Thus section 2 forces a true $T$ triple there. With a finite linear group this is a finite direction comparison, not an assumption of generic realized dissections.

### 4. An unambiguous global time parity, or genuine triples in both tags

Let $W=\mathbb R^2\setminus E_S=\mathbb R^2\setminus E_T$. Suppose the word is not eventually periodic. If $W$ is nonempty, one time parity is forced on all of $W$. Either the **outgoing** label of every $S$ limit frame and the **incoming** label of every $T$ limit frame are unique, or the roles are reversed. The entire image of $W$ at each limit frame lies in that frame's designated open material.

Indeed, for any ball $\overline B\subset W$, uniformly for all late frames its image avoids the closed exterior and unused closed material; otherwise take a cluster. Generic body points of $B$ then satisfy $x_{r-1}+x_r=1$ at every late step. At one fixed sufficiently late $S$ node the two open materials cut $B$ into two open sets with dense union, on each of which the generic points have one fixed phase forever. If any nonempty such open region selects the $S$-to-$T$ edges, outgoing labels at each $S$ limit frame are unique: otherwise by generic density and closedness the same frame image of this open region is in two different closed cores, which have disjoint interiors. At $T$ frames this proves uniqueness of the incoming labels. A nonempty open region of the opposite phase gives reversed constraints. If both phases occur somewhere, even in different balls, all outgoing labels at either tag are unique. Their compact cluster sets at each tag for different labels are then disjoint. Two sufficiently close late frames at that tag have the same output, and the isometric left action keeps them close, hence all later outputs coincide. Bounded-frame recurrence gives an eventually periodic word, contrary to hypothesis. Therefore there is just one global phase. Passing to closed cores at limit frames and using that $W$ is open gives the assertion. The designated label is locally constant on each tagged compact frame set; the designated matching of the two frame sets is a homeomorphism, piecewise left isometry, with inverse given by the designated incoming label. The other edges need not be deterministic.

If both uniqueness alternatives are precluded by collisions, then $W$ is empty. For a noncollinear coherent $C$, each $z\in\operatorname{int}D$ then has an unused-material cluster in **each** tag since exterior is impossible there. Let $z$ approach any $y\in C$ and take a convergent cluster subsequence. The two passing closed frontiers are present at $y$ and the unused material survives in the limit. Thus **every** $y\in C$ has a genuine triple omega-limit in both tags, still without claiming one common frame for all $y$.

The one-active-parity alternative and the global exclusion remain open.