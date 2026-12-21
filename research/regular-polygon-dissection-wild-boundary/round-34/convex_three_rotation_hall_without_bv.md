# Three actual rotations, exact fractional Hall and no BV label: convex polygons with 12 versus 11 sides

**A genuine counterexample to automatic single-density BV regularization, not a counterexample to the regular-polygon dissection problem.** There exist distinct equal-area convex polygons \(S,T\), with precisely **12 and 11 sides**, and three specific allowed isometries (chosen from a full-measure family as below) for which measurable \(p_0,p_1,p_2\in[0,1]\) satisfy
\[
  p_0+p_1+p_2=1_S,\qquad
  p_0+p_1\circ R_\alpha^{-1}+p_2\circ R_\beta^{-1}=1_T \quad\text{a.e.}       \tag{1}
\]
Yet for **every** such fractional allocation **none** of the three densities is BV. Thus convexity, unequal side counts, unit capacities, original-map support and full (not merely finite-test) Hall feasibility do not suffice to select one BV label, even by minimizing over *all* measurable feasible allocations. There is also a congruent convex nine-gon version and a version with exactly the same host in both tags, with the identity then **not an allowed move** (§5). The masks are not regular polygons; the relative group is a group of rotations about a common center, so its planar translation subgroup is zero, not dense. No actual dissection into three connected regularized closed cores is asserted.

The construction upgrades the [R33 rank-two bounded angular divergence](../round-33/rank_two_bounded_divergence.md) to nonnegative, correctly supported, full-marginal densities. It does not obtain these capacities merely by adding constants to arbitrary large bounded divergences.

## 1. Set up the angular scales before choosing the polygons

Use normalized circle coordinates \(\mathbb R/\mathbb Z\); in the geometry below some angles are written in radians and rotations \(R_\alpha,R_\beta\) mean turns through \(2\pi\alpha,2\pi\beta\). Choose a pair with \(1,\alpha,\beta\) rationally independent and satisfying the simultaneous dyadic estimate of R33. Both hold on a single conull set. Write \(U_\alpha f(\theta)=f(\theta-\alpha)\) and
\[
   A_M=M^{-2}\sum_{0\le i,j<M}U_\alpha^i U_\beta^j.
\]
For every sufficiently large dyadic \(M\) and every angular interval \(I\),
\(\|A_M1_I-|I|\|_\infty\le C M^{-3/2}\) simultaneously. Essential norms suffice. In particular the same bound times a fixed constant holds for sums/differences of a fixed finite number of translated interval indicators after subtracting their means. The bound is independent of their endpoints or lengths. All angular deficit masks below have a uniformly bounded number of intervals: each of two convex polygons has at most 12 edges, hence at most 24 circle crossings, and Boolean combinations use at most the combined number of crossings (enlarge the constant also at exceptional radii).

Choose a sufficiently large dyadic \(N\), depending on that discrepancy constant and the uniform interval count, so that the tail bounds in §4 are smaller than the stated fixed slack. *Then* choose a rational angle \(\eta=\pi/M_0>0\) arbitrarily small. Require \(\eta<\pi/16\) and that the four angular windows of radius \(2\eta\) about the cardinal directions and all their shifts needed in the finite local patterns below do not meet one another except for identical center/shift. For example it suffices to separate centers \(k/4+i\alpha+j\beta\) for \(0\le k<4\), \(|i|,|j|\le 100N+100\), each measured modulo one, by more than \(4\eta/(2\pi)\). This finite set has no equal elements from different triples by rational independence; its positive minimum separation makes the choice possible. This does *not* assert separation of the infinitely many shifts.

## 2. Convex polygon masks

Let \(e_\theta=(\cos\theta,\sin\theta)\), and use the convex octagon
\[
 H=\bigcap_{k=0}^3\ \bigcap_{\sigma=\pm1}
       \{x:\langle x,e_{k\pi/2+\sigma\eta}\rangle\le1\}.
\]
At each cardinal direction it has a short tip \(p_s=s e_{k\pi/2}\), \(s=\sec\eta\); its four diagonal tips are longer. Put \(a=\eta/3\). To modify a selected short tip, use coordinates \((x,y)\) in which the positive \(x\)-axis is that cardinal direction, via a direct rotation. Add the half-planes with normals \(e_L,e_U\) through the same point \((\rho,0)\), where \(-\eta<L\le U<\eta\) and \(\rho<s\) is sufficiently close to \(s\), the same at every tip. Equivalently impose both \(x\le\rho-y\tan L\) and \(x\le\rho-y\tan U\). Thus the negative-\(y\) part uses only \(L\), the positive-\(y\) part only \(U\).

Use the following modifications, leaving western and southern tips unmodified:

| host | east \((L,U)\) | north \((L,U)\) |
|---|---|---|
| \(S\) | \((-a,0)\) | \((0,a)\) |
| \(T\) | \((-a,a)\) | \((0,0)\) |

At \(\rho=s\) all added normals lie strictly between the two incident old normals, so they support \(H\) at that one tip alone. As \(\rho\uparrow s\) the removed caps shrink to the tip. More explicitly the new lines strike just the adjacent old sides for \(\rho\) sufficiently close to \(s\), with their intersections before the perpendicular feet when moving down the sides away from the tip. The original side endpoints of each affected cap therefore have radii at most \(s\), as does its old tip; the cap lies in their convex hull, with the possible additional active vertex \((\rho,0)\) also inside that disk. By taking the cuts close enough, all changed points have \(1<|x|\le s\) and are in the small cardinal windows. Both new edges have positive length when \(L<U\), meeting at \((\rho,0)\), and one is added when \(L=U\). All eight old sides remain of positive length. Hence the two side counts are 12 and 11 and the polygons are noncongruent.

At every radius the two modifications agree on the negative halves of each window. On their positive halves the change \(0\leftrightarrow a\) is exchanged between east and north. Thus the *source-only* hole \(A_r=\{\theta:1_S(r,\theta)=0,\ 1_T(r,\theta)=1\}\) is a quarter-turn of the *target-only* hole \(B_r=\{\theta:1_T(r,\theta)=0,\ 1_S(r,\theta)=1\}\). In particular their angular measures agree exactly and the two hosts have equal area. Define the common holes \(C_r=\{\theta:1_S=1_T=0\}\). On \(1<r\le s\), all three hole types are contained in the four small cardinal windows: failure of one of the octagon inequalities requires angular distance \(<\arccos(1/r)\le\eta\) to its listed normal, which is itself within \(\eta\) of a cardinal direction. The cuts also lie in the windows. Outside that radial band the two hosts are identical, so use the identity label alone there. Boundary circles and polygonal sides are immaterial to the area marginals.

## 3. A local unit-capacity repair on the honeycomb

Fix an active radius and omit its subscript. Model the two generator shifts by source nodes \(S_z\) and target nodes \(T_z\), \(z=(i,j)\in\mathbb Z^2\). The three edges at \(S_z\) lead to \(T_z,T_{z+e_1},T_{z+e_2}\). Translation by \(z\) in this bookkeeping means rotating the actual angle by \(i\alpha+j\beta\). Start with value \(1/3\) on every edge. This lattice is only an index for finite translated formulas and the countable angle orbits; no continuum sets were sampled on a pixel grid.

**A single missing source node.** From \(S_0\) there are six nearest other source nodes \(S_v\) at two steps, \(v=\pm e_1,\pm e_2,\pm(e_1-e_2)\). Give each arm mass \(1/6\). Extend along the straight two-step source lattice ray to \(S_{L v}\), \(L=10N+10\). Then choose a uniform endpoint \(S_{Lv+(i,j)}\), \(0\le i,j<N\), reach it by first positive-\(e_1\) then positive-\(e_2\) source steps, and erase any loops in that finite walk. Alternate signs of the edge adjustment along each resulting simple path, beginning with minus at \(S_0\). Average over endpoints, and sum the six arms.

Every first edge loses exactly \(1/3\), so the missing node sends zero. All target sums are unchanged. Other source sums change only at the uniform endpoint boxes, with total addition one. On every non-root edge the absolute adjustment is at most \(1/6\). For details of the disjointness: from \(S_{k v}\) the intermediate target on a straight step is \(T_{kv+d(v)}\), where \(d=e_1\) for \(v=e_1,e_1-e_2\), \(d=e_2\) for \(v=e_2,-e_1+e_2\), and \(d=0\) for \(v=-e_1,-e_2\). Different rays share only their initial target in pairs and initial edge from \(S_0\). The six endpoint-box neighborhoods \(Lv+[-1,N+1]^2\) are pairwise disjoint and avoid the other five rays (in the maximum norm the distance from \(Lv\) to any of their continuous rays is at least \(L/2\)). Loop erasure cannot change the initial two steps and bounds the number of traversals of any edge by one in a given path. Thus each edge away from the initial three sees mass from at most one arm. A target-only hole uses the same construction under \(S_z\leftrightarrow T_{-z}\).

**A common missing pair \(S_0,T_0\).** Clear the five edges incident to the pair. Each of the four other endpoints needs \(1/3\) restored. Connect \(T_{1,0}\) to \(S_{0,-1}\) by each of the following edge-disjoint paths:
\[
\begin{split}
 &T_{1,0},S_{1,-1},T_{1,-1},S_{0,-1};\\
 &T_{1,0},S_{1,0},T_{2,0},S_{2,-1},T_{2,-1},S_{2,-2},T_{2,-2},
       S_{1,-2},T_{1,-2},S_{0,-2},T_{0,-1},S_{0,-1}.
\end{split}
\]
Alternate \(+1/6,-1/6,\ldots,+1/6\) on each. Apply their images under interchange of \(i,j\) for the other pair \(T_{0,1},S_{-1,0}\). The two original paths stay in \(i>j\), the swapped ones in \(i<j\). This exactly repairs the four neighbors, leaves other marginals unchanged, costs at most \(1/6\) on non-root edges, and creates no distant surplus.

Carry out these three finite patterns at **every angular point** of \(A,B,C\), respectively. Explicitly an edge-density adjustment is a finite sum of constants times translated indicators of those masks. For two different lattice-offset roots at one site the windows are disjoint by §1; at one root the three hole types are mutually exclusive. Thus no different defect patterns interfere within an orbit. The resulting edge functions \(b_i\) vanish on edges incident to holes and are at least \(1/6\) on every other edge. The source sums are \(1_S+P\), the target sums \(1_T+Q\). Here \(P\) is the six-box average of translates of \(1_A\), with each box weight \(1/6\), and \(Q\) the corresponding reflected-box average of \(1_B\). Both \(P,Q\) vanish at every hole of either tag and are bounded by \(1/(6N^2)\) by the same local separation. Values outside the active band do not use this background graph.

## 4. Small exact correction, including zero on every forbidden edge

In this paragraph \(U^z=U_\alpha^{z_1}U_\beta^{z_2}\). Every positive box is a translate of the averaging operator \(A_N\); the reflected coordinate box is also such a translate, since \(-\{0,\ldots,N-1\}^2=-(N-1)(1,1)+\{0,\ldots,N-1\}^2\). Thus
\[
                    Q-P=A_N F,\qquad \int F=0 ,
\]
where \(F\) is a signed weighted sum of six translates each of \(1_B\) and \(1_A\). Their angular masses agree. Its step complexity and sum of weights in absolute value are bounded uniformly over all radii and all choices of \(N\). For dyadic \(M\ge N\), §1 gives \(\|A_M F\|_\infty\le C' M^{-3/2}\) with a common \(C'\).

Use the [R33 telescoping identity](../round-33/rank_two_bounded_divergence.md#2-summable-rectangular-telescoping) starting at \(N\), not at 1:
\[
 A_NF=(I-U_\alpha) w_1+(I-U_\beta)w_2,\qquad
         \|w_i\|_\infty\le \sum_{M=N,2N,\ldots}(M/2) C'M^{-3/2}
                            \le C'' N^{-1/2}.
\]
The explicit summands are finite translates of the Borel mask functions, uniformly essentially summable on the active product of radius and angle. Choose measurable representatives (or define the sums where convergent and zero elsewhere); Fubini gives the desired area-a.e. identities. Put raw corrections \(c_1=w_1,c_2=w_2,c_0=-P-w_1-w_2\). Their source sum is \(-P\), and their target sum equals \(-P-(I-U_\alpha)w_1-(I-U_\beta)w_2=-Q\). The maximum of their three essential norms is \(\epsilon\le 2 C''N^{-1/2}+1/(6N^2)\). Choose \(N\) in §1 sufficiently large that \(5\epsilon<1/6\) independently of the subsequent \(\eta,\rho\).

These raw corrections have zero marginal at each missing node but might use its forbidden edges with opposite signs. Eliminate them locally, now regarding source-to-target edge corrections as signed flow (divergence is plus their sum at a source, minus the sum at a target). Drop all corrections incident to a missing cluster. Because the divergence there was zero, the total divergence to be restored on its neighboring terminals is zero. A single missing node has three neighbors. Connect one to each of the other two by the respective four-edge remainders of the elementary honeycomb hexagons through the missing node; these detours avoid it. For a common missing pair the four terminals are connected without the pair by the two three-edge paths of §3 and
\[
                           T_{1,0}, S_{1,0}, T_{1,1}, S_{0,1}, T_{0,1}.
\]
Route the signed terminal demands along a fixed spanning tree of the indicated local graph. Each terminal lost just one edge of size at most \(\epsilon\); hence a tree edge needs at most \(4\epsilon\), bounding the sum of absolute terminal imbalances on one side of its cut. Different missing clusters have disjoint detour neighborhoods. The resulting corrections have magnitude at most \(5\epsilon\) on all allowed edges, remain exactly zero on every forbidden edge, and keep both required marginals. This too is a finite translated rule per hole, applied to measurable functions. One can discard a single shift-invariant null set so that the row/column equations and bounds used in every local repair hold throughout its orbit.

Add these corrected values to \(b_i\). On normal edges they are at least \(1/6-5\epsilon>0\); edges incident to a missing node are zero. The two final marginals are exactly the indicator masks. In particular each density is also bounded by 1. Together with the identity assignment on the inactive radii, this proves (1). It is full fractional area transport and therefore all-depth geometric Hall, not a bounded signed-divergence calculation in place of transport. On almost every active radius and almost every starting angle, lifting to the entire countable orbit gives a fractional matching on the punctured honeycomb. Finite Hall in both tags and local finiteness give an abstract integral perfect matching on that orbit (matchings saturating each tag and bipartite Schröder–Bernstein, or compactness). No simultaneous measurable integral selection on all orbits is needed for (1), and no connected compact labels are produced.

## 5. Why no one label is BV; the same-host control

Use the [single-density angular/affine jump implication](affine_jump_currents.md#1-a-single-bv-density-forces-marked-affine-edge-balance). Its analytic input requires polygonal hosts and the three actual maps, not regularity of these particular hosts. For a directional test one can equivalently use the [R33 angular version](../round-33/single_bv_density_proof_draft.md). If any one \(p_i\) were BV, the odd signed outer-normal lengths of \(S,T\), summed on every orbit of the angular group, must agree. The group \(\mathbb Z\alpha+\mathbb Z\beta\bmod1\) contains no nontrivial rational angle. All actual host normals above have rational angular phase differences, since \(\eta=\pi/M_0,\ a=\eta/3\). The direction \(e_a\) is the new positive-half east normal in \(T\), with a nonzero side, and no side of \(S\) has normal \(+e_a\) or \(-e_a\). Nor has \(T\) a side normal \(-e_a\). Its angular orbit cannot include another different one of the listed rational directions. The signed lengths thus differ. No feasible allocation has even one BV label.

For an explicit **congruent polygonal control**, instead shave only the east short tip of \(H\) in \(S'\) by a single cardinal half-plane \(x_1\le\rho\), and only the north tip in \(T'\) by \(x_2\le\rho\). The same local construction works; the masks are convex nine-gons and \(T'=R_{1/4}S'\). The new \(+e_x\) side occurs only in \(S'\) and no compensating antipodal edge occurs, so single-density BV is again impossible. Postcomposing all three maps by \(R_{-1/4}\) puts **the very same** \(S'\) in both tags, with allowed moves \(R_{-1/4},R_{\alpha-1/4},R_{\beta-1/4}\). One must not add an identity move to that list; it would of course admit a trivial BV solution.

**Boundary of the result.** These are honest unit-capacity fractional allocations for three original isometries, not a dissection into compact cores, not different regular polygons, and not plane-dense relative translations. The radial profiles were made identical on purpose. Distinct equal-area regular hosts are already obstructed in the exactly common-center lane by their radial moments. Shifting a rotation center mixes radii, so the present proof cannot be transported to that lane by continuity alone. No numerical value or explicit decimal pair for the conull set of angles is asserted. The construction and exclusions are classical, not Lean-verified.
