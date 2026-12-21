# No fixed probing rank: near-circular regular pairs can hide a genuine Hall failure to depth proportional to the squared side count

**Scope.** This is a limitation on a proposed universal proof strategy, not a feasible dissection or a counterexample. Let \(S,T\) be *any two* equal-area regular polygons with \(k=\min(n,m)\) sides in the smaller count. Normalize the common area to \(\pi\) and put their centers at the origin (the two charts can always be independently recentered). For any integer
\[
              1\le N\le k^2/480
\]
there are triples of rigid motions whose relative translation subgroup is dense in the plane, such that **every Hall test of at most \(N\) distinct sites passes, in each direction, on the entire closed hosts**. In fact every union of at most \(N\) Borel packets, each of diameter at most \(1/(120N)\), admits an injective (componentwise by one of the named motions) transport into the opposite host, regardless of the packet masses. Yet the same pose can be chosen to have **no fractional allocation**: a union of at most \(256N^2\) pairwise disjoint tiny open balls violates measurable Hall strictly. The configuration can be entirely direct with no equal pair of linear parts, and the result is stable in a (possibly very small) pose neighborhood, with full-plane density available within that neighborhood. These are actual distinct regular targets if \(n\ne m\); the result does not assert that every pose for those counts fails Hall. It is compatible with the explicit triangle exclusion and with the square's [two-site lower-order control](square_disk_requires_three_site_hall_tests.md).

The qualitative fact that there is no absolute finite cardinality cutoff was **already proved in [Round 30](../round-30/unbounded_hall_witness_depth.md)** for suitable successive polygons using a different long-chain construction; [its 12–13 fixture](../round-30/twelve_thirteen_hall_chain.md) used equiangular shifts for the singleton test. What is strengthened here is the explicit quadratic lower bound for **every prescribed pair of sufficiently many sides**, any relative polygon orientations, a common-motion chart for arbitrary small Borel packets and full word neighborhoods, robust dense perturbations with no pure one-step translation, and the accompanying quadratic upper bound in \(N\) for the number of test balls witnessing strict area failure. This note does not claim the earlier qualitative finding as new.

## 1. Local Hall chart for any two sets close to a disk

Write \(B_s\) for the closed central disk of radius \(s\). Suppose
\[
  B_{1-\epsilon}\subset S,T\subset B_{1+\epsilon},\qquad
  \delta=1/(12N),\qquad 0\le\epsilon\le\delta/10 .
\]
The hosts here need not be convex or polygons. Take unit vectors \(w_0,w_1,w_2\) equally spaced by 120 degrees in any angular phase; the model motions are \(x\mapsto x+\delta w_i\). Allow any actual rigid motions \(f_i\) differing from these translations on \(B_{1+\epsilon}\) by less than \(\delta/100\), and their inverses differing from \(x\mapsto x-\delta w_i\) on the same disk by less than \(\delta/100\). For example these conditions hold on an open neighborhood of the translation triple. Its displacement and the inverse displacement are then at most \(1.01\delta\) there.

Let \(C\) be any nonempty subset of either host of diameter at most \(11/60\). **A single motion in the appropriate direction sends all of \(C\) strictly into \(B_{1-\epsilon}\)**. If every \(x\in C\) has \(|x|<.9\), any motion works, since \(.9+1.01\delta<1-\epsilon\) for \(\delta\le1/12\). Otherwise choose \(x_0\in C\) with \(|x_0|\ge.9\). Among the three forward (or reverse) displacement directions pick \(w\) with \(w\cdot x_0\le-|x_0|/2\). For every \(x\in C\),
\[
  w\cdot x\le-.45+11/60=-4/15,\quad
  |x+\delta w|^2\le(1+\epsilon)^2-\tfrac{8}{15}\delta+\delta^2
                         <(1-\epsilon-.01\delta)^2 .
\]
Indeed the left-hand side minus the right is bounded above by
\(4\epsilon+.02\delta-(8/15)\delta+\delta^2<0\).
The motion error is absorbed. No boundary points were discarded.

Now take \(A=\bigcup_{j=1}^s A_j\subset S\) with \(s\le N\), \(\operatorname{diam} A_j\le\delta/10\); finite point tests have singleton packets. Join two packets when their set distance is \(\le2.1\delta\). In one connected component the diameter of the union is at most
\[
     2.1(s-1)\delta+s\,\delta/10\le2.2N\delta=11/60 .
\]
For nonclosed packets the same bound follows by approximating each infimum. Select one motion for that entire union by the chart just proved. Images coming from distinct graph components cannot coincide: their preimages are separated by more than \(2.1\delta\), and the sum of any two move lengths is at most \(2.02\delta\). This yields an actual injective piecewise-isometric partial assignment, with measurable pieces when the packets are Borel. It proves finite cardinal and packet-measure Hall on \(S\); negating the three equally spaced directions proves the assertion on \(T\). No bijection or jointly consistent assignment of *all* packets was constructed. More generally for any set whose point proximity components at scale \(2.1\delta\) have diameter \(\le 11/60\) the same argument applies; such components in a bounded plane set are relatively open and finite in number by positive-scale packing. In particular a global failure has genuine spatial extent, not just a crowded single local chart. Every subset in any one tag of an entire *actual legal graph ball of word radius \(N\)* has diameter at most \(2.02N\delta<11/60\), as the physical length of each legal step is at most \(1.01\delta\) after superposing the two centered charts. Hence every such subset passes Hall by one and the same motion, regardless of how many sites the ball has. This is word depth, not merely cut cardinality (a subcubic graph ball can have exponentially many sites).

## 2. Honest regular hosts satisfy the uniform annulus hypothesis

For any \(d\ge k\) write \(x=\pi/d\). The area-\(\pi\) regular circumradius and inradius are
\[
 R_d^2=2x/\sin(2x),\qquad r_d^2=x\cos x/\sin x .
\]
For \(k\ge10\), \(R_d<1+4/k^2\) and \(r_d>1-4/k^2\). Indeed set \(t=2x^2/3<.067\); \(\sin(2x)/(2x)\ge1-t\) and \((1-t)^{-1/2}\le1+.6t\) (square and multiply; the spare term is \(t(.2-.84t-.36t^2)>0\)). Also \(r_d\ge\sqrt{\cos x}\ge\sqrt{1-x^2/2}\ge1-.3x^2\), by squaring for \(x^2<.1\). Use \(\pi^2<10\). Thus \(\epsilon=4/k^2\) suffices, independently of the two polygon orientations. Since \(N\ge1,\ N\le k^2/480\), the hypothesis \(k\ge10\) is automatic and \(\epsilon\le1/(120N)=\delta/10\).

## 3. Make a genuine strict high-rank obstruction, without disturbing low-rank feasibility

We first choose the angular phase of the three *translation* vectors. Put \(t_i=\delta w_i\) and \(\Lambda=\mathbb Z(t_1-t_0)+\mathbb Z(t_2-t_0)\), a triangular lattice with minimum nonzero length \(\sqrt3\delta\). In particular \(t_0\notin\Lambda\): its coordinates in this basis are \((-1/3,-1/3)\). For a root \(z\) the finite lattice sites in the hosts are
\[
  X_z=(z+\Lambda)\cap S,\qquad
  Y_z=(z+t_0+\Lambda)\cap T .
\]
All legal forward images of \(X_z\) lie in \(Y_z\); the analogous reverse inclusion is immediate. The two integer counts as functions of \(z\) cannot agree throughout the generic plane if the phase is chosen outside a countable set. Here is a direct verification, avoiding any result about the minimum number of translations.

In the \(z\)-plane these counts are sums of indicators of lattice-translated polygons: boundaries consist of translates of the true sides of \(S\), or of the true sides of \(T-t_0\). The family is locally finite. Choose the phase so no two parallel supporting lines from the two sides of this comparison coincide, and no parallel supporting lines of distinct copies of the same polygon coincide. For prescribed parallel side choices and lattice indices, a coincidence is a scalar projection of a phase-rotated fixed vector onto a fixed normal, with a prescribed constant right side. The vector is nonzero for different same-tag translates, and also for every cross-tag comparison because \(t_0\notin\Lambda\). Each comparison removes at most two phases. In a single copy distinct support edges of the convex regular polygon do not have coincident supporting lines. Thus the countable avoidance suffices. On an ordinary point of a side of \(S\) avoiding intersections with the finitely many other transverse edges in a neighborhood, the source count jumps by one and the target count does not jump. There is consequently a generic open region with unequal counts. Choose \(z\) there off all boundary translates. The larger side's *whole finite fiber*, denoted \(X\), has more sites than the other side's fiber \(Y\). Their ordered roles may be reversed. An upper bound for either count is \(256N^2\): pack disjoint open disks of radius \(\sqrt3\delta/2\) centered on the underlying lattice sites of a single host inside \(B_{1+\epsilon+\sqrt3\delta/2}\). The area ratio is \((1+2(1+\epsilon)/(\sqrt3\delta))^2<(16N)^2\). Since all rank-\(N\) tests already pass, \(|X|>N\).

At the chosen root every site is strictly off the two true boundaries. For sufficiently small \(\eta>0\), disjoint source (or reverse) disks of radius \(\eta\) about the sites of \(X\) are inside the honest host. For each disk, every original allowed motion sends it to the identical-radius disk about a site of \(Y\); every disallowed motion sends it strictly outside the other host. Shrink \(\eta\) also to have \(2\eta\le\delta/10\). Choose any \(\kappa>0\) with \((1+\kappa)^2|Y|<|X|\) (the case \(Y=\varnothing\) is even simpler). These are finitely many strict conditions. For all sufficiently small perturbations of the three motions, the disallowed images still miss the host, and the allowable images stay in the disks of radius \((1+\kappa)\eta\) around \(Y\). The possible receiving area is strictly smaller than the area of the demand disks. This is a strict measurable Hall obstruction for the perturbed fixed motion triple and hence rules out even fractional allocation. We do **not** assume the exact coincidences of the lattice centers persist after perturbation or assert a cardinal obstruction of the same rank on the perturbed graph. Only the strict *area* inequality is used there. [Round 30's measured finite Hall equivalence](../round-30/measured_hall_hyperfinite.md) does additionally imply existence of *some* finite cardinality witness in perturbed positive-area orbit components; it supplies no matching upper bound on the number of sites of that witness. Conversely the uniform partial-assignment inequalities of §1 hold for an entire neighborhood of the original triple. We retain both conclusions simultaneously.

## 4. Put the examples inside the actual dense angular regime

Within that same arbitrarily small pose neighborhood take, for instance,
\(f_i(z)=e^{\mathrm i\theta_i}z+t_i\), with \(\theta_0=0\) and tiny distinct nonzero \(\theta_1,\theta_2\), one an irrational multiple of \(\pi\). The two relative rotations \(f_0^{-1}f_j\) have different centers. Indeed equality would give
\((t_1-t_0)/(t_2-t_0)=(1-e^{\mathrm i\theta_1})/(1-e^{\mathrm i\theta_2})\): the left-hand argument is \(\pm\pi/3\), while the right is congruent to \((\theta_1-\theta_2)/2\) modulo \(\pi\). The relative rotations do not commute; their commutator is a nonzero translation. Its conjugates by the irrational rotation give a dense circle of translation vectors in the closure. Differences of that circle fill a disk about zero, and an additive subgroup containing such a disk is the full plane. Thus the relative translation subgroup is dense, with no pure translation among the pairwise one-step differences. The two angular phases can even be chosen algebraically independent over the algebraic numbers: a nonzero complex polynomial cannot vanish identically on a product of two open unit-circle arcs, so countably many zero loci can be avoided there. This optional observation is not needed for the bound.

## Meaning for the main problem

The explicit [triangle calculation](triangle_regular_explicit_rank_two.md) excludes a whole family by rank at most two. The comparable large regular polygons above have actual dense poses passing every prescribed rank \(N\) locally (even the stronger small-packet tests) yet failing global fractional Hall. A universal fixed-rank one- or two-disk sieve therefore cannot on its own prove the requested all-count lower bound. Higher-rank geometry, genuinely global transport, or the connected regularized-cores hypothesis can still be decisive. No step here assumes finite boundary length, null seams, or local connectedness of arbitrary pieces. No new positive equidecomposition or formalized main theorem is claimed.
