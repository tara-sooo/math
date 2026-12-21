# Common third-label mass bands for a rotation pair, and a three-pair Hall failure

There are two results here. For a fixed pair of allowed moves with rotational relative map, a finite angular window can force a definite amount of the *third* label in **both placements throughout a common open interval of radii**, independently of the third motion. This happens generically under the precise placement and angle hypotheses in §2. The three different pair constraints can charge the *same* unit mass budget; §§3–5 give an explicit strict two-way solid cover with three irrational relative rotations and full-plane translation closure that already fails this pooled finite test. These are necessary conditions or negative examples for full fractional transport, not a feasible dissection and not a complete elimination of the dense case.

## 1. A finite rotation-window lower bound

Normalize the source/target coordinates by one of the pair so the labels are \(1,g,h\), with g rotating through \(\theta\) about o. Reflecting h is allowed. For a supported fractional area allocation, let z and u be respectively the g- and h-label source densities, both between 0 and 1 and extended by zero outside their legal source regions. In the common plane,
\[
                  1_S-1_T=z-z\circ g^{-1}+u-u\circ h^{-1}.          \tag{1}
\]
At radius \(r>0\), use the angular Lebesgue measure \(d\phi\) (of total mass \(2\pi\)), and put \(f_r(\phi)=1_S(o+r e_\phi)-1_T(o+r e_\phi)\), \(d(r)=\int f_r\). Write \(u_S(r)=\int u(o+r e_\phi)\,d\phi\) and \(u_T(r)=\int u(h^{-1}(o+r e_\phi))\,d\phi\). These are angular masses; integrate against \(r\,dr\) for areas. Fubini applies to the *fractional* equations, with no assumption on how much area a closed frontier may have.

For any positive integer N define the finite host quantity
\[
 A_N(r)=\frac1N\int\left(\left|\sum_{j=0}^{N-1} f_r(\phi-j\theta)\right|-1\right)_+d\phi .
\]
Then at almost every r,
\[
       \min\{u_S(r),u_T(r)\}\ \ge\
                       \tfrac12\bigl(A_N(r)-|d(r)|\bigr)_+.        \tag{2}
\]
Indeed \(u_S-u_T=d\), and summing (1) along the window telescopes the bounded g density to a term of absolute value at most 1. Integrating the remaining nonnegative error bound gives \(N A_N\le N(u_S+u_T)\). The quantities on the right of (2) are continuous in \(r>0\): changes in the polygon indicators occur continuously in \(L^1(d\phi)\) by dominated convergence off the finite intersection of a circle with the polygonal boundaries. This holds also at tangencies and vertex radii, ignoring isolated angular values. Thus one strict inequality \(A_N(r_*)>|d(r_*)|\) gives a positive constant on a whole compact subinterval about \(r_*\). It forces **both** third-label masses there; the different source and target points on a circle need not be paired to one another. The bound contains no geometric or analytic input about h. For a specified radius, the finite angular partition consists of the rotated polygon/circle intersections, not samples.

## 2. A generic crossing radius really gives a strict finite window

Here are sufficient conditions that avoid an assumption that such a window happens to exist. Place two equal-area polygons so their boundary intersection is finite. Fix o such that

1. their maximum radii about o are different;
2. no two distinct points of \(\partial S\cap\partial T\) have the same radius about o;
3. the interiors of the two radial support intervals overlap.

For a placement with finitely many boundary intersections and no shared vertex, (1),(2) hold outside a finite union of perpendicular bisectors, so these are genuine generic conditions on o, not universal necessities. If the open radial supports do not overlap, the two radial-preserving labels carry no positive area; a sole remaining isometry cannot carry the full uniform masses of distinct regular hosts.

For a convex polygon its open radial support is an interval and its angular width is positive throughout that interval: whenever the interior meets both sides of a radius, an interior path crosses the circle at an interior point. Different maximum radii force \(d(r)\ne0\) on an interval. Equal areas give \(\int_0^\infty r d(r)\,dr=0\), so there exist two positive radii of opposite signs. Between them the union of the open radial supports has no gap. At an intervening zero \(r_*\) of the continuous d the two angular widths are therefore positive. They cannot be \(2\pi\): a closed convex host containing almost all of a circle contains that entire circle and its disk, so both widths would have agreed at every smaller radius, contrary to the earlier strict sign. Their common width is properly between 0 and \(2\pi\).

The two circle traces cannot agree up to angular null sets at \(r_*\). Otherwise the indicator of their common finite union of nontrivial arcs would have at least two distinct genuine jump endpoints on the circle, both in the boundaries of both hosts. This contradicts condition 2. Thus \(f_{r_*}\) is a nonconstant finite-jump step function of zero mean.

Choose such an \(r_*\) using only S,T,o. Except for a countable set of \(\theta\), the rotation is irrational and no two distinct jumps of \(f_{r_*}\) lie in the same rotation orbit (exclude the angles solving one of the finitely many endpoint-pair equalities after any nonzero integer iterate). The [bounded step-coboundary jump lemma, §2](../round-32/angular_endpoint_rim_balance.md#2-a-step-function-with-uniform-bounded-sums-has-zero-jump-in-each-rotation-orbit-class) then rules out a bounded transfer \(f_{r_*}=z-z\circ R_{-\theta}\): each orbit would have to have signed jump total zero. The cited one-dimensional implication does not require an actual finite planar orbit or an allocation on this exceptional circle.

There must be an N with \(A_N(r_*)>0\). Otherwise all its forward sums of every length would be bounded in absolute value by 1 on a common rotation-invariant conull set. Their bounded limsup \(Z(\phi)\) satisfies \(Z(\phi)=f_{r_*}(\phi)+Z(\phi-\theta)\) by reindexing the sums; contradiction. Thus (2), with \(d(r_*)=0\), gives an annulus of common positive radial burden fixed **before choosing h**. It also holds throughout a neighborhood of the test data when the finite-window inequality has strict margin, by the same \(L^1\) continuity in angles, pivot and nonsingular host placements. This generic statement fixes S,T,o *before* discarding countably many angles; it is not a claim that every angle or every pivot separately works. The scalar band does not by itself contradict arbitrary connected cores.

## 3. Pooling different pairs: the missing-label constraints share a source budget

For three original moves \(f_0,f_1,f_2\) and each omitted label k choose the cyclically ordered other two \(i=k+1,j=k+2\pmod3\). Put \(T_k=f_i^{-1}T\), \(g_k=f_i^{-1}f_j\), \(h_k=f_i^{-1}f_k\). If \(\mu_l=u_l\,dx\) are the single common source allocation, the k-th normalization gives
\[
 1_S-1_{T_k}=u_j-u_j\circ g_k^{-1}+u_k-u_k\circ h_k^{-1}
\]
on the common plane, almost everywhere. For any three Borel functions \(0\le\phi_k\le1\),
\[
 \sum_k\left[
       \int \phi_k(1_S-1_{T_k})-
       \int_S(\phi_k-\phi_k\circ g_k)_+
       \right]\ \le\ \int_S\max_k\phi_k.                          \tag{3}
\]
Indeed the first difference of u densities tests against
\((\phi_k(x)-\phi_k(g_k x))u_j(x)\), bounded by the subtracted positive allowance. Dropping the negative incoming term of the omitted label leaves at most \(\int\phi_k u_k\). Sum and use \(\sum_k u_k=1_S\). The same argument permits the maximum to range only over geometrically eligible labels at each point. This is a useful finite test even when the actual angles are irrational and the \(\phi_k\) were designed at a rational comparison pose. In particular it is not three independent uses of the full source area as capacity.

For the radial bounds (2) one can similarly choose any nonnegative bounded source and target shell weights \(w_{k,S},w_{k,T}\). For each rotational pair sum its verified common angular lower bound times \((w_{k,S}(r)+w_{k,T}(r))r\,dr\). A necessary upper bound is the integral over S of the largest eligible value
\(w_{k,S}(|x-o_k|)+w_{k,T}(|f_kx-z_k|)\), where \(o_k,z_k\) are the two pair coincidence pivots in the original charts. Indeed the two shell tests concern the same \(\mu_k\), the second pulled back by \(f_k\), and the k densities at x sum to one. The next example uses the finer angular phase cuts (3), retaining precisely which rooted phases require the mass instead of only their radial totals.

## 4. Exact three-pair obstruction at the comparison disk pose

Let B be the centered closed unit disk and \(n_i=(\cos(2\pi i/3),\sin(2\pi i/3))\). The comparison maps \(r_i^0\) are the reflections in \(n_i\cdot x=1/2\):
\[
 r_i^0 x=H_i^0 x+n_i,\qquad H_i^0=I-2n_i n_i^{T}.
\]
Use \(S=T=B\) only to design the tests. For each k the pair \(g_k^0=r_i^0r_j^0\) rotates through \(\pm2\pi/3\) about the intersection of the two mirror lines. Set
\[
 \eta_k(x)=\sum_{\ell=0}^{2}(1_B-1_{r_i^0 B})((g_k^0)^\ell x),
 \qquad \phi_k=1_{\{\eta_k>0\}} .
\]
These are fixed tests independent of the later perturbed hosts and moves. Each \(\phi_k\) is \(g_k^0\)-invariant, its discontinuities are contained in at most six unit circles, and its first term in (3) at the comparison pose is \(\tfrac13\int(\eta_k)_+\).

**Value of each charge.** Viewed from the k-th pivot, the centers of B and \(r_i^0B\) are both at distance 1 and their directions differ by \(\pi/3\) up to sign: for \(k=0\) the pivot is \((-1,0)\) and the two vectors are \((1,0)\) and \((1/2,\sqrt3/2)\); rotate for the other cases. At radius \(0<r<2\) the traces are arcs of halfwidth \(\beta=\arccos(r/2)\). On the phase circle of period \(L=2\pi/3\), their two three-orbit counts consist of the same constant background and an excess arc of length \(L\{3\beta/\pi\}\). The excess arcs are shifted by half the phase period. Their positive signed count difference therefore integrates over one phase period to \(L\,\mathrm{dist}(3\beta/\pi,\mathbb Z)\). Integrating in \(r\,dr\) gives
\[
 \frac13\int(\eta_k)_+
   =\frac{4\pi}{3}\int_0^{\pi/2}\sin(2\beta)\,
                       \mathrm{dist}(3\beta/\pi,\mathbb Z)\,d\beta
   =\pi/3 .
\]
For the last equality the three linear slopes of the distance function are \(3/\pi,-3/\pi,3/\pi\) on the intervals divided by \(\pi/6,\pi/3\). Integration by parts gives boundary contribution \(1/4\), and the integral against its derivative is zero since \(\sin(\pi/3)=\sin(2\pi/3)\).

**The common region cannot pay any of these charges.** For \(p=(-1/2,0)\), the two lists of squared distances to 0 of \((g_k^0)^\ell p\) and \(r_i^0(g_k^0)^\ell p\), respectively, are as follows (entries in units of \(1/4\)):
\[
\begin{array}{c|c|c}
 k&\text{three source tests}&\text{three reflected target tests}\\\hline
 0&1,7,7&3,3,9\\
 1&1,19,13&3,9,21\\
 2&1,13,19&9,3,21 .
\end{array}
\]
Substitute \(H_i^0 x+n_i\) above. Thus \((\eta_0,\eta_1,\eta_2)=(-1,0,0)\) at p. Every tested distance has clearance at least \(1-\sqrt3/2>1/10\) from 1. Since all words are isometries, the whole disk \(E=B(p,1/10)\) has all \(\phi_k=0\). The three left charges of (3) total \(\pi\), whereas their common right-hand budget is at most \(0.99\pi\). This joint failure is not obtained by comparing any one charge \(\pi/3\) to the whole unit disk. The comparison shapes are congruent and the comparison group is not the claimed dense example.

## 5. Explicit distinct regular hosts, strictly covered, with all three relative angles irrational

Now take centered regular polygons S and T of \(10^6\) and \(10^6+1\) sides, both of area \(\pi\), in any orientations. Put \(\kappa=10^{-9}\). Both contain the disk of radius \(1-\kappa\) and are contained in radius \(1+\kappa\): for \(x=\pi/n\), the apothem satisfies \(r_n^2=x/\tan x\ge\cos x\ge1-x^2/2\) and is at most 1, while \(R_n=r_n/\cos x\le1+x^2\) here. In particular \(E\subset S\).

Put
\[
 \epsilon=10^{-6},\quad \lambda=1-\epsilon,\quad
 \alpha=2\arctan(10^{-10}),\quad
 \tilde n_i=R_{\delta_i}n_i,\qquad (\delta_0,\delta_1,\delta_2)=(0,\alpha,-\alpha).
\]
Use the three actual reflections
\[
 r_i x=(I-2\tilde n_i\tilde n_i^T)x+\lambda\tilde n_i .
\]
Normalizing by any one reflection converts all three labels to direct isometries; none of their pair differences is a translation.

**Strict covers.** For the unrotated equilateral normals with the contracted offset \(\lambda\), every direction has some \(n_i\cdot p\ge|p|/2\). The best reflected norm squared is at most \(|p|^2+\lambda^2-\lambda|p|\), since it equals \(|p-\lambda n_i|^2\). Convexity in \(|p|\) on \([0,1+\kappa]\) bounds it by \(1-\epsilon+\epsilon^2+3\kappa\) (the value at 0 is smaller). Rotating the normals costs at most \((4|p|+\lambda)\alpha<6\alpha\) in norm: apply the triangle inequality to the two unit-vector projectors. Since \(\alpha<2\cdot10^{-10}\) and \(\epsilon^2+5\kappa+18\alpha<\epsilon\), the final norm is strictly less than \(1-\kappa\) (squaring the error costs at most \(18\alpha\)). This places at least one allowed image of every source point inside the target inner disk. The maps are involutions and the radial bounds apply to the other host too, giving the reverse strict cover.

**The same fixed tests still fail (3).** For each k, changing \(\int\phi_k(1_S-1_{r_i T})\) from its comparison value costs at most
\[
             8\pi\kappa+4\pi(\epsilon+\alpha).
\]
Indeed each host differs from B by at most the area \(4\pi\kappa\) of its enclosing annulus, and the two reflected unit disks have center distance at most \(\epsilon+\alpha\). Their symmetric difference is inside a unit-circle neighborhood of that width, of area at most \(4\pi(\epsilon+\alpha)\). Put \(\rho=\epsilon+17\alpha\). On \(|x|\le4\) any one map differs from \(r_i^0\) by at most \(\rho\). For \(x\in S\) the two-letter words then differ by at most \(2\rho\); the intermediate radius is below 4. A change between \(\phi_k(g_kx)\) and \(\phi_k(g_k^0x)=\phi_k(x)\) requires \(g_k^0x\) to lie in a \(2\rho\)-neighborhood of one of the six fixed unit circles. Hence the error allowance in (3) is at most \(48\pi\rho\) for each k. The three errors total less than \(0.001\pi\) with the displayed constants. Thus the left side of (3) is greater than \(0.999\pi\), but the right side is at most \(|S|-|E|=0.99\pi\). This is a genuine strictly covered fractional counter-*test*, not a feasible pose.

**Density and robustness.** The three pair angles are twice the corresponding differences of mirror directions: each is a rational multiple of \(2\pi\) plus a nonzero integer multiple of \(\alpha\). The latter is irrational modulo \(2\pi\): its cosine is rational in \((1/2,1)\), so if it came from a root of unity then twice its cosine would be a rational algebraic integer strictly between 1 and 2. The three mirrors are nonconcurrent: the three unit normals positively surround the origin (the angular gaps remain less than \(\pi\)), so some strictly positive combination is zero, whereas a common point would give the same positive scalar \(\lambda/2\) in all three normal equations. Thus two normalized nontrivial direct rotations have distinct centers; their commutator is a nonzero translation (rotations with distinct centers do not commute). Its conjugates by an irrational rotation fill a circle in translation closure and differences fill a disk, giving all plane translations. Fixed positive margins in the circle-area test and strict solid covers persist on an open pose neighborhood, by measure continuity of these finitely specified tests and compactness for the point covers. The explicit pose itself has the verified full density and no relative translation; irrationality is not asserted to be open for each angle.

Neither the window budget nor the explicit failed family decides the remaining general dense case. No verified fractional-feasible distinct-host pose, connected dissection, or completed Lean proof is claimed here.
