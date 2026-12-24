# An arc-free continuum has only finitely many rigid placements in a physical seam

Let \(\Lambda_H\) be the actual closed material seam in either tagged plane of an unrestricted three-wild-core witness. No restriction is placed on the true full triples, on simultaneous badness, on the angles or translations, or on the connectedness, length or area of any frontier beyond the established core reduction. All frames in the statements below are **complete plane isometries**, not merely images or point evaluations.

**Theorem.** If a compact plane continuum \(D\) contains a nondegenerate subcontinuum having no topological arc, then
\[
        \{g\in E(2): gD\subset\Lambda_H\}
\]
is finite in either tag. In particular an arc-free continuum of positive diameter can never be a nonrepeating coherent packet. Indeed **every nondegenerate subcontinuum of every such packet contains an arc**. This is not an inference that hereditary decomposability implies the existence of an arc. That abstract implication is false. The use of motions and of the physical seam is essential.

More generally the finite-placement statement holds for a compact planar set \(F\) for which every compact subset of sufficiently small Euclidean diameter is nonseparating. In the dissection, every bounded component of the complement of such a subset would have to contain one of the three connected open materials in its entirety, even if the putative intersection of copies meets several material frontiers. We do not replace a frontier by an embedded graph or assign zero area to it.

## 1. Small displacements of an arc-free continuum must meet

We use the planar separation theorem proved in [small rigidly separated continua, §1](indecomposable_bodies_have_only_finitely_many_actual_seam_placements.md). It has no indecomposability assumption: if planar continua \(L_j\to L\) in Hausdorff distance and nonidentity \(s_j\to1\) in \(E(2)\) satisfy \(s_jL_j\cap L_j=\varnothing\), then there is a nonconstant linear coordinate on the plane, or a distance to one finite point, whose restriction to \(L\) is **monotone** (every nonempty fiber is connected). The restriction itself may be constant. For small translations the coordinate is perpendicular to the limiting displacement; for small rotations the levels are circles about the limiting center, or parallel lines if centers escape. The proof fills small gaps on the individual levels before passing to a limit; it does not assert that projection onto an arbitrary line or the bare Hausdorff limit of connected sections stays monotone.

A nondegenerate such \(L\) actually **contains a nondegenerate arc**. A connected fiber of positive diameter on a line or circle contains a closed arc. If every fiber is a point, the continuous restriction on the compact continuum is a homeomorphism onto a nondegenerate real interval. This includes the constant-coordinate case: there the unique fiber is all of \(L\).

Consequently for each fixed nondegenerate arc-free continuum \(P\) there is a neighborhood of the identity in which
\[
                          P\cap hP\ne\varnothing .
\]
More uniformly, if \(P\) is allowed to range over all subcontinua of a fixed compact arc-free continuum having diameter at least \(d>0\), the neighborhood may be chosen independently of \(P\). Otherwise take a subsequential Hausdorff limit of the failures and apply the same result. We need only the fixed-set version below.

## 2. Two persistent meetings consume the middle of an irreducible carrier

First take a nondegenerate arc-free continuum \(D\). We may work with an arbitrarily small positive-diameter subcontinuum: the component through \(x\) of its intersection with a small closed disk lies on the disk boundary somewhere, provided the original continuum also has a point outside the disk. This is the compact boundary-bumping theorem, and does not require local connectedness. In such a small body choose two distinct points \(a,b\) and a subcontinuum \(I\) irreducible between them (minimal among subcontinua containing both, by the nested intersection argument). Choose two disjoint closed disks about \(a,b\) with positive separation and with radii less than a third of \(|a-b|\). Their components in their intersections with \(I\) through the corresponding endpoints give nondegenerate disjoint compact connected sets \(P,Q\), respectively, by the same boundary-bumping argument. In particular
\[
                         V=I\setminus(P\cup Q)
\]
is relatively open and nonempty. In fact it contains infinitely many points: a continuum of positive diameter has no isolated point, so a nonempty relatively open subset cannot be finite.

If there are infinitely many frames with \(gD\subset F\), pass to different \(g_j\to g\); the placement set is compact since the linear parts are compact, the image of one point stays bounded, and \(F\) is closed. Write \(h_j=g^{-1}g_j\), nonidentity and direct for large \(j\). In the coordinates of \(g\), both \(I\) and \(h_jI\) are subsets of \(g^{-1}F\). Choose the diameter of \(I\) sufficiently small that for all large \(j\) every compact subset of \(I\cup h_jI\) is nonseparating. In a dissection this follows directly: a complementary component trapped in a tiny disk is open, hence meets one of the four connected open domains dense in the plane. That whole domain lies in the component. The unbounded exterior does not fit, nor does any of the three positive-diameter open interiors if the disk diameter is smaller than their minimum diameter. Every bounded complementary component of a subset of that disk is indeed contained in the disk. The proof for the abstract \(F\) uses its specified small-diameter property.

By §1, for all sufficiently large \(j\), both \(P\cap h_jP\) and \(Q\cap h_jQ\) are nonempty. The common set \(I\cap h_jI\) is then connected. For example apply compact Mayer–Vietoris in degree zero to \(I,h_jI\): each is connected and \(\check H^1(I\cup h_jI)=0\) by compact Alexander duality and nonseparation. A nonempty compactum with no reduced degree-zero Čech cohomology is connected. This step would be false for two arbitrary crossing continua in the plane.

Now \(P\cup(I\cap h_jI)\cup Q\) is a subcontinuum of \(I\) containing \(a,b\); it is all of \(I\). Also \(h_jP\cup(I\cap h_jI)\cup h_jQ=h_jI\), by its own irreducibility. Removing the respective end sets gives
\[
                          V\subset h_jI,\qquad h_j V\subset I .\tag{1}
\]
Most importantly, the relatively open domain \(V\) in the second inclusion is **the same for all** sufficiently large \(j\). There is no intersection of infinitely many open neighborhoods taken here.

## 3. A fixed relatively open middle converts the discrete displacements to a true arc

For clarity we detail the iteration of (1). Write \(h_j x=R_{\theta_j}x+t_j\) with signed \(\theta_j\to0\), \(t_j\to0\). Put \(s_j=\max(|\theta_j|,|t_j|)>0\). Passing to a subsequence gives \(\theta_j/s_j\to\omega\) and \(t_j/s_j\to v\) with \(\max(|\omega|,|v|)=1\). The nonzero infinitesimal rigid field
\[
                              X(x)=\omega J x+v
\]
has at most one zero. Here \(J\) is the counterclockwise quarter-turn. Choose \(x\in V\) with \(X(x)\ne0\); a closed disk about \(x\) of positive radius avoids \(P\cup Q\). The discrete maps \(h_j^{\lfloor t/s_j\rfloor}x\) converge on every fixed compact time interval, uniformly in \(t\ge0\), to the flow of \(X\) starting at \(x\):
\[
             R_{\omega t}x+\int_0^t R_{\omega u}v\,du .
\]
Indeed the exact translation term is \(\sum_{k<\lfloor t/s_j\rfloor}R_{k\theta_j}t_j\), a uniformly convergent Riemann sum; the linear part is \(R_{\lfloor t/s_j\rfloor\theta_j}\). Take \(t_0>0\) so small that the entire limiting path up to \(t_0\) stays in the interior of the chosen disk. For all large \(j\) the same is true of all intermediate integer iterates up to \(\lfloor t_0/s_j\rfloor\). Starting at \(x\in I\), membership in \(I\) at one iterate now puts it in \(V\), so (1) places its successor back in \(I\). Induction places every iterate in \(I\). Closedness forces the limiting flow segment into \(I\). By the choice of \(x\) it contains a nondegenerate straight or circular arc, a contradiction. This proves the theorem for arc-free \(D\). For any \(D\) containing an arc-free subcontinuum use the inclusion of the frame sets. The proof also prevents an infinite stabilizer from being counted inadvertently.

## 4. Actual consequences and limitations

A nonrepeating coherent word transporting a continuum of positive diameter has infinitely many distinct full frames in at least one tag (the two tags carry the actual alternating word). Its restrictions to a fixed subbody have exactly the same full frames. The theorem therefore gives the hereditary presence of arcs in those bodies, not necessarily arcwise connectedness, an intrinsic Peano structure, finite length, or a bound on their topological complexity.

Several previous hypotheses can now be removed:

* In [finite opposite triple, arbitrary Jordan arc](finite_opposite_triple_forces_circular_straight_or_arc_free_packet.md) and the [whole-carrier strengthening](a_coherent_arc_pins_the_entire_packet_to_a_line_or_circle.md), if one true full triple is finite, **every nondegenerate coherent body is contained entirely in one straight line or one circle**. The former arc-free third possibility does not exist; no accessibility, angular, or local-connectedness assumption is needed for this deletion. We are not claiming every true triple is a coherent packet.
* More strongly, if either true triple contains only countably many sites with physically infinite **bad-only** components, every nondegenerate coherent body is contained in one line or circle: otherwise it contains an arc by the present proof, and [the nonlinear-packet theorem](nonlinear_packets_force_physical_bad_infinitude_on_both_true_triples.md) gives uncountably many such sites at **each** tag. No finiteness is required of the remaining true triple. We do not assert actual infinity by counting ambient word frames alone.
* Without any cardinality hypothesis, every nonclassical coherent body (one not entirely in a line or circle) is now covered by the arc conclusion of that theorem: each true triple has uncountably many physically bad-infinite sites and at least one tag has positive one-dimensional Hausdorff measure in its simultaneously bad, physically bad-infinite locus.
* [Finite placement of indecomposables](indecomposable_bodies_have_only_finitely_many_actual_seam_placements.md) had a different extra conclusion: every point of an internal composant of a genuine indecomposable has a neighborhood of **uniformly bounded full actual frame orbits**, via all-or-nothing continuation of entire bodies. The above two-ended proof does **not** turn arc-free bodies into indecomposables or establish that neighborhood conclusion on an arbitrary decomposable body.

Neither nondegenerate arc-containing or arc-free finite-orbit triple islands, nor double/triple walls built out of genuine line segments or circular arcs, are excluded in general. This does not prove the four-component theorem or a Lean formalization.
