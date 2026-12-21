# A label suppressed on both rims forces an actual corner coincidence

**An independent two-hull obstruction, valid for every pair of different
equal-area regular polygons and arbitrary three plane isometries.**
Write \(A_i=\overline{U_i}\) for the regularized source cores, with
nonempty connected disjoint open interiors, and \(f_i A_i\) for the
target cores. Suppose a label \(k\) has *no exclusive point on either
true rim*. Then for some **other** material \(i\ne k\) there is a true
source vertex \(v\in A_i\) such that \(f_i v\) is a true target vertex,
and the source outward normal cone at \(v\) and the pulled-back target
outward normal cone at \(f_i v\) overlap on an interval of **positive
angle**. In particular, if no material has any such actual vertex
coincidence, every one of the three materials owns a relatively open
exclusive true-rim arc in at least one of the two placements. The arcs
for different labels need not belong to the same tag. Coincidence of
some unoriented edge directions, even exact alignment of true
supporting sides, is *not* excluded as a hypothesis.

In fact, the same conclusion holds if no vertex of either host is
exclusive to \(k\), whether or not it is exclusive on a side interior.
The proof uses only true-corner ownership and convex hulls of the
other two connected materials. It does not require finite area or
length of boundaries, a discrete rotation group, or direct-only
motions. No arbitrary-compact lower bound or Lean verification is
claimed.

## 1. Saturation of the two angle budgets

Relabel the two retained materials as \(1,2\). Each of the \(n\) source
vertices belongs to \(A_1\) or \(A_2\); each of the \(m\) target
vertices belongs to \(f_1 A_1\) or \(f_2 A_2\). Let \(S,T\) be the
two hosts and write
\[
 H_i=\operatorname{conv}(A_i)\ \subset S\cap f_i^{-1}T .
\]
These hulls have interior. None contains all the vertices of either
of its two host placements: if it did, one regular polygon would be
contained in an equal-area other one; by convexity and positive area
they would coincide, contrary to \(n\ne m\).

Work in source coordinates for each \(i\). At every source vertex
owned by \(i\), the whole outer normal cone of the true polygon is
contained in the outer normal cone of \(H_i\) at that point. Its
angular length on the unit circle is \(2\pi/n\). A pulled-back owned
target corner contributes analogously \(2\pi/m\), including under a
reflection. The interiors of cone intervals at *different geometric
points* of one two-dimensional convex body are disjoint: a direction
in the interior of a positive-angle normal cone uniquely exposes its
base point. Suppose for contradiction that the theorem's positive-angle
overlap at a common material vertex never occurs among \(1,2\).
Then all these finitely many intervals at each hull are pairwise
interior-disjoint, even in the case of a common geometric vertex.
Writing \(a_i,b_i\) for its numbers of owned true vertices in the two
tags gives
\[
           a_i/n+b_i/m\le1,\qquad a_1+a_2\ge n,\quad b_1+b_2\ge m.
\]
Summing gives equality everywhere. Hence each true vertex in each
tag has **exactly one** of the two retained labels (the omitted label
might also touch); each hull's marked cone intervals exhaust the whole
direction circle. Both counts \(a_i,b_i\) are positive, since a zero
would make the hull own the entirety of the opposite vertex set. For
example the necessary equality alone would imply
\(a_i=h_i n/\gcd(n,m),\ b_i=(\gcd(n,m)-h_i)m/\gcd(n,m)\) with
\(0<h_i<\gcd(n,m)\); the geometric step below rules out even these
arithmetic options.

## 2. The vertex colors form two blocks

In either tag the resulting two-color circular list of true vertices
consists of a single contiguous block of each color. If not, choose
vertices \(p,q\) of the first color alternating with \(x,y\) of the
second. Positive clearance of \(p,q\) from the second closed core
allows small convex caps at them disjoint from that core. Join
nearby points of the first open material in the two caps through its
connected open interior. Attach the ends to \(p,q\) inside the caps
with segments interior to the host except at their endpoints. Taking
a simple polygonal arc inside the resulting path, or choosing a
polygonal path in the open interior and cutting off loops, gives a
true host crosscut from \(p\) to \(q\) disjoint from the second
closed core. Its ends and all interior points avoid that core: no
other regular closed material can touch the open first interior.
Then the connected second core containing the alternating \(x,y\) is
separated by the crosscut, impossible. The argument is unchanged if
the omitted material shares some of the four true corners. Compare
[the related support-order result](two_placement_pair_hull_envelopes.md);
the crosscut just given is enough here.

Call the two sides of the source whose endpoints have different
retained colors its *transition sides*. There are exactly two, with
different outward unit normals \(u,v\). There are likewise two target
transition sides. On the unit direction circle the union of the
source cone intervals for hull \(i\) is a single closed proper arc
\(J_i\): consecutive vertices contribute successive normal cones.
Its endpoints are exactly \(u,v\), independent of \(i\); \(J_1,J_2\)
have opposite interiors. For the pulled-back target block of label
\(i\), its cone union \(J'_i\) is also a single proper arc.
By §1 it has disjoint interior from \(J_i\) and the two exhaust the
circle. Accordingly the endpoints of \(J'_i\) are also \(u,v\).

## 3. Heights, not just abstract direction matching

At each endpoint direction, say \(u\), the support height of \(H_i\)
equals that of \(S\), since it contains the color-\(i\) endpoint of
that source transition side. The identical argument for the relevant
pulled-back target transition side gives
\[
         h_{H_i}(u)=h_S(u)=h_{f_i^{-1}T}(u)
\]
and similarly at \(v\). Thus *both* \(f_1,f_2\) carry the same unordered
pair of **oriented affine transition supporting lines** of \(S\) to the
same unordered pair of such target lines, not just to two parallel
directions.

If \(u=-v\), both polygons have opposing transition sides. Their
distance is twice the respective apothem and is preserved by this
identification. Distinct equal-area regular polygons have different
apothems, since the area of a regular \(j\)-gon of apothem \(r\) is
\(j r^2\tan(\pi/j)\) and \(j\tan(\pi/j)\) is strictly decreasing
for \(j\ge3\). This rules out the parallel case.

For nonparallel supports their intersection point \(o\) is fixed by
every isometry preserving their unordered **cooriented** pair. Such
an isometry is the identity or the reflection in the line through
\(o\) in direction \(u+v\): the linear part either preserves both
normal vectors or swaps them. This reflection preserves every regular
polygon with these two cooriented true side supports. Indeed for its
center \(c\), \(u\cdot(o-c)=v\cdot(o-c)\) is the apothem, so \(c\)
lies on the reflection axis. Its regular fan of side normals is
preserved by the reflection exchanging these two actual normals.

Set \(T_1=f_1^{-1}T\). It has the two cooriented source transition
supports, and so is invariant under their above stabilizer. Since
\(f_1^{-1}f_2\) belongs to that stabilizer,
\[
                          f_2^{-1}T=T_1 .
\]
Every source vertex was in one of \(H_1,H_2\), both now contained in
a single rigid copy \(T_1\) of the target. Convexity gives
\(S\subset T_1\), contradicting equal area and different side counts.
This completes the proof.

A free true-rim arc is an actual local Jordan wall for its owner (a
corner tip is locally a planar Jordan arc as well). Thus in the
no-overlap case each individual material has at least one good
open frontier arc somewhere, and hence so does its isometric copy.
In the language of [intrinsic layers](intrinsic_layers_and_triple_axes.md)
each of its two-domain frontiers then has a nontrivial circle model.
This last observation does not show that the three pieces can be
simultaneously replaced by Jordan domains with the prescribed moves.
