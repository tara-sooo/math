# A joint gate budget: except for finitely many side-count pairs a straight triple is mandatory

**Unconditional structural theorem, not the requested lower bound.** In a
regularized three-core witness between distinct equal-area regular polygons
(with all three cores non-Jordan by the earlier reductions), let
\(E_n,E_m\) count the true vertices of the two tags belonging to just one
closed owner, \(3\le n<m\). If neither full closed triple locus contains
any nondegenerate straight segment, then
\[
        E_n+E_m\le 36,\qquad
        E_n+E_m\le24\quad\text{if }n\ge5 .
\]
In particular a nondegenerate straight full-triple segment is necessary
for **all but finitely many unordered pairs** \(\{n,m\}\), with no
restriction at all on the Euclidean motions, realized holonomy, supporting
line returns, boundary measure, or angle classes. Explicitly, it is already
necessary for every even \(n\ge28\) and every odd \(n\ge31\), for all
\(m>n\). For each remaining fixed \(n\) it is necessary for all sufficiently
large \(m\). We do **not** identify all exceptional pairs, claim they have
dissections, or claim that a triple segment is impossible.

This uses the [two-access gate theorem](two_access_gates.md), the
[closed rim topology and support inequalities](both_hosts_exclusive.md),
and the [missing-vertex blocks](exclusive_vertex_hinges.md). Compare the
independent [full-frame, many-corner carrier theorem](frame_collision_and_corners.md),
which forces congruent *polygonal arcs* from a sufficiently large set of
exclusive corners on one host. The present count uses both tagged hosts
together, and does not need to preserve a common bent arc.

## A. Every exclusive corner must spend an access incidence if no straight triple exists

Start at an exclusive true vertex \(p\) of angle \(\alpha\in(0,\pi)\).
Inside a neighborhood its closed owner is exactly the host's closed sector;
its open interior fills the open sector. The other two closed owners have
clearance. Follow the unique actual edge, then at each bivalent **interior**
site follow the other edge. Stop at the first new true-rim site or first
interior full triple. The local sector for the incoming label has angle
\(\alpha\) in the opposite tag and \(2\pi-\alpha\) on a return to the
original tag; within each bivalent disk the other label occupies the
complementary sector because of exact coverage and the absent third
label. This gives genuine open/empty cones on both sides of the two arms.
Before stopping the path is simple: a leaf cannot reach a cycle along a
nonbacktracking chain whose intervening vertices all have degree two.
This uses the multigraph of actual labeled edges, including parallel edges.

It must stop in finite time under the no-straight-triple assumption.
Take a sufficiently short open ordinary side germ immediately next to
\(p\), wholly exclusive. By the first-event analysis in the
[two-access proof, §§2–3](two_access_gates.md), after cutting at finitely
many exceptional ordinary roots its components have constant first-event
codes. Neither a first triple interval nor an infinite bivalent word is
possible under our assumption: both give a nondegenerate straight triple.
Thus on a shorter adjacent interval \((0,\eta)\), parametrized by distance
from \(p\), all roots have one finite bivalent return word, of length \(N\).
If the corner path had no stop through step \(N\), its first \(N\)
bivalent interior vertices and exact sector/switch charts would persist
for all sufficiently close roots on this incident arm: intersect the
finitely many clearance neighborhoods, and use each actual edge on the
boundary arm common to both successive labels. Their step-\(N\) vertices
would be interior, contrary to the fixed true-rim return. This does not
assert any uniform neighborhood along a hypothetically infinite word.

An exclusive terminal on the true rim is impossible. In the starting
tag the arriving reflex sector cannot fit in the convex host at all. In
the other tag its angle is \(\alpha\), whereas the host opening is
\(\beta=\pi\) at an ordinary point or the *different* true vertex angle
of the other regular host. Containment requires \(\alpha\le\beta\).
An exclusive terminal would make the actual neighborhood equal to the
entire host sector, requiring equality. A rim stop is therefore shared,
in the opposite tag, and \(\alpha<\beta\).

At an interior triple stop the incoming sector makes its apex accessible
from the incoming open material. On either initial straight boundary arm,
the R16 [finite closed-contact trace](../round-16/slit_contact_dynamics.md)
applies. At every interior point of the arm at least one other owner
occurs: without any other owner an interior host point would be inside,
not on the boundary of, the entering closed core. Since there is no
nondegenerate full-triple segment, the two other closed traces overlap
only in finitely many points on a short compact arm. Therefore on an
initial open germ just one other owner \(j\) occurs. This gives access
from \(U_j\) to the apex too. Indeed offset \(p(s)\), parametrized by
arclength \(s>0\) on the arm in the stop chart, into the bank empty of
the arriving label. Use a positive continuous height smaller than
half the distance to the absent third closed owner and than \(c s\)
for a sufficiently small constant \(c>0\) depending on the sector angle.
The resulting simple arc is in \(U_j\) by clearance and has the apex
as its endpoint. This does not presume pre-existing access from a
merely shared open bank.

The same argument works at a shared true-rim stop. Choose a bounding
ray of the incoming convex sector **strictly inside the host sector**,
with positive angular room on its outside bank still in the host. Such
a ray exists by \(\alpha<\beta\) and \(\alpha>0\). Decrease \(c\) so
the displaced arc stays strictly within the host sector. Again the stop
is accessible from the entering material and from a second material;
moreover it is accessible from the exterior of the convex host. At a
bivalent rim stop the second material simply fills this free sector by
itself. Thus the targets needing to be counted are actual **interior full
triples accessible from two materials**, and **rim sites accessible from
two materials**; the latter need not be full triples.

For a fixed terminal point and fixed incoming label there is at most one
such exclusive starting corner in the two tags together: reverse the
given edge, then continue uniquely at each bivalent interior vertex to
the first leaf. No earlier triple or true rim was crossed. Count this
as a joint budget, not two separate incoming counts for possible root
tags.

## B. The joint budget

Fix one placement. If \(q\) is a relevant interior full triple, let
\(a(q)\in\{2,3\}\) be the number of its accessible material interiors
and \(i(q)\) the number of incoming labels accounted for by the corner
paths above. For any pair of accessible materials the remaining material
is a connected spectator with \(q\) in its closure. The planar triod/theta
lemma gives
\(\sum_q\binom{a(q)}2\le 3\cdot2=6\).
In fact \(i(q)\le\binom{a(q)}2\). This is immediate for three accessible
materials. If only two are accessible, both cannot be incoming: each
incoming label fills precisely a finite planar sector in a common small
disk. If two such sectors occur, their open parts are disjoint. Their
union cannot fill the disk, because the third regular closed core has
interior accumulating at \(q\). The complement of the two *closed*
sectors therefore contains a genuine open angular sector, which the
third label alone must fill by exact cover. It gives access from the
third material, a contradiction. Hence **at most six** roots terminate
at interior triples in each placement.

At the relevant rim sites \(q\), use the connected exterior as the
spectator for every pair of accessible material domains. Again
\(\sum_q\binom{a(q)}2\le6\), with at most six distinct terminal positions.
Generally \(i(q)\le a(q)\le2\binom{a(q)}2\), hence at most twelve corner
roots per placement. If both side counts are at least five, each incoming
sector at a true rim has angle \(\alpha>\pi/2\), while the host opening
is at most \(\pi\). Two distinct incoming sectors would have to overlap
in their interiors. Thus there is at most one incoming label per such
position, at most six in total. Summing over both placements and both
terminal types proves \(36\) without a minimum-side restriction and
\(24\) for \(n\ge5\).

## C. Explicit large comparable pairs

The established quantitative bounds are
\[
 E_n\ge2n-3\lceil n/2\rceil,\qquad
 E_m>m\bigl(3(\lfloor n/2\rfloor-1)/n-1\bigr).
\]
When \(n=2k\ge8\), the second bound and \(m\ge n+1\) give
\(E_m\ge k-2\) by integer rounding and \(E_n\ge k\). When
\(n=2k+1\ge11\), they give \(E_m\ge k-3\) and \(E_n\ge k-1\).
Thus \(E_n+E_m\ge n-2\) for these even \(n\), and at least \(n-5\)
for these odd \(n\). Comparing with 24 gives the ranges in the statement.
The more precise displayed bounds may also apply for smaller \(n\) at
particular \(m\). Nothing here infers existence from passing the count.

## D. Fixed least side count: exclusive vertices grow without bound

This part is **independent of the no-straight-triple assumption**. For
each fixed \(n\ge3\) and fixed \(C<\infty\), there are only finitely many
\(m>n\) for which three-core arrangements of the type above can have
\(E_m\le C\). Thus when the geometric models exist one cannot have bounded
exclusive-vertex count at arbitrarily large \(m\).

Suppose otherwise and normalize area to \(\pi\). Center each more-sided
regular \(m\)-gon at the origin; as \(m\to\infty\) its circumradius and
apothem tend to 1, uniformly in orientation. For each label \(i\), the
actual core is in a rigid copy \(Q_{m,i}\) of the equal-area fixed regular
\(n\)-gon. Their centers stay in a bounded set (each contains a point of
a nonempty core in the bounded \(m\)-gon); orientations belong to compact
\(O(2)\). After subsequences these copies converge to area-\(\pi\)
regular \(n\)-gons.

Let \(X_{m,i}\) be the cyclic set of true vertices missing label \(i\).
It is nonempty, since otherwise equal area and convexity would identify
the two polygons. If it has two cyclic blocks, the
[missing-vertex theorem](exclusive_vertex_hinges.md) gives that every
missing vertex is exclusive. Thus \(|X_{m,i}|\le C\). If this occurs
infinitely often for a fixed label (one can pass to that label among
three), all but \(C\) vertices are in \(Q_{m,i}\). Every point of the
unit circle is a limit of such retained vertices: the largest angular
gap between consecutive retained vertices tends to zero. Its limiting
\(Q_i\) would contain the whole disk by convexity, hence would equal it
by equality of areas. A finite-sided polygon cannot equal that disk.
Discard this alternative. Eventually each proper \(X_{m,i}\) has a
single cyclic block; the whole vertex set is allowed as a separate
case.

Writing \(T_m\) for the triple vertex count, the exact identity
\(\sum_i |X_{m,i}|=m+E_m-T_m\le m+C\) produces some \(i\) with at
most \((m+C)/3\) missing vertices. For large \(m\) these are a single
proper block. The retained vertices are consecutive, and their angular
span along the retained chain is at least
\(2\pi(m-(m+C)/3-1)/m=4\pi/3-O_C(1/m)\). Fix a label by subsequence
and take limits of the initial direction of this cyclic chain. Its
vertices become dense on a closed unit circular arc of length \(4\pi/3\)
(or longer), which must belong to the limiting equal-area \(Q_i\).

For clarity, such a circular arc does **not** fit in an area-\(\pi\)
regular \(n\)-gon. This is the disk-input version of [the support lemma for
a missing arc of at most \(120^\circ\)](both_hosts_exclusive.md), with
enclosing apothem \(r_n=\sqrt{\pi/(n\tan(\pi/n))}<1\) and radial test
radius exactly 1. A supporting side normal \(u\) outside the missing
open arc receives height at least 1 from the retained arc. Each such
normal must have strictly positive dot product with the candidate
polygon's center. For \(n=6\) or \(n\ge8\), too many consecutive normals
remain to fit an open semicircle. For \(n=3,4,5,7\) use exactly the
same convex averages as in that lemma: they require respectively
\(r_3\ge5/6\), \(r_4\ge(1+\cos15^\circ)/2\),
\(r_5\ge1-(1-\cos24^\circ)/(2+2\cos36^\circ)\), or
\(r_7\ge(1+\cos(\pi/21))/2\). If fewer normals are missing, the
remaining normals alone already exclude the possibility, or only
strengthen the indicated estimate. Each lower bound is contradicted
by the earlier strict finite-host comparisons, because \(r_n/r_\infty\)
is strictly smaller than \(r_n/r_j\) for any finite \(j\); here
\(r_\infty=1\) in the present normalization. Choose \(j=6,5,7,8\),
respectively, in those comparisons. No unverified inference from a
limit of strict inequalities is being made.

This contradiction proves the fixed-\(n\) assertion. Combine it with
the explicit large-\(n\) part and the bounded gate budget to obtain
the cofinite-pair conclusion. We have established a **necessary straight
full-triple contact**, not a straight interval of three bad owners, a
positive-width overlap, an infinite physical orbit at every parameter,
or an impossibility of dissection. No Lean claim.
