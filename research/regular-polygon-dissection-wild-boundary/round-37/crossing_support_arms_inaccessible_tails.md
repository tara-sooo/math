# Crossing physical support arms: the inward tails are inaccessible

**Unrestricted connected-core lemma.** This planar statement needs only two
materials. No assumption on the rim incidence of a third color, or even on
the existence of a third color, enters the proof. In particular the square
case may use the restriction whether or not all target colors have exclusive
points on the true rim. This strengthens the range of the rooted crossing
argument in [R34 §3, directed arm crossings](../round-34/triangle_actual_rim_cuts_and_directed_arm_crossings.md).

Let $A=\overline U,\ B=\overline V$ for disjoint connected nonempty open
subsets of the plane. In particular $U\cap B=V\cap A=\varnothing$.
Suppose $A\subset H_A,\ B\subset H_B$, closed half-planes bounded by
two nonparallel lines meeting at $o$. Suppose $I_A\subset A\cap\partial H_A$
and $I_B\subset B\cap\partial H_B$ are closed straight segments both
containing $o$ in relative interior. Then
\[
 \begin{split}
 I_A\cap\operatorname{int}H_B&\subset B,\quad
    \text{and none of these points is accessible from }U;\\
 I_B\cap\operatorname{int}H_A&\subset A,\quad
    \text{and none of these points is accessible from }V.             \tag{1}
 \end{split}
\]
The closed terminal endpoint on each inward half is included. Accessibility
means access by an arc with its whole open part in the named material.
In an actual regularized dissection both inward tails in fact lie
entirely in $B_A\cap B_B$ (the two intrinsic closed bad loci).
On the inward $A$-tail, both $U,V$ approach from the $H_A$ bank,
and symmetrically both approach the inward $B$-tail from its $H_B$ bank.
In particular both bad labels and both actual owners are present at $o$ as well. This last statement is
only about membership at $o$; the proof does not claim it is inaccessible
from both open materials.

*Proof.* Choose $t\in I_A$ strictly outside $H_B$. Fix any
$p\in I_A\cap\operatorname{int}H_B$. If $p$ is accessible from $U$, or
if $p\notin B$, then one can join $t$ to $p$ by a simple arc $\gamma$
whose open part lies in $\operatorname{int}H_A$ and whose whole trace
avoids the open $V$. At $t$ use a short segment to a point of $U$ in a
positive-clearance ball missing $B$; its open part is in the open half-plane.
At $p$ use an access arc with open part in $U$ in the first alternative,
and the same positive-clearance construction in the second. Connect the
interior ends in $U$, which is disjoint from $B$. Erase loops in this
continuous path (or join the two end stubs to a polygonal connecting arc
and trim); the resulting simple arc still meets $\partial H_A$ only at
$t,p$. Even if the accessible $p$ lies in $B$, it belongs to $A$ and
is therefore outside $V$.

The arc $\gamma$ and the segment $[t,p]\subset A$ form a Jordan curve
disjoint from $V$. Its bounded component lies in $H_A$. The point $o$
is in the relative interior of its straight base and at positive distance
from $\gamma$. Thus on a small disk about $o$ the open $H_A$ side of the
base is in the bounded component; the opposite open half-disk is in the
unbounded component. The transverse segment $I_B$ has a point in each
open component. Since $B=\overline V$, both contain points of $V$, which
contradicts connectedness of $V$. This proves (1) for $A$ and symmetry
gives it for $B$. For the additional bank conclusion, fix the same $p$. If $V$ did not
approach it from inside $H_A$, a ball at $p$ would have its open
$H_A$-half free of $V$. This gives the same terminal stub from $p$
to a nearby point of $U$ while avoiding $V$, again producing the
impossible Jordan curve. The material $U$ of course can approach only
from that bank. In particular the $A$ frontier is bad by inaccessibility.
At a relative interior point of the inward tail the $B$ frontier contains
the whole straight subarc there, by (1) and $A\cap V=\varnothing$.
Were it a good Jordan wall, in a smaller chart it would coincide
with that subarc and fill one of its two open banks. Filling the $H_A$
side contradicts $U
curves crossing: the supporting half-planes and the actual closed
membership of the full segments are essential.

**Application to three triangle tips.** By the
[six physical arms lemma](triangle_square_physical_source_arms.md), in a
genuine triangle-to-square witness each source tip provides two straight
target arms from $y_i=f_i(v_i)$; every point of each whole arm belongs to
its named material. Each lies on a support of that material, with the
whole named material on the side toward the transported interior of the
triangular host. The root $y_i$ is accessible from the named open
material, indeed it owns a full small transported $60^\circ$ wedge.
If two arms of distinct labels cross in relative interiors, (1) forces
both roots strictly outside the support half-plane of the opposite arm.
Equivalently, as each arm is traversed forward from its root to its switch,
it must **enter** the opposite half-plane at the crossing. Both inward
tails then carry closed contact and intrinsic badness as in (1). If
the two directed arms have their respective owners on the same handed
side (both left or both right), their simultaneous entry is impossible:
$\det(d_A,d_B)=-\det(d_B,d_A)$. Thus equally handed arms never cross
transversely, nor can any oppositely handed pair cross if one traverses
from the interior to the exterior half-plane. Determinants are evaluated
on the actual transported directions, so all reflected placements are
included.

The tails are shared actual material, so both entire tails (terminal
switch included) must fit *both* true triangle masks, not merely the
two support half-planes. Two such $60^\circ$ two-wing packets have at most
one transverse relative-interior meeting in total. An individual wing
cannot enter through both forward boundary rays of the other convex cone:
at a transverse relative-interior crossing of a boundary ray it would have
to enter its interior, whereas the intersection with a line is an interval.
If two crossings use different wings on both sides, each root is strictly
outside both support half-planes of the other's cone. Hence in directional
coordinates $y_B-y_A$ is inside the cone of directions at $B$ and its negative
is inside that at $A$. Since each whole aperture is $60^\circ<90^\circ$,
orthogonal projection along $y_B-y_A$ strictly separates the two rooted
cones, contradicting a meeting.

An earlier crossing may itself be forbidden by more information:
whenever a point on its prescribed inward tail is exposed as a locally
good point of the corresponding material (not necessarily a root), the
crossing cannot have occurred. The statement gives a necessary test for
actual dissections, not for an arbitrary fractional transportation and
not a general exclusion of oppositely handed arms. Endpoint touches and
coinciding support lines are outside its claim.
s approach, and filling the other side contradicts
$V
curves crossing: the supporting half-planes and the actual closed
membership of the full segments are essential.

**Application to three triangle tips.** By the
[six physical arms lemma](triangle_square_physical_source_arms.md), in a
genuine triangle-to-square witness each source tip provides two straight
target arms from $y_i=f_i(v_i)$; every point of each whole arm belongs to
its named material. Each lies on a support of that material, with the
whole named material on the side toward the transported interior of the
triangular host. The root $y_i$ is accessible from the named open
material, indeed it owns a full small transported $60^\circ$ wedge.
If two arms of distinct labels cross in relative interiors, (1) forces
both roots strictly outside the support half-plane of the opposite arm.
Equivalently, as each arm is traversed forward from its root to its switch,
it must **enter** the opposite half-plane at the crossing. Both inward
tails then carry closed contact and intrinsic badness as in (1). If
the two directed arms have their respective owners on the same handed
side (both left or both right), their simultaneous entry is impossible:
$\det(d_A,d_B)=-\det(d_B,d_A)$. Thus equally handed arms never cross
transversely, nor can any oppositely handed pair cross if one traverses
from the interior to the exterior half-plane. Determinants are evaluated
on the actual transported directions, so all reflected placements are
included.

An earlier crossing may itself be forbidden by more information:
whenever a point on its prescribed inward tail is exposed as a locally
good point of the corresponding material (not necessarily a root), the
crossing cannot have occurred. The statement gives a necessary test for
actual dissections, not for an arbitrary fractional transportation and
not a general exclusion of oppositely handed arms. Endpoint touches and
coinciding support lines are outside its claim.
s approach from the $H_A$ side. Thus $B$ too is bad, and closedness
includes the inward end and the crossing. This argument does not claim
that both materials approach from *both* banks.

Nothing is inferred merely from two drawn, unrestricted
curves crossing: the supporting half-planes and the actual closed
membership of the full segments are essential.

**Application to three triangle tips.** By the
[six physical arms lemma](triangle_square_physical_source_arms.md), in a
genuine triangle-to-square witness each source tip provides two straight
target arms from $y_i=f_i(v_i)$; every point of each whole arm belongs to
its named material. Each lies on a support of that material, with the
whole named material on the side toward the transported interior of the
triangular host. The root $y_i$ is accessible from the named open
material, indeed it owns a full small transported $60^\circ$ wedge.
If two arms of distinct labels cross in relative interiors, (1) forces
both roots strictly outside the support half-plane of the opposite arm.
Equivalently, as each arm is traversed forward from its root to its switch,
it must **enter** the opposite half-plane at the crossing. Both inward
tails then carry closed contact and intrinsic badness as in (1). If
the two directed arms have their respective owners on the same handed
side (both left or both right), their simultaneous entry is impossible:
$\det(d_A,d_B)=-\det(d_B,d_A)$. Thus equally handed arms never cross
transversely, nor can any oppositely handed pair cross if one traverses
from the interior to the exterior half-plane. Determinants are evaluated
on the actual transported directions, so all reflected placements are
included.

An earlier crossing may itself be forbidden by more information:
whenever a point on its prescribed inward tail is exposed as a locally
good point of the corresponding material (not necessarily a root), the
crossing cannot have occurred. The statement gives a necessary test for
actual dissections, not for an arbitrary fractional transportation and
not a general exclusion of oppositely handed arms. Endpoint touches and
coinciding support lines are outside its claim.
