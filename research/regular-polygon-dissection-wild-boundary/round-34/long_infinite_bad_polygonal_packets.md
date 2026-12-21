# Many consecutive all-infinite bad corners, or a doubly shared all-infinite segment

**Independent auditor; classical, conditional geometry, not a dissection obstruction.** 
Fix the relative angular data of the three actual motions (reflections allowed).
In a hypothetical remaining three-core assembly, choose either regular host and
write \(k\) for its side count. As \(k\to\infty\), uniformly in the other
*distinct* side count, host positions, offsets and pieces, the following
alternative holds:

1. Some placement has a nondegenerate straight segment of full physical
   triple contact, with at least two material open interiors accumulating
   from **each** bank throughout its relative interior. It may be chosen
   closed with every point in all three closed bad loci and having an
   infinite actual full component.
2. Some placement contains an **isometric copy of a connected run of
   \(L=L(k)\) complete consecutive true sides** of the chosen regular host,
   with every point, all corners and both tips included, in all three
   closed bad loci and having an infinite actual full component, where
   \(L(k)\to\infty\).

The alternative is not exclusive, and a different run or copy may be used
for the other host. Growth is in *number of sides*, not necessarily in
Euclidean arclength at fixed area. The theorem is about full closed-owner
orbits, not bad-only orbits. Neither case has been excluded. We use the
actual three regularized cores, with no measure or local regularity
assumption on their frontiers.

## A. Select whole consecutive straight sides, not merely many good indices

Use the coordinates, movement field \(K\), and offset space \(\mathcal M\)
of [the returning-rim argument](rim_returns_and_all_angle_triple_bad.md),
§2. In \(\mathbb C\), offsets lie in \(Kt\) for direct motions, or
\(Kt+K\bar t\) for mixed motions. The relative angular data being fixed,
\(D_k=[K(\zeta_k):K]\to\infty\). Let \(E_k\) be the number of exclusive
true vertices of the chosen host. The rim/diameter estimates recalled in
§3 of the cited paper imply that \(E_k\to\infty\) uniformly in the other
side count and the assembly. There are at most four open exclusive rim
arcs by [R14, §2](../round-14/finite_contact_ledger.md). One contains at
least \(\lceil E_k/4\rceil\) consecutive true vertices; the full sides
between those vertices (including endpoints) are owned exclusively by
one and the same label. Choose an integer
\[
  H\le\min\{\lceil E_k/4\rceil-1,\lfloor D_k/11\rfloor\}.
\]
We use large \(k\), so \(H\) may tend to infinity, and take \(H\)
consecutive complete sides in this single exclusive arc. The conservative
bound \(D_k>10(H-1)\) holds.

Mark the following physical positions in the two tagged planes.

* Ordinary and guarded material gates: at most 36 in all, by
  [the guarded-gate proof](guarded_gates_generic_triple_bad.md).
* Ends and isolated points of each material's contact with a true rim:
  at most 24 in all, by R14. This is a closed contact, not an access
  assumption.
* Exterior/material two-access gates: positions \(p\) on the true rim
  accessible from the true exterior \(U_0\) and a material \(U_i\),
  with \(p\in\overline{U_j}\) for a *different* material \(j\).
  For each ordered \((i,j)\) the planar two-access lemma for
  \(U_0,U_i,U_j\) allows at most two such points; hence at most 12 per
  tag and 24 in all. See [the bend gate calculation](frame_collision_and_corners.md),
  §2. All three domains here are connected and disjoint.

We have at most 84 marked positions. For a chosen mark \(z\), its ambient
group orbit minus the chosen host center lies in a \(K\)-space of
dimension at most 5, even for mixed motions. A true supporting line
meeting that orbit requires a fixed nonzero projection of this space.
The finite-block Laurent argument of
[the angular-field proof](finite_angle_exclusive_infinite_sides.md), §2,
excludes **at most 35** of our \(H\) indices for this mark. Its bound is
\(d^2+2d\), independent of block length, whenever all its minors of
Laurent width \(\le 2\sum_{a<d}(H-1-a)<D_k\) can be lifted. This is
why the block can grow. Consecutive renumbering only changes the unit
phase multiplying the projection. The remaining exceptions are at most
\(24+35\) indices for the abstract same-tag negative-width or opposite-tag
positive-support match (right sides \(-2r\) and \(r'-r\ne0\)), and at
most 4 indices for a nonzero tangent translation by the homogeneous
Laurent lemma of [the returning-rim proof](rim_returns_and_all_angle_triple_bad.md),
§2. The estimates remain valid with every actual event replaced by the
larger abstract projection event used in those lemmas.

In particular at most \(84\cdot35+24+35+4=3003\) indices are lost. If
\(H>3003\), at most 3004 surviving linear runs contain all the others:
one run has at least
\[
            L=\left\lceil\frac{H-3003}{3004}\right\rceil
\]
consecutive **complete sides**. Their union \(C\) is a compact simple
polygonal arc. Every point of \(C\), including every vertex, has infinite
actual full component by the whole-side implication of the cited
negative-width/positive-support exclusion. Every wing support has
finite stabilizer (at most four), and the orbit of none of the 84
marked positions meets any such supporting line. Thus every reached
image of the full \(C\) avoids *all* the marks, including at a bend or
tip. We did not use a general-position condition on a pose or on the
ambient angular subgroup. Taking \(H\) to be the upper integer bound
above shows that \(L\to\infty\).

## B. A return to the true rim at a bend

Develop the full packet \(C\) by actual finite words, starting with its
exclusive root. Say the incoming label has a **bank bit** on an ordinary
cell if on one of its two geometric open banks it is locally full or
absent; the choices may differ among cells. The entering label transports
such a bit isometrically. Include all finitely many previously subdividing
parameters and all polygonal bends when taking a new chart. All legal
words below carry the *entire* \(C\), not just the point used to discover
a continuation. Thus every transported parameter remains in its own
physically infinite component, even before taking limits.

On an ordinary straight open subarc in the interior of the current host,
slit as in [R16, §§2–3](../round-16/slit_contact_dynamics.md). Splitting
at a finite set gives fixed bank-contact lists. If both banks are shared
by at least two materials, the list of closed labels cannot have size two:
both would have to vary on both banks, contrary to the entering bit.
A size-three list with both banks shared supplies **alternative 1**,
including full physical infinitude just noted; a closed subsegment in
the open cell suffices. Every represented color approaches from some
shared bank; a local Jordan collar on the straight wall would have to
fill that bank alone, so all three are bad. Otherwise on every such
open cell at least one of the banks is occupied by a single label.

Consider now any *internal* parameter \(p\) of a reached polyarc on the
true rim. A point in the relative interior of a straight subedge can
meet that rim only if the entire subedge lies in a supporting true side,
by convexity. In particular it cannot be an isolated rim hit or a
transition inside the subedge. If \(p\) is a genuine bend and at least
one adjoining straight wing enters the host interior, examine a short
terminal interval on that arm. Its relative interior lies in the host
interior and is in the entering frontier. Use the preceding bank argument
there, shrinking to a terminal regular open cell (finiteness of slit
endpoints, including the entering history). If alternative 1 did not
already occur, a singleton open bank there is filled by some \(U_i\).
A tapered access curve from this bank reaches \(p\): one may take a
continuous positive height above each point smaller than the local
clearance from the other closed labels on that lifted bank, the host
boundary, and a small multiple of distance to the arm tip. More
explicitly, positive lower semicontinuous collar widths on compact
subintervals have a continuous positive minorant on the open arm;
also bound it by the distance to the tip times a constant. Regular
closure/cover makes the resulting open-bank curve lie in \(U_i\).
At least two physical materials close at an interior frontier point:
the passing label approaches and cannot alone fill an ordinary host
neighborhood. Finitely many labels and a regular terminal cell give
some \(j\ne i\) also closing at \(p\). The true exterior \(U_0\)
accesses every convex host rim point. This puts \(p\) among the *third
list of marked points*, an impossibility.

It follows that the relative interior of the whole reached \(C\) either
lies wholly off the true rim or wholly on it. Indeed any hit away from
the two arc tips propagates along its adjoining subedges; switching at
a bend between a rim wing and an interior wing, or a lone tangent bend,
has just been excluded. Tips of an otherwise interior arc need only
closed legality. If the whole arc is on the rim, its relative interior
is connected and avoids all marked endpoints of closed rim traces.
Therefore its physical closed-owner list is constant, also across its
bends. Every listed material is absent from the geometric exterior
bank along each straight wing. This supplies an outgoing bit for
**all** the listed labels, even when three materials approach from the
host side; the exterior is not a fourth material or a second
material-shared bank. Closedness gives legality at both tips. A
one-label list can be an absorbing leaf for a nonbacktracking path;
we retain both directions of actual edges when developing the full graph.

## C. Coherence and the final frame

On an interior polyarc use the owner-list induction in
[banked corners, §2](generic_rim_incidence_and_banked_corners.md).
Its local argument needs the entering bit and avoidance of ordinary
and guarded gates, not genericity of the ambient group. For clarity:
absent alternative 1, there is a singleton bank on each regular open
straight cell by §B. Any adjacent change in the *physical* owner
list would give all three at the separating point and an incident
two-label cell \(\{i,j\}\). On this cell \(i\) can access the point
from its singleton bank; on the other bank arbitrarily short
approaches to \(U_j\) avoiding the absent third material are
available. This is precisely the guarded gate of the cited lemma.
At a bend the same construction takes place on one of its actual
straight arms with taper. Thus the regular physical list is the
same along the whole interior arc; the planar situation at the
exceptional parameters need not have exactly this list. Each
listed label has a full/absent bit on the singleton bank, and
closedness makes the entire \(C\) legal for it.

We can therefore develop every regular listed label at every reached
word, without losing any part of \(C\), in the rim and interior
situations alike. Exclude the countable union of finite parameter
exceptions over all words and choose an ordinary input point \(t_*\).
At that point every actual outgoing label has been listed, so the
resulting development contains its *full* physical component. The
latter is infinite by §A. A locally finite graph has an infinite
simple ray in this component, giving a common nonrepeating word of
passing pairs on \(C\). Apply
[the full-frame collision theorem](frame_collision_and_corners.md),
§1. A single tagged limiting isometry is shared by subsequences of
two different unordered pair types. For each of the three labels
use a passing pair containing it. The stabilizer of each of the
finitely many wing supports is finite, so the distinct approaching
actual frames put this wing on infinitely many distinct lines. A
good Jordan collar anywhere in the interior of its limiting wing
would locally coincide with the limiting straight germ and could
not contain these arbitrarily nearby off-line wings. Hence that
whole wing is in the three closed bad loci, taking closure for its
two endpoints. Apply this to every wing at the **same** frame, not
independently to each. Finally for each original parameter its
physical component was infinite and contains every point transported
by these prefixes; the
[saturated finite-component barrier](finite_orbit_accumulation_and_coherent_carriers.md)
prevents its limit from having a finite component. This includes every
corner and both tips and gives alternative 2.

When alternative 1 is excluded, the bank-rigidity results in
[the full-triple tree note](full_triple_tree_bank_rigidity.md) apply
also to this fully bad bent packet. These conclusions still do not
give a fourth material component or a family of transverse legal
copies. No Lean verification or exact cut-and-paste counterexample
is claimed.
