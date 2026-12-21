# Infinite bad-only orbits from a coherent polygonal packet

**A distinction from physical closed-owner infinitude.** A *bad-only* tagged
edge of label \(i\) is present only at its closed bad locus \(B_i\), with
the transported bad locus at its other end. The bad-only component can be
smaller, even if the full closed-owner component is infinite. We prove:

*Every nonrepeating coherent full-frame ray of a compact simple polygonal
arc with two nonparallel wings forces a straight subsegment in the
intersection of the three closed bad loci, every point of which has an
infinite **physical bad-only** component.* No avoidance of a tangent
translation, true rim, or rotation center is needed. Reflections are
allowed. More generally, on the very same limiting frame all wings
except possibly a single parallel family are wholly triple-bad; all
their points except possibly a single parameter have infinite physical
bad-only component. For a run of \(L\) complete consecutive regular
polygon sides there is a run of at least
\(\lceil (L-4)/5\rceil\) consecutive **complete** sides satisfying both
conclusions at *every* point, whenever the bound is positive. For a
single straight input wing the first conclusion holds under the additional
uncountable-support criterion in §D.

The hypotheses concern a common legal nonrepeating word on the *entire*
arc with a pair of different passing material frontiers at each internal
time, as in [the full-frame collision theorem](frame_collision_and_corners.md).
Simply knowing that the arc is in three bad frontiers and that each of
its full components is infinite does not assert this common-word
hypothesis. The conclusions are obtained at a possibly new frame and
placement, not necessarily on the input arc.

## A. Minimal full-frame trajectories, not just a set of limit positions

For the given common ray, record its actual isometry from the input body
to its current placement, its tag, and its adjacent label steps. The
frames are in a compact portion of \(E(2)\): one fixed body point stays
in bounded hosts and the orthogonal parts are compact. Take limits of
centered finite windows at times tending to infinity by a diagonal
subsequence. Their two-sided trajectory space is compact, nonempty and
invariant under the shift and inverse shift. The exact one-step
relation (left multiplication by the designated actual rigid map or its
inverse) and passage of the whole body through the specified pair of
closed frontiers are preserved under these limits. A compact two-sided
minimal shift subsystem \(X\) exists. See also
[the opposite-rim note](straight_packet_opposite_rims.md), last section.

At two distinct positions of **any** trajectory in \(X\), the full tagged
frame cannot repeat. Such a repetition gives a finite label block with
the same initial/final tag and identity affine product. The discrete
label block would already occur on the original ray, making its full
tagged frame repeat there. This argument applies equally if the
physical orbit of one distinguished body parameter repeats.

For either tag the compact set \(Y\) of time-zero actual limiting frame
values in \(X\) has **no isolated point**. Otherwise the preimage of
a single isolated tagged frame would be a nonempty relatively open
cylinder. An orbit of the minimal homeomorphism visits this open set
repeatedly (finitely many backwards translates cover \(X\)), giving
the prohibited repetition. Thus \(Y\), a nonempty perfect compact
metric space, is uncountable. We do not assert that individual
points from the original ray occur at these frames, or that the
orbit closure in \(E(2)\) is itself an actual rigid group.

## B. Choose one trajectory with no good linear arc on most wings

For each closed physical frontier \(F_i\) in either tag, the set of
supporting lines of its nondegenerate straight subarcs that have a
good interior point is **countable**. At such a point the local Jordan
collar restricts in a smaller disk to the given line itself. To see this
precisely, in a Jordan-arc chart the straight subarc contains an open
neighborhood of that point in the chart, by the interval order.
Shrink the disk so that its frontier germ is exactly the straight wall.
For a rational point \(q\) on one clear side of this disk, a small
nonempty open interval of directions from \(q\) has its *first* hit
of \(F_i\) in this subarc. For a fixed \(q\), the intervals chosen
for two distinct lines cannot overlap in an open interval: first hits
are unique, and two distinct lines meet in at most one point. There
are only countably many disjoint open intervals of angles. Now take the
countable union over rational \(q\) and the finitely many frontiers.
This countability also follows from the exposed-line observation in
[rank-one angular slices](rank_one_finite_strands.md), §A, but here
we only use goodness for the *individual* arriving frontier; no
bank-sharing assumption is involved.

Saturate this countable set of lines under all (tagged, or overestimating
by ambient) actual word isometries and their inverses; call the resulting
countable list \(D\). Let \(\ell_j\) be the supporting lines of the
finitely many wings of the input polygonal arc. For a pair of
nonparallel \(\ell_i,\ell_j\), at most **countably** many full frames
\(g\) put *both* \(g\ell_i,g\ell_j\) in \(D\): each ordered pair of
target lines determines at most finitely many plane isometries sending
the two fixed nonparallel lines onto them, taking into account both
signs and orientations. Discard the finite union of all these countable
frame sets from \(Y\). Choose a time-zero frame \(g_0\) still in \(Y\)
and one trajectory in \(X\) realizing it. All wings except possibly
one parallel family then satisfy \(g_0\ell_j\notin D\), including at
least one wing. No choice was made separately for each time or label.

Every time-\(n\) frame has the form \(h_n g_0\), for an actual finite
word \(h_n\). On an eligible wing the line \(h_n g_0\ell_j\) still
does not support a good straight subarc of *any* material frontier.
The whole wing is already in each of the two passing frontiers at this
time. Thus neither passing label can be good at *any* relative interior
point, by the Jordan-collar implication just proved. Closedness of
each \(B_i\) includes both endpoints. Consequently all the actual
edges of this single trajectory, at **all points** of every eligible
wing, are genuinely **bad edges**. We did not infer a bank property
from convergence of open sets.

There is at most one body parameter whose set of physical tagged images
at nonnegative times on this trajectory is finite: otherwise the
images of two distinct fixed body points both take finitely many
values, permitting only finitely many rigid frames (at most two per
ordered image-pair), a contradiction. Thus for every point of the union
of eligible wings except possibly this one parameter, its actual
**bad-only physical component is infinite**. This argument neither
requires trivial point stabilizers nor identifies infinitely many
different direction flags at one physical site with a physical escape.

## C. A simultaneous triple-bad copy, retaining bad-only infinitude

Apply [the full-frame collision theorem](frame_collision_and_corners.md),
§1, to the positive half of the selected trajectory, which is a
nonrepeating coherent full-frame ray. The full-frame collision gives
one tagged limiting frame approached by two different unordered passing
pairs. Each label belongs to one of these two pairs. Section B gives
closed bad membership for all three on **all eligible wings at this
same limiting frame**, not separate frames for different wings.

For precision, the fixed-component accumulation barrier used here
holds for *any finite family of closed edge guards* for rigid maps.
In particular it holds with \(B_i\) themselves in place of the full
cores. If a tagged physical bad-only component \(O\) is finite, choose
very small equal-radius disks about all its sites, disjoint at each
tag, avoiding nonincident **closed bad** guards there. Every available
bad edge in these disks carries its center to the corresponding center
in \(O\); its inverse has the same property, so the union of the
tagged disks is saturated for all bad edges that meet it. Every fixed
bad-only orbit entering the disks has a fixed distance to its
respective centers, since each passage preserves that distance. An
infinite such orbit cannot accumulate a site of \(O\): a sequence of
its distances tending to zero would force the fixed distance to be
zero, putting it in \(O\) instead. This does *not* assert a uniform
finite-orbit neighborhood at a finite point with infinite realized
holonomy. Apply this barrier for each individual eligible nonexceptional
parameter, whose transported points all lie in its one infinite
bad-only component. Its image at the common frame therefore has
infinite bad-only component. Limit points may be in a different
infinite component.

For \(L\) consecutive sides of one regular polygon a parallel direction
class costs at most two edges (one for an odd polygon). To retain
endpoints we may also delete the at most two complete sides incident to
the possible exceptional point, or its single side if it is not a
vertex. At most four sides in all are lost, leaving at most five runs.
Some run thus contains the stated \(\lceil(L-4)/5\rceil\) complete
consecutive sides if positive. Even with only two nonparallel input
wings one eligible straight wing remains, and a nondegenerate closed
subsegment avoiding the possible exceptional point always suffices.

In particular combine this with
[many consecutive all-infinite bad corners](long_infinite_bad_polygonal_packets.md).
In its second alternative the proof constructs exactly the coherent
nonrepeating word on the run of \(L(k)\to\infty\) consecutive full
sides. Hence for any fixed relative angular data, as one true side
number grows and the other, distinct, one varies arbitrarily, either
there is an all-*full*-infinite doubly shared triple segment, **or**
there is a rigid copy of a run of unboundedly many consecutive complete
true sides entirely in all three closed bad loci on which every point
has an infinite **physical bad-only** component. We have not replaced
the conclusion of the first alternative by bad-only infinitude, nor
shown either configuration impossible.

## D. The one-wing case

The same argument for a single straight wing works if the supporting
lines of its frames at either tag of some minimal subsystem form an
uncountable set: choose one outside \(D\) and then apply §§B–C. It
suffices that all those lines have finite setwise stabilizer in the
actual relative group. Indeed an isolated support value would recur
arbitrarily often within one trajectory by minimality; the actual
relative maps between such times have to be distinct (full frames
do not repeat) and preserve that same line. This contradicts finite
stabilizer, so the compact nonempty image-line space has no isolated
point and is uncountable. In particular this sufficiency holds for
a finite angular group when the initial line direction has no
nonzero actual tangent translation: limit directions then are actual
angular images, conjugation preserves the translation subgroup, and a
line with no nonzero tangent translation has setwise stabilizer of
order at most four. Another sufficient case is an uncountable set
of limiting unoriented directions in that minimal subsystem. Merely
knowing stabilizer finiteness of the *one input line* when its angular
closure is infinite does not give the stated uniform condition on all
limiting lines.

This is a necessary geometry in the corresponding lanes of the
three-core regular-polygon problem. It is not a proof of the unrestricted
lower bound or a Lean formalization.

## E. Stronger clear-wing conclusions: original stabilizers suffice

The research lead supplied the following shorter, stronger argument for
wings with a **finite stabilizer of their original supporting line**.
It is distinct from §B, which does not assume this condition and uses a
noncollinear body to discard an exceptional family. Take any two-sided
full-frame omega trajectory \((h_t)\) of the original actual ray
\((g_n)\), retaining the discrete passing labels. For fixed \(t\),
there are original times \(n_j+t\) bearing its passing pair with
\(g_{n_j+t}\to h_t\). Distinct original tagged frames can send the
given input line \(\ell\) to the same line only a finite number of
times, bounded by its stabilizer. Each label of the selected pair
therefore carries infinitely many different actual image lines tending
to the given limiting wing. Its local Jordan wall cannot be good at
a relative interior point of this wing: in a smaller disk the wall would
be exactly the straight segment while these approximating segments
enter the disk off that line. Closedness includes endpoints. Do this
at **every integer time** for each initially finite-stabilizer wing.
The omega trajectory is an actual word and consists of bad edges on
all of them. There are still no identity subwords. Hence the two-point
argument leaves at most one parameter with finite set of physical images.
Full-frame collision and the §C bad-component barrier apply once more
to this new actual bad word.

Thus even for **a single wing and arbitrary angular rank**, initial
finite line stabilizer alone suffices for a nondegenerate closed
triple-bad interval all of whose points have physically infinite
bad-only component. This is stronger in that lane than the one-wing
sufficiencies in §D. The finiteness was used on the *original* ray
approximating the omega frames, not asserted for limit supporting lines.

If the initially carried polygonal arc has **finite image-line pencils**
for all its wings in addition to finite stabilizers, the possible single
exception is only a *tip*. Indeed, otherwise some internal point \(y\)
of the arc visits only finitely many physical sites in the new
trajectory. There are infinitely many distinct frames of the same tag
and determinant carrying it to exactly the same \(p\). Among them take
two arbitrarily close different frames. They differ by a nonzero
arbitrarily small rotation around \(p\). If \(y\) was inside a straight
wing, this forces a transverse crossing of two limiting wing interiors.
If \(y\) was a genuine bend, the two rotated copies of its two rays
around \(p\) have alternating endpoints on a small circle. Equivalently
two transverse sections, one on the incoming and one on the outgoing
arm, have opposite crossing orders. These are stable crossings of the
original omega packet, impossible by the finite-pencil two-by-two
approximation, no-loop and subtree argument in
[noncrossing full frames](ordered_frames_and_angular_area.md), §1.
This use of no stable crossing is about the original omega frames, not
an assumption that all limit lines also have finite pencil. It yields
bad-only infinitude at every relative interior point and, since there
is at most one parameter with finitely many physical images, at least
one of the two tips as well.

In [the large-\(k\) alternative](long_infinite_bad_polygonal_packets.md)
the chosen supports do have finite original pencils: the very same
negative-width exclusion makes each line disjoint from \(\mathcal M\),
and there is no tangent translation; use
[the orbit-line incidence lemma](orbit_line_incidence_and_noncrossing_omega.md).
Consequently in its coherent alternative one may retain **at least
\(L-1\)** consecutive *complete* sides in the new triple-bad copy
with physically infinite bad-only component at every point. Only the
edge incident to the possibly exceptional tip ever needs to be discarded.

Finally the one-parameter exception disappears as well if the rotation
part of the stabilizer of any candidate finite set's anchor, for the
loops actually taken, has angular rank at most one (finite torsion is
allowed). In particular finite or rank-one relative angular data
suffice. To see this in the only nontrivial case, suppose \(y\) has
finite physical image set on the positive trajectory. Fix frames
identifying one reference \(p\) with each of those finitely many
tagged site values. In these coordinates the steps along the trajectory
are taken from finitely many elements fixing \(p\), a subgroup of
\(O(2)\); the represented holonomies include all path prefixes closed
by those reference paths. The reference paths may be taken along the
same trajectory so that their inverses are actual legal edges at the
anchor. If this angular group is finite, infinitely many distinct
full frames are impossible. If rank one, separate rotation/reflection
and finite torsion and use a signed integer exponent of its irrational
generator. Left multiplication by a member of the finite step list
changes that lifted exponent by a bounded integer (use the signed phase
in [the rank-one slice note](rank_one_finite_strands.md)). Distinct
frames and finitely many anchors/finite angular flags imply unbounded
integer exponents. Their visited values form a syndetic set on an
integer half-line. Thus after closure finitely many translates of
the finite union of angular omega sets cover the phase circle. These
are compact sets indexed also by the finitely many anchors, tags,
passing pairs and determinant/torsion choices. By Baire some one of
them contains an open angular interval. At that fixed physical anchor,
with one fixed passing label, a nondegenerate straight portion of the
body with nonconstant distance from \(y\) then sweeps an open planar
patch under the corresponding rotations or rotated reflections.
For example take an interior subinterval away from the perpendicular
foot of \(y\) on its line: the joint radius and angle parameters have
nonzero area Jacobian there. This open patch would be contained in the
one passing frontier, which has empty interior. This is impossible.
For a tip one may simply use its incident radial wing and obtain an
ordinary sector. No rank-two circle-density conclusion is inferred.

The large-\(k\) doubly shared alternative that may arise already at a
finite word continues to concern full physical infinitude; these
clear-wing improvements apply to the separate **coherent infinite-word**
alternative.
