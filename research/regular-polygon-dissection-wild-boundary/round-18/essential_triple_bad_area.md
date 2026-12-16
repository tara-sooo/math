# Positive-area infinite bad dynamics force a simultaneously essential triple point

**Paper result.** Suppose full closed triple contact in each placement has planar area zero. If in some closed bad tag the set of points with infinite physical closed-owner orbit has positive planar area, then a full triple point of infinite physical orbit is in the essential support of this area **for all three bad tags simultaneously**. Thus each neighborhood of that one point meets the infinite-orbit portion of each of its three bad labels in positive area. This strengthens a conclusion that only the union of bad tags has positive area near a triple point. The triple-contact set itself can still be plane null.

Let \(K_P\) be full triple contact, \(I_P\) the set of points of infinite physical closed-owner orbit, and
\[
        E_{P,i}=\operatorname{supp}
                    \bigl(\mathbf1_{B_{P,i}\cap I_P}\,dx\bigr).
\]
The infinite-orbit set is Borel by the finite-legal-word test in [the area refinement](positive_area_infinite_orbits.md). Each \(E_{P,i}\) is a compact subset of \(B_{P,i}\), transported exactly by \(f_i\), since the cardinality of a physical orbit is unchanged along an actual edge and the motion preserves area.

## 1. The essential tags form a double-covered bad graph

Each point of the union of the \(E_{P,i}\) belongs to at least two essential tags. For example, near a point of \(E_{P,i}\), its tagged bad infinite-orbit mass is positive in every ball. Every such point belongs to at least one other bad tag by WILD-LOCUS. If the point belonged to neither of the other essential supports, a sufficiently small ball would have zero area of the other two tags restricted to \(I_P\), a contradiction. Thus the essential tags satisfy double coverage just like the original bad tags, and none contains a full circle since each is in the carrying wild frontier.

The union of all actual word images of the null full triple sets is still plane null. Also discard all actual word images of the null sets
\[
                    (B_{P,i}\cap I_P)\setminus E_{P,i}.
\]
These differences are null by the definition of support of a finite Borel measure in a second-countable space, and the actual word set is countable. Choose a starting point in the positive-area bad infinite-orbit tag outside these discarded sets. Its full physical orbit never reaches full triple contact. As one actual bad label is carried to each successive point, WILD-LOCUS forces exactly two closed owners there, both bad. Every such bad infinite-orbit occurrence belongs to its essential tag by the second exclusion. Consequently this point's infinite full physical orbit is also an infinite orbit of the graph using only essential tags and their rigid transports.

## 2. Apply triple recurrence to the essential tags

The [bad-only recurrence argument](../round-17/triple_recurrence_without_rim_marks.md) works verbatim for these compact tags: partner uniqueness on a compact set away from their own triple intersection, isometric transport, and the no-full-circle property are the ingredients. Alternatively take a simple infinite physical ray. Uniform absent-third clearance away from the essential triple set gives a finite itinerary list on compact safe states and hence periodic rigidity unless the ray recurrently approaches essential triple contact. An irrational rotation centered at a reference point does not evade the simple-physical-ray argument, since the reference point either repeats or would plant a circle; the compact tube argument in the cited note deals with reference limits.

Thus the chosen orbit accumulates at a point of some \(\bigcap_{i=1}^3 E_{P,i}\). A distinct infinite physical orbit cannot accumulate at a finite physical orbit, by the [saturated disk lemma](../round-16/charged_orbit_infinite_bad.md). The limit point is therefore an actual closed triple point of infinite physical orbit, in all three essential supports. The argument needs no relative local connectedness of the essential supports.

For the [one-irrational-angular-generator whole-carrier](angular_carriers_and_positive_bad_area.md) lane with finite full triple sets and nonzero charge, the positive-area premise is supplied by the whole-carrier direction argument, so the stronger simultaneously essential conclusion applies. A genuine distinct-host counterexample must realize this local distribution in that lane. The result does not show a density lower bound at the triple point or force the three area contributions to coincide on a positive-area set.
