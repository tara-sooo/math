# A crossing propagates actual joint ownership around every later corner of a carried true rim

## Whole-tail theorem, not a convex-mask test

Let U,V be two disjoint connected nonempty open plane sets, A=cl U, B=cl V, so U misses B and V misses A. Suppose A is in a closed Jordan disk D and P is a simple closed **subarc** of its true boundary, wholly in A. Parameterize P injectively from first end to last. Suppose a relative interior point x splits P, that some earlier point t of P misses B, and that B has a true arc through x crossing the boundary of D locally there: arbitrarily near x its two local sides give points respectively inside and outside D. It suffices that the appropriate actual segment in B crosses the ordinary side of a polygonal D transversely. Then

* **every** point p of P strictly after x, **including its last endpoint**, is in B and is inaccessible from U (no arc from U landing at p);
* by closedness x belongs to B as well, without a claim that x itself is inaccessible;
* no convexity of D, second supporting line, host-cover proof, bound on the length of the arc, local connectivity of an unknown material frontier, or relation between the *post*-x directions and a fixed half-plane is needed.

In particular let D_i,D_j be the two isometric copies of the same original polygon that contain actual moved materials, and P_i,P_j simple portions of their respective original true-rim traces carried by those movements. If their ordinary sides cross properly, on each arc the side initially outside the other disk supplies t. On its *opposite* side **the entire continuation of the rim arc, past any number of real polygon corners, lies in the other actual material and is inaccessible from its own one.** Apply this separately to P_i and P_j. In particular these two complete folded tails are in *both actual frontiers*, not just in the two solid polygon masks. They can be carried back by **each** of those two material isometries. Their images need not still be boundary pieces of both labels back in the original host.

This extends the [straight support-tail theorem](https://github.com/tara-sooo/math/blob/2548806ce4f2277ee269f8ccca0e45162949dfeb/research/regular-polygon-dissection-wild-boundary/round-37/crossing_support_arms_inaccessible_tails.md), whose criterion tested the inward half of a single straight segment only.

### Proof

Fix p after x. If p is accessible from U, or p is outside B, construct a simple arc eta from t to p whose open part is in int D and which avoids V. In a B-free neighborhood of t choose a sufficiently small boundary chart of the Jordan disk, one endpoint on its boundary and the rest in int D. The interior half-chart meets U since t is in cl U, and a short arc in it connects t to a point of U without meeting B. At p use the same construction if p misses B, or its hypothesized access with open part in U. Connect the inner ends by a path in the connected open U. This gives a t-p path avoiding V with all points other than its endpoints in the open disk; trim loops to a simple arc. The accessible endpoint itself belongs to A, hence is not in V.

The union of eta with the whole subarc P[t,p] is a Jordan curve. These arcs meet only at t,p since the connecting arc's interior is in int D. Nothing changes if P[t,p] goes through many corners. The open exterior of D is in the unbounded component of this Jordan curve, and on a sufficiently small two-sided chart about x the portion on the int D side is in the bounded component (eta is compact and stays away from x). The transverse arc in B has points in both *open* components. Since B=cl V, each component therefore meets V. This contradicts connectedness of V, which is disjoint from the Jordan curve. Applying the argument for every p beyond x proves both assertions. With polygonal hosts and ordinary straight sides the local chart is simply a Euclidean half-disk.

A useful equivalent way to use the obstruction: if a post-crossing continuation of an actual carried true rim reaches any **own accessible** point, or just exits the other material's known convex outer mask, this crossing is impossible. An actual exclusive corner or open exclusive true-rim mark on that far continuation is one such accessible point. It need not be on the crossing's straight support.

## All regular polygons: an explicit one-semicircle bound for a bent tail

These are two copies D_i,D_j of the SAME original regular n-gon in the *receiving* tag; the other host can have any side count. Write their circumcentres c_i,c_j and common radius R. A true original vertex p of D_i met on the inward continuation belongs to the **actual** moved material of j by the theorem, hence in D_j and its closed circumdisk. Since |p-c_i|=R, writing t=c_j-c_i, this gives

    (p-c_i) · t >= |t|²/2.                                      (1)

If t=0 but the two regular polygon frames differ as sets, not even **one** vertex of D_i is in D_j: its intersection with the common circumcircle consists exactly of its vertices, and regular n-gons of common centre with one vertex in common coincide. If the sets coincide, their two ordinary sides cannot cross properly. Thus in the concentric proper-crossing case the entire inward continuation must stop strictly **before** the first following true vertex.

If t is nonzero, all its inward-tail true vertices lie in the explicit circular cap centred on the direction t of angular half-width arccos(|t|/(2R)), strictly smaller than a right angle. If a proper crossing exists then |t|<2R, since two circumdisks at distance 2R cannot contain two intersecting ordinary segments with a transverse four-direction neighborhood of the intersection. Therefore at most

    floor( n arccos(|t|/(2R)) / pi ) + 1

distinct consecutive vertices of D_i can occur on the complete inward continuation, even if that continuation folds repeatedly. In particular no collection of its true vertices has convex hull containing its own centre. For even n it cannot contain an antipodal vertex pair; at most n/2 vertices are possible. The same assertions hold in the other direction with t negated. Relative displacement equal to any fixed lower bound gives the correspondingly sharper cap; neither frame freeness nor a dense translation hypothesis is required.

The new conclusion depends on the full genuine rim segment and a transverse encounter; one cannot apply it to two arbitrary drawn polygons without the closed named membership of their arcs. For a candidate having disjoint bent packets or merely endpoint contact it says nothing. In particular it is not an exclusion of every triangle–square pose or of every pair of regular polygons.
