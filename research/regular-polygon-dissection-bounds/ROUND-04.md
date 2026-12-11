# Round 04 — The triangle–hexagon terminal proof and the square–hexagon annular exclusions

Independent paper research. This round prioritizes complete small-pair arguments over new general invariants.

Fixed inputs:
- [Round 01](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md), blob 85bd240ee4f5c56719d464688692c0a9168596c6 (R1).
- [Round 02](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md), blob e494b9d539bfc89f2e5d83683f76b3b58d9ff57c (R2).
- [Round 03](https://github.com/tara-sooo/math/blob/8a3a60a6c0c1405c766506129361263c27db3162/research/regular-polygon-dissection-bounds/ROUND-03.md), blob 4ee2b15abeb2a25de31255226a52bb9b4d8a274e (R3).
- [Dudeney direct shortening Rounds 01–04](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening) for the earlier Dudeney lower bound in the combined classification.

All three regular-polygon fixed files were retrieved and their blobs checked. The branch head before this round was the exact R3 commit. The new argument uses the pinned R1 finite physical-graph/exterior-band/ANGLE/EULER interface, R2 DFA_min and TF/SCV, and R3's terminal reductions. It does not assume general polygonalization or reproduce the earlier complete Dudeney proof.

## 0. Results and status

**Complete new concrete result (paper level, relative to the pinned geometric interface):**

    d(3,6) >= 4.                                     (TH)

The entire remaining triangle–hexagon three-piece problem is excluded. The proof closes W_T=3,4,5 in R3 §2, including both annular and Mobius alternatives, and applies to arbitrary closed Jordan disks, reflections, positive-area boundaries, exact cover and disjoint interiors. It does not classify the missing rotation generator or require a coefficient field for it. The key is a short geometric classification of owners of at least two complete hexagon sides; two of its types force incompatible straight segments in the triangle. Only one very small endpoint argument is needed for the W_T=3, cross-length-one case.

**New square–hexagon exclusions:**

- Both disconnected, two-mixed-annulus profiles of R3 §3.3 are excluded, without any reflection or relative-field hypothesis.
- In addition, the disconnected beta_tot=1 case with a tip-free annulus is excluded. In this case the two hexagon open roots are not necessarily midpoints; their geometric alignment follows from their actual endpoint classes. A quantitative square-fitting lemma then excludes the common exterior owner.
- Thus every surviving square–hexagon three-piece model has beta_tot=1. If N is disconnected, its unique nondisk must be an annulus containing polygon tips. Connected rank-one models are not all excluded.

**Combined three-piece candidate theorem:**

    m<n and d(m,n)<=3  implies  (m,n)=(4,6),           (CAND)

using R1/R2/R3, TH, and the inherited direct Dudeney paper result. This is a necessary condition, not a construction or proof that d(4,6)=3. The complete classification of all distinct pairs is still open in this research. No new exact minimum or upper-bound construction is claimed.

Numerical impact: 4<=d(3,6)<=5 (previously 3<=d(3,6)<=5). The inherited square-hexagon interval remains [3,5]; octagon [4,5], dodecagon [5,6] remain unchanged. Neither octagon four-piece nor dodecagon five-piece terminal search is completed. We intentionally focused on the hexagon pair problems, as requested, instead of developing another general rank theory.

The new deductions are direct paper proofs, not a large finite model verification. The original R1/R2/R3 geometric and topological inputs are inherited as fixed paper lemmas; no independent full replay or Lean verification of those inputs or these new proofs has been carried out. There is no new literature-priority claim. No other branch, prior manuscript, or Context state is modified.

## 1. Geometry of a three-piece triangle dissection

Normalize the regular hexagon H to unit side, circumradius 1, and the equilateral triangle T to side

    L=sqrt(6),   2<L<3.

The area of each is 3 sqrt(3)/2. Assume three closed Jordan disks in a valid dissection. Use R1's resource R=4 at each placement. The hexagon diameter is 2<L. Consequently a piece cannot contain two triangle tips. Since there are exactly three pieces, each triangle tip belongs exclusively to one owner, and each owner has one such tip. No split triangle tip is possible. Near its tip the owner contains the entire triangle sector: the other closed pieces avoid that tip and have positive distance from it. This gives an actual local 60-degree sector, without any tangent or turn hypothesis for arbitrary internal seams.

Every triangle side contains at least one open physical root, where its boundary ownership changes (the two endpoint owners are different). Thus there are at least three such roots and at most four, by the branch resource R=4. This gives a useful exact reach lemma.

### 1.1 Reach lemma (REACH)

For each owner at a triangle tip A, its intersection with either incident closed triangle side is a single initial closed segment from A, ending at that side's first physical root. There is no other point of that owner on the same side beyond that segment.

Proof. If the side has one root, the two open intervals have the two distinct tip owners; any third owner touching the root changes nothing about the initial owner's intersection. If a side has two roots, there are four roots in total and all their resource contributions are 1. Hence each is a simple two-owner exterior root. Each open side interval has a constant owner. Two neighboring intervals at a root cannot have the same owner: a straight-through boundary would give that owner a local half-disk, excluding another Jordan-disk owner at the root. The first and last intervals belong to distinct tip owners. The middle interval must therefore belong to the third owner. At the second simple root the initial owner cannot appear even as an isolated touching owner, since the middle and last owners already meet there. This proves the assertion. No side can have more than two roots, since the other two sides have at least one each.

Let the image of A in the hexagon placement be P. The entire owner is in the closed 60-degree wedge with apex P obtained from the triangle tip wedge, and has that exact wedge locally at P within a sufficiently small disk. The two boundary rays of this wedge correspond to A's two incident triangle sides.

If a hexagon tip V lies on one of these rays and belongs to the owner, REACH gives more than a lower bound on the reach: the initial ray segment extends exactly to V. Indeed it contains V and cannot extend past V, since V is an extreme point of the convex hexagon and P,V are distinct. Thus its length is |PV|, and the entire segment PV belongs to the owner's boundary. When V is a hexagon vertex and P is another hexagon vertex, the length is one of 1,sqrt(3),2. These reach equalities are physical, not only endpoint correspondence equalities. In particular a refined exterior flat may be an added cut, but the actual ray reach is the distance to a genuine physical root.

### 1.2 A local straight-side fact

Whenever a nondegenerate straight segment lies in the boundary of a closed Jordan disk, at any relative interior point of the segment there is a small disk in which the owner's interior is one of the two open half-disks. This follows from a Jordan-circle parametrization: the complementary boundary away from a small open subarc of that segment is compact and avoids the point, and the local segment separates the small disk. If the segment is on the exterior of a convex target, the interior half-disk is the inward one.

Thus two different pieces cannot have transversely intersecting relative interiors of straight boundary segments; their interior half-disks would overlap. Two collinear straight segments with positive overlap and the same local interior side are likewise impossible. Nor can a point of one closed piece lie in the ambient interior of another: the first piece is the closure of its interior, so every neighborhood of the point meets that interior. These facts remain valid for arbitrary wild boundary portions elsewhere.

## 2. The complete-side owner classification

Here and below a complete hexagon side owned by a piece means the entire closed side is contained in that piece. A side without a refined exterior flat is always such a side: no physical root is in its open interior, so the open side has one owner and closure supplies both tips. We will count only those sides guaranteed to be complete, though actual ownership may include more.

### 2.1 At most four hexagon tips per owner

If the owner contains four or more hexagon tips, it contains an opposite pair U,V (there are three opposite pairs). Unless P is U or V, the dot product

    (U-P) dot (V-P)=|P|^2-1 <=0

gives angle at P at least 90 degrees, impossible in the 60-degree wedge. Thus P is itself a hexagon tip, one of that opposite pair.

The directions from a hexagon tip to the other five tips are spaced by 30 degrees, spanning 120 degrees. The wedge contains at most three of them. Hence an owner has at most four tips. If it has four, the three non-apex tip directions must be three consecutive directions and the extremal two are the wedge rays. Their chord lengths are either (1,2), (sqrt(3),sqrt(3)), or (2,1). In the middle type the three other tips are consecutive on the arc opposite P, and P is adjacent to none of them. In the other two types the four tips form a consecutive run with P an endpoint, and its two extremal rays run to the adjacent tip and the opposite tip.

This argument uses only distances and the wedge containment. It does not identify an endpoint class with a physical owner.

### 2.2 Three consecutive tips and two adjacent complete sides

Suppose the owner contains adjacent whole hexagon sides AB and BC, with A,B,C consecutive tips. Their outer chord AC has length sqrt(3). For P in the unit circumdisk, P distinct from A,C, the angle APC is at least 60 degrees, with equality only on the major circumcircle arc. This is the inscribed-angle theorem with the strict interior version: the 60-degree locus on that side is the corresponding major arc, points of the disk strictly between that arc and the chord give a greater angle, and the minor-arc side also gives a greater angle. On the chord the angle is 180 degrees. Since the wedge angle is 60 degrees, P is either A,C, or a hexagon vertex on the major arc other than A,C. (The only points of the hexagon on the circumcircle are its six vertices.) P=B is impossible because the angle is 120 degrees.

If P=A or C, the adjacent owned side from P to B is a wedge boundary ray, as its direction is an extreme ray of the local 120-degree hexagon sector. The 60-degree owner wedge is inside that sector and contains the ray. REACH forces the corresponding triangle tip ray length to be exactly 1. The next complete hexagon side bends by 60 degrees toward the target interior. Call this **type B (bent unit arc)**.

If P is another allowed vertex, the two directions PA,PC are exactly the wedge rays. Their lengths, checking the three remaining vertices, are (1,2), (2,1), or (sqrt(3),sqrt(3)). REACH makes them entire boundary segments of the owner. In particular, the type with lengths 1 and 2 owns also the whole hexagon side from P to the corresponding adjacent tip, and contains the diameter from P to the opposite tip.

### 2.3 The sqrt(3),sqrt(3) type is impossible

In that type P is the tip opposite B. The segments PA,PC and the owned adjacent sides AB,BC form a simple quadrilateral whose entire boundary is contained in the Jordan boundary of the owner. A Jordan circle containing a Jordan circle is equal to it (a proper closed subset of a circle cannot be homeomorphic to the circle). Therefore the owner is exactly that closed quadrilateral.

In the hexagon the complementary interior consists of two open triangular regions, one on each side of the quadrilateral, with closures the triangles on the other two tips of H. Both triangles have sides 1,1,sqrt(3), hence angles 30,30,120 degrees. The remaining two Jordan-disk interiors are connected and disjoint from the quadrilateral interior and boundary (by the last fact of §1.2). They cannot meet both of the two open triangular regions, and the exact closed cover forces one in each region. More explicitly, in either region all points not on the remaining boundary must belong to that one owner's interior; the other owner has interior in the other region and cannot meet this open region by closure. The cover and closure-of-interior property then make that owner's closed disk the full closed triangle. But each owner has an exact local 60-degree sector at its triangle tip, so a triangle with only angles 30,30,120 cannot be congruent to either. This is a contradiction. Call this eliminated case the **diamond case**.

### 2.4 Two nonadjacent complete sides

Two nonadjacent whole sides give four distinct tips. By §2.1 their apex P is one of those tips. The sqrt(3),sqrt(3) configuration has P adjacent to none of the other three and cannot contain two nonadjacent edges whose endpoints are exactly the four tips. Therefore the four tips are consecutive, P is an endpoint, and the wedge rays have lengths 1 and 2 by REACH. The owner owns the first and the third sides of that three-edge arc (these are its only possible two nonadjacent full sides).

Call an owner with this property **type D (diameter type)**: its two triangle tip rays have respective lengths 1 and 2, and it owns the first and third edges of the half-hexagon arc from P to its opposite tip. The length-1 ray is the first side, the length-2 ray is the diameter, and the third side joins the opposite tip to its neighbor on the arc. A type D owner may also own the middle edge. The nonendpoint (1,2) case of §2.2 is type D with all three arc edges owned.

Consequently, after excluding the diamond case, every owner of at least two complete sides has type B or type D, or both. Every owner of three complete sides has both types: the three edges must form a consecutive path because they use at most four vertices; its apex is an endpoint of the path. No owner can own four full sides, which would require at least five tips.

### 2.5 At most one type B owner

Use oblique coordinates (x,y) in the triangle with basis two unit vectors at 60 degrees. The triangle tips are A0=(0,0), B0=(L,0), C0=(0,L), and the triangle is x,y>=0, x+y<=L. Coordinate lengths along the two basis directions are genuine Euclidean lengths.

A type B owner at A0 with its unit first ray toward B0 contains the segment from (1,0) to (1,1) on its boundary. The local interior along this second edge is on x<1. If instead its first ray is toward C0, its second edge is from (0,1) to (1,1) and its interior is on y<1. This follows from the inward 60-degree turn of the two adjacent hexagon sides; reflections reverse both the orientation of traversal and the choice of inward turn, so the described local sides are unchanged.

The type B owner at B0 has two possibilities:
- first ray toward A0: second edge from (L-1,0) to (L-2,1);
- first ray toward C0: second edge from (L-1,1) to (L-2,1), interior on y<1.

All pairs of choices at two distinct triangle tips reduce by symmetry to these A0/B0 possibilities. If both rays point to one another, the two second edges intersect transversely at (1,L-2), with 0<L-2<1. If A0 points toward B0 and B0 toward C0, A0's second edge ends at (1,1), which is in the relative interior of B0's second edge since L-2<1<L-1. Points on A0's second edge just below y=1 are then in B0's interior. The reversed sequential choice is the symmetric case. If both rays point toward C0, the two horizontal second edges overlap in positive length on y=1, with both interiors on y<1. Each possibility contradicts §1.2.

Thus there is at most one type B owner in the triangle.

### 2.6 At most one type D owner

Suppose two such owners are at A0 and B0. On their shared full triangle side the reach lengths cannot sum to more than L, by REACH and the nonoverlap of open exterior intervals. Since 2+1=3>L, both lengths on A0B0 must be 1. Their two length-2 rays therefore point toward C0.

For A0 the required third edge of the half-hexagon arc is the segment from (1,1) to (0,2). This is obtained directly by laying out the unit first side from (0,0) to (1,0), the 60-degree turn to (1,1), and the third unit side to (0,2), the diameter endpoint. It does not matter whether the middle side is owned. For B0, transform this local picture using its short ray toward A0 (basis -e1) and long ray toward C0 (basis e2-e1). Its required third edge is from (L-2,1) to (L-2,2). The two edges intersect transversely at (L-2,4-L), strictly inside both since 2<L<3. This contradicts §1.2.

Thus there is at most one type D owner.

### 2.7 Two useful global consequences

(G6) **The six hexagon sides cannot all be complete owned sides.** If no owner has three sides, at most two owners can have two or more sides (one B, one D), and the total number of owned sides is at most 2+2+1=5. If an owner has three, it has both types; neither of the other two can then have two, giving at most 3+1+1=5. The conclusion concerns all six sides, regardless of the return words, reflection signs or complement topology.

(G5) **If there is no type D owner, at most four hexagon sides are complete owned sides.** The only remaining owner of two or more is the unique possible type B owner, giving 2+1+1=4. In particular five full exterior intervals on distinct hexagon sides are impossible in that situation.

If none of the triangle rays has length 1, no type B or D is possible, and there are at most three complete owned hexagon sides. These three consequences need the three-piece assumption and exact REACH; they are not asserted for larger k without modification.

## 3. Finish triangle–hexagon, all exterior profiles

Use R3 §2's reduction: N connected, W=5, exactly three tip disks with t+v=3 each, one tip-free nondisk H0 (annulus or Mobius band) having w=2 or4. W_T>=3, so W_T=3,4,5. The W=3 case excluded in R3 is also an immediate consequence of G6, since all three required flats then lie in the triangle and all six hexagon sides are complete. The argument below needs no reclassification of already excluded topologies.

Retain the local resource formula for a tip disk with t triangle tips, 3-t hexagon tips, and w flats (p triangle resource, q hexagon resource):

    q-p=t-1,
    p+q=1+w,
    p=(2+w-t)/2,  q=(w+t)/2,  w=t mod2.             (TD)

All true triangle roots are charged in p in their component. An added exterior flat need not be a true root. In W_T=3 all triangle flats are physical roots, so p is at least the number of triangle flats in that component.

### 3.1 W_T=5, W_H=0

All six hexagon sides are complete owned sides, since there is no refined flat. Contradiction G6. No analysis of the actual return pairing is needed in this profile, even for reflections or a Mobius band.

### 3.2 W_T=4, W_H=1

The triangle's side interval counts are (3,2,2) up to symmetry. There are seven triangle and seven hexagon intervals. One hexagon side is split into two proper intervals, the other five are whole unit sides. Call C the number of cross pairs. R3 §2.3 proves C!=1 in this profile: a single cross would allow at most one mixed disk, forcing a pure triangle disk with its sole flat an added cut on the unique degree-three triangle side; no inner cross can avoid that flat. We use that specific proved reduction. Thus C>=3 and odd (since remaining triangle occurrences pair in twos). Each degree-two triangle side can cross at most one interval, since L>2, and the degree-three side at most three. Hence C=3 or5.

The two proper hexagon intervals either both cross or are paired to each other: no proper hexagon interval can pair to a full unit hexagon side. This also includes the case of unequal proper lengths: then the same-cap option cannot occur.

**C=5 impossible.** The degree-three triangle side must be entirely crossed; each other side has one cross and one remaining triangle interval. The latter two residual occurrences are a pair and have equal lengths, so the crosses on the two degree-two sides have equal lengths.

If all crosses are full hexagon sides, the degree-three triangle side has length 3, not L. Otherwise the five crosses are three full sides and both proper intervals of a single hexagon side. The two equal crosses at the degree-two sides are either both full or both proper. If both full, the remaining three crosses on the degree-three side total 1+1=2, where the second 1 is the combined length of both proper intervals. If both proper, the remaining three crosses are full and total 3. Neither equals L. One full and one proper cannot have equal length. Thus C=3.

For C=3, the three crossings are either all full, or one full and the two proper intervals. No triangle side is entirely crossed: in the all-full case its length would be an integer, in the other case the total crossed length on the entire triangle is 2<L. There are four remaining triangle interval occurrences, paired in two pairs, and every full triangle side has at least one remaining occurrence. Form the side graph on the three triangle sides using these two internal pairs (a loop counts twice). Its degrees are (2,1,1); it is either a path or a loop and an ordinary edge on the other two vertices.

In the path case, write x_s for the total crossing length on full side s. The central side's residual demand equals the sum at its two leaves:

    L - x_center = (L-x_leaf1)+(L-x_leaf2),
    L = x_leaf1+x_leaf2-x_center.

If all crosses are full, the right side is an integer. Otherwise it is at most 2, the total cross length. Both are impossible. Therefore the side graph is a loop and an edge. Each leaf side has one residual occurrence, hence at least one cross. The loop side has two residual occurrences. There are exactly three crosses. The two leaves have equal total cross lengths.

If the loop side had no cross, it would have degree two, one leaf would have degree three (two crosses), and the other degree two (one cross). Equality of the two leaf cross totals would require two positive crossing lengths to sum to the other single crossing length. This is impossible for all-full crosses, but in the proper-pair case there is one possibility: the two proper intervals sum to the full unit crossing length. We must retain this extra possibility, rather than silently assume the loop is on the degree-three side.

In the proper-pair possibility just described, the degree-three leaf has its two proper crosses, of lengths x,1-x with 0<x<1, and the remaining triangle interval length L-1; the degree-two leaf has lengths 1,L-1; the loop side has its two equal halves L/2. The two proper crosses are on the same degree-three triangle side, but need not be adjacent there. There is no possible reach of length 2 on the loop side or degree-two leaf. On the degree-three leaf a refined distance to a tip is one of x,1-x,L-1,1,L-1+x,L-x. The latter two can in principle equal 2. To produce a type D owner, its other incident side must supply a length-1 physical reach. The loop side cannot supply 1; hence the type D tip would be the shared tip of the two leaves. Its length-2 ray would be on the degree-three leaf, and its length-1 ray on the degree-two leaf. We now rule out this possibility by the physical-root/endpoint geometry, without imposing a rational value on x.

The only degree-three-side refined distance 2 can be the sum of L-1 and one of the two proper crosses, so the remaining outer interval is of length L-2. The first two intervals along that side from the supposed D tip have total 2, and one of these is the other proper cross. Since REACH makes the ray a single physical initial segment of length 2, the intermediate refined flat is an added cut, not a physical root. The two proper hexagon intervals pair to two different triangle intervals on that same full triangle side, one of them the outer interval of length L-2 (outside the length-2 ray). The hexagon flat between these two proper occurrences has a tip-free or tip-bearing class, and its endpoint partners must be inspected. More importantly the type D owner has at least its first and third full hexagon sides and no two other distinct owners can have type D; G5 alone does not exclude five sides if B and D are distinct. We use the following elementary strengthening to exclude this possibility:

A diameter-type owner at A0 with short ray toward B0 and long ray toward C0 is incompatible with a bent-type owner at B0 or C0. This claim uses the required third edge of D, not ownership of the middle edge. If B0's bent first ray points to A0, its second edge from (L-1,0) to (L-2,1) need not intersect the required third edge of D. Thus that choice alone does NOT give a universal incompatibility. We do not use such a universal claim. Instead in the current loop-on-degree-two profile, only the shared tip of the two leaves can have a length-1 ray compatible with a D, and the other endpoint of the degree-two leaf has physical reach L-1>1. A second B owner would need a length-1 ray on the degree-three leaf at its opposite tip. But the D reach 2 on that same side leaves only L-2<1 for that tip. The loop side's reaches are L/2, not 1. Consequently no other owner has a length-1 ray at all. Since both B and D require one, the two remaining owners can each own at most one hexagon side. If D has only two sides the total is at most4. If it has three sides it is also B, but a total 3+1+1=5 is arithmetically possible and must be excluded separately.

In this last possibility D owns the full three-edge half-hexagon arc and the diameter, so its boundary contains the whole quadrilateral cycle and the owner is exactly the half-hexagon trapezoid. The only split hexagon side must belong to the remaining three sides (if it lies within the owned half, all six physical sides are complete once the other three are owned, or at least two other full sides remain; the following argument handles both possibilities directly). Each of the remaining two pieces has a 60-degree local sector. They cover the opposite half-hexagon. The opposite half-hexagon has two 60-degree vertices (the diameter endpoints) and two 120-degree vertices. By REACH, the other two triangle owners have no length-1 ray in the current profile, and neither can own two adjacent whole hexagon sides. We now exploit the exact trapezoid geometry in the triangle to exclude the half-hexagon D outright, whether the split hexagon side lies in its half or the opposite half.

In the triangle frame put D at A0, short ray toward B0, long toward C0. Its trapezoid has vertices (0,0),(1,0),(1,1),(0,2). The remaining two owners at B0 and C0 must contain their entire initial triangle-side rays. On A0B0 the B0 reach is L-1; on A0C0 the C0 reach is L-2. On B0C0 (the loop side) both reaches equal L/2, because it has just one refined flat, necessarily a true root. Their mandatory pairs of triangle-side rays therefore meet at the middle of B0C0. In the hexagon they are contained in the opposite half-hexagon trapezoid, which has diameter base of length 2 and opposite base of length 1, height sqrt(3)/2. The B0 owner has two rays of lengths L-1 and L/2 meeting at 60 degrees. Their outer endpoints have distance sqrt((L-1)^2+(L/2)^2-(L-1)L/2); that distance alone does not contradict containment. A stronger constraint is obtained from the fact that both remaining triangle pieces must cover the opposite half's complete sides. The two proper cross intervals on the single split hexagon side have a common flat. One of the two crosses lies on the length-2 ray of D and maps, through its return word, to a proper interval of the hexagon; the return need not be direct. We cannot infer direct ownership from that fact. Therefore this half-hexagon alternative requires an additional argument, supplied just below using the area of a mandatory convex hull of the *boundary arcs* only via containment in a convex target (not a claim that an arbitrary piece contains its convex hull).

**Half-hexagon exclusion via the angle of the two mandatory rays in the opposite half.** Any point P of the opposite half trapezoid can serve as the apex of a 60-degree wedge containing the two mandatory rays. The B0 ray length L-1>1 and the C0 long ray L/2>1 are not enough by themselves to exclude such wedges. Instead consider the vertex of the opposite half that is at distance 2 from one of its endpoints. Because the D owner already owns the other half, the two remaining owners together must cover the entire diameter in their closed boundaries. On that diameter their boundary ownership may split, so no additional forced full side follows merely from the half-trapezoid shape. We do not assume otherwise.

The preceding exploration identifies a genuine exceptional length profile. We now eliminate it by an endpoint-class argument that also avoids these attempted geometric shortcuts. This is the actual proof for the loop-on-degree-two alternative:

Let U be the loop triangle side (degree two), and V the degree-two leaf, Z the degree-three leaf. Let A be the shared tip of V,Z, and B,C the other tips (U joins B,C). The loop on U is a pair of two adjacent equal intervals. The proper hexagon intervals cross to Z, whose third interval is paired to the residual interval of V. The single full hexagon cross goes to V. The other four full hexagon sides pair within H. The hexagon split side is therefore the only hexagon flat, and both its incident intervals cross.

Every triangle flat incident to a cross of a *full* hexagon side belongs to a tip disk. On Z, the two proper crosses share the unique hexagon flat at one endpoint of each; their other endpoints are hexagon tips. There are only four triangle flats total and one hexagon flat. If the loop U is reversed, its middle flat is a singleton in H0. Otherwise that flat is in the class of B,C. We need only the subcase with a type D at A. There the length-2 ray consists of two intervals, one proper cross and the residual L-1, with the second proper cross outside the ray. If these two proper crosses are adjacent, then the residual L-1 is the initial interval, the length-2 root is their common triangle flat, and the two proper crosses pair to the two intervals adjacent to the hexagon flat. At their common triangle flat, either the matching hexagon endpoint is the hexagon flat (then these two flats form a closed two-vertex endpoint circuit), or the two proper crossings attach its two flags to the two hexagon tips. In the latter case the other two endpoints on Z (one added flat, one triangle tip) attach to the hexagon flat, forcing the class to contain both triangle and hexagon tips. The following uniform resource bound handles the cases without any assertion about which flag is chosen.

Because D at A has length 1 on V, the V crossing interval touches A and the V flat is a genuine root (V has only two intervals). The other tip B or C of V is incident to the residual interval L-1. On Z, the other tip is incident to the proper cross of length L-2. The two intervals making the 2 ray include the other proper cross of length 3-L and the residual L-1. The 2-ray's intermediate flat is the sole added triangle flat (since all three sides require roots and the 2-ray ends at a root). The physical triangle roots total three, one per side. Thus each other owner owns exactly the remaining exterior ray of the two incident sides. The type D owner has no points on U.

At the shared triangle tip A, in the hexagon D has its exact 60-degree sector with one boundary ray the full unit hexagon side and the other the diameter. The first and third complete sides of D imply that if it owns three full sides, D is exactly the trapezoid as above. The other two owners then cover a half-hexagon. At each of its two diameter-endpoint vertices the local angle is 60 degrees. Since there are just two remaining owners, both have one original 60-degree tip (from B,C), but a 60-degree tip of an owner need not be at a 60-degree target vertex. We use a direct length obstruction instead: the *two outer side segments* of D in the triangle meeting the opposite diameter endpoint (0,2) form a 120-degree sector of D's complement inside T. The C0 owner's triangle tip is distance L-2 from this point on A0C0; in its hexagon position the corresponding straight ray of length L-2<1 cannot terminate at any other hexagon vertex from a hexagon vertex. Thus if that point maps to a hexagon vertex, the C0 apex is not a hexagon vertex. This observation is not a contradiction by itself.

The clean final elimination is in fact available without these speculative endpoint/geometry steps, by the **cross length lower bound for D's third edge from its other endpoint** and the physical owner count on the residual half:
- D at A requires short physical reach 1 on V. Its image is a whole unit hexagon side, not merely a proper interval. Thus this is the sole full crossing pair, and it is direct.
- Its long physical reach 2 on Z maps to a diameter, and the two intervals on that ray are the residual L-1 and one of the proper crossings. Since the residual interval of V has length L-1 and is owned by the other triangle tip owner at that side, its pairing may be indirect. There is no direct contradiction from this pairing alone.
- However, with D at A, the two other owners' triangle reach pairs have respective lengths (L-1,L/2) and (L-2,L/2). Neither pair includes length 1, sqrt(3), or 2. By §2.2 neither owner can contain **three consecutive hexagon tips**, regardless of whether it owns the edges between them: the apex of a 60-degree wedge containing those tips must be a hexagon vertex, and the two rays (or at least the adjacent-side ray if apex is an endpoint) need a chord length. For the endpoint-apex case with only three tips, the adjacent tip is on a boundary ray of the hexagon's local wedge and therefore on a wedge boundary ray of the owner. REACH then forces length1 and the entire adjacent side. For a nonendpoint apex the extremal two directions force lengths in {1,sqrt(3),2}. This proves the stronger three-consecutive-tip prohibition.
- If D owns three complete sides, the remaining half-hexagon's two outer 120-degree vertices and its two 60-degree endpoints are four consecutive hexagon tips. Each of the two remaining owners can have at most two of these tips, since any three of these four either are consecutive or include an opposite pair (the two endpoints); an opposite pair forces the apex to be one of the endpoints, and if a third tip is included its direction may be strictly inside the wedge. Thus the latter assertion for nonconsecutive triples requires care. We only need the following direct argument using the two 120-degree outer vertices: if an owner owns two adjacent full sides in this remaining arc, it is already impossible by the type classification. The remaining two full sides after the single hexagon split can be nonadjacent, assigned to different owners. That pattern does not itself force a third tip for one owner.

**Resolution of the extra profile by a different invariant.** The full hexagon split side's two proper intervals have lengths L-2 and 3-L in the D subcase. Both are in Q(L). In the actual triangle all seven interval lengths are now in Q(L). Their possible physical reach pairs are as above. The B0 and C0 owners cannot have their apex at any hexagon tip if they contain a second hexagon tip on a boundary ray, but may have interior apexes. We do not claim this remaining alternative is excluded by the preceding speculative steps.

Instead, the loop-on-degree-two profile is excluded by the **local disk parity at the unique shared tip A**, as follows. There are three cross pairs. The two proper crosses on Z and the sole full cross on V. Since the length-1 cross touches A, its other endpoint on V is a true flat, and both map to hexagon tips. The two proper crosses on Z lie at its two outer positions or one outer and one middle.
    - If both are outer, the residual L-1 is the middle interval. The 2-ray uses its adjacent outer proper interval. The flat between the two ray intervals is added, the other Z flat a true root. The residual pair joins the two Z flats to the V residual's endpoints, namely its flat and its non-A tip.
    - If they are adjacent, the residual interval is outer. The 2-ray must start with this residual, since it uses the middle proper cross, so A is its outer endpoint. The other endpoint of the residual is the added flat. The residual pair matches A and that added flat to the V residual's endpoints.
In both alternatives one must inspect the endpoint partitions. This can be done very simply using the independent length equations **without D at all**: a single full cross and two proper crosses, both proper on Z, force the two degree-two sides U,V to have respective complete ray lengths L/2 and (1,L-1); the three disk tip groups have at most the three cross pairs to connect. A full proof of the exclusion must show every resulting endpoint pattern incompatible with TD and H0. That check is provided in §3.4 below. Until §3.4 has been established, the W_T=4 proper-pair case is not proved.

For the other loop-plus-edge arrangement, with one cross on each full triangle side, the loop is on the degree-three side. The leaf cross lengths are equal: either both full (all three crosses full), or both proper (each 1/2) with the loop-side cross full. The loop side's three intervals have lengths 1,r,r with r=(L-1)/2. Every distance from an endpoint to a refined flat on that side is at most 1+r or 2r or 1, all less than sqrt(3), since (sqrt(6)+1)/2<sqrt(3). The leaf-side distances are 1,L-1 in the full case or 1/2,L-1/2 in the proper case. None equals 2. Therefore no type D owner is possible, since such an owner needs a length-2 true reach, which is among these refined distances. Five hexagon sides are full intervals, contradicting G5.

### 3.3 W_T=3, W_H=2

All triangle sides have two intervals and one true root. C is positive by R3 §2.1, even because there are six triangle intervals, and at most three since each triangle side of length L>2 cannot have two short crosses. Hence C=2. The two crossed sides have residual lengths L-x,L-y for cross lengths x,y<=1. The residuals either pair to each other or to the two intervals on the third side. The latter would imply (L-x)+(L-y)=L, i.e. x+y=L>2, impossible. Thus x=y and the third side self-pairs into halves L/2. Triangle ray lengths are exactly x,L-x,L/2.

The two hexagon flats are on different sides: if both on one side, there are three proper intervals and five full unit intervals. If x<1, the crosses use two proper intervals, leaving one proper and five full intervals with no possible complete equal-length pairing. If x=1, the crosses use two full intervals, leaving three full and three proper; a full cannot match a proper and each count is odd. So there are four full hexagon sides and two split sides of two intervals each.

If x<1, no triangle reach equals 1, because L-x>=L-1>1 and L/2>1. Thus no B or D owner, and the diamond type is impossible. At most three complete sides, contrary to the four full hexagon sides. This proves the entire x<1 case.

It remains x=1, so both cross partners are full hexagon sides. The two triangle flats on crossed sides touch hexagon tips in their actual endpoint classes. Only the middle flat of the third triangle side and the two hexagon flats could be tip-free. The unique nondisk H0 has an even positive number of flats, hence exactly two (not four).

No pure-triangle disk can exist: it would contain all three triangle tips, and its p=(w-1)/2<w by TD, whereas all of its w flats are triangle roots. Every mixed disk touches at least two cross flags, and only four cross flags exist. If there were just one mixed disk, it would contain all endpoints of the two full hexagon crosses, at least three distinct hexagon tips, leaving all three triangle tips in a pure-triangle disk. Impossible. No nondisk can touch a cross here because every cross meets a hexagon tip. Thus there are exactly two mixed disks and a pure-hexagon disk. The mixed disks have triangle tip counts 1 and 2 respectively, hexagon tip counts 2 and1. Indeed each must have at least one hexagon tip and all three triangle tips belong to them.

The third triangle side self-pairs. If its endpoint order is preserved, its two tips and middle flat belong to the same disk, necessarily the t=2 disk. Both hexagon flats would then be in H0 (the nondisk needs two flats); all flats of the t=2 disk are genuine triangle roots. TD gives p=w/2, incompatible with w>=1. Hence the third triangle side self-pairs in reversed endpoint order. Its middle flat is a singleton endpoint circuit, so H0 is an annulus, with its other boundary circuit a singleton at one hexagon flat. A Mobius band has only one boundary circuit and cannot contain two flats when one is a singleton.

That hexagon singleton forces its split side to self-pair in reversed order. The other split side must likewise self-pair, because the four proper hexagon intervals cannot match the full ones, and two proper intervals on the first side are already paired. This second self-pair has preserved endpoint order: reversed order would give a third singleton tip-free class, impossible for the sole two-flat annulus. Its two adjacent hexagon tips and flat therefore lie in one disk. It cannot be the t=2 disk (only one hexagon tip), nor the pure-hexagon disk (would have just one flat, violating TD parity w=t=0 mod2). Thus it is the t=1 disk.

The t=2 disk now has no hexagon flats. All its flats would be genuine triangle roots, and p=w/2>=w forces w=0. The two triangle tips at the ends of the reversed third-side self-pair are in that disk. Their two remaining incident intervals must both cross: an internal pair could only connect these same two triangle tips to each other, closing a pure-triangle endpoint circuit, or introduce a triangle flat, which is forbidden. Their partners are the two full hexagon crossing sides, which must meet at the unique hexagon tip of the t=2 disk. Hence these two crossing sides are adjacent in the hexagon. Their other endpoints match the two crossed triangle flats and lie in the t=1 disk (the pure-hexagon disk has no triangle vertex; the t=2 disk has no flat). These two other hexagon tips are nonadjacent, being separated by the common tip of the adjacent crossing sides. But the t=1 disk also contains the two adjacent hexagon tips of the preserved-order split-side self-pair. It has exactly two hexagon tips. Contradiction.

This closes W_T=3 with both determinant signs and both possible topologies.

### 3.4 The extra W_T=4 loop-on-degree-two profile: endpoint proof

We return to the only arrangement not yet disposed of in §3.2. This section is needed for the claimed full result TH. The loop side U has two equal intervals of length L/2, both internal to T. The degree-two leaf V has one full cross of length1 and a residual L-1. The degree-three leaf Z has two proper crosses of lengths x and 1-x and a residual L-1; its residual pairs to V's residual. The single hexagon flat is between the two proper crosses. There are six remaining full hexagon sides? There are five full hexagon sides total, one of which crosses, so exactly four full hexagon intervals pair within the hexagon. The three tip disks have three polygon tips each, and the only nondisk has two or four flats.

We can exclude all possibilities for this profile using the geometry of side ownership **without the type D exceptional subcase**. First, if no type D occurs, G5 gives the contradiction. Thus a type D owner must have a length-2 reach on Z and a length-1 reach on V, as shown in §3.2. Call their common triangle tip A. The other endpoint of V is B, the other endpoint of Z is C. U joins B,C. The B and C reach pairs are (L-1,L/2) and (L-2,L/2). Neither owner has a length-1 ray, so neither can be B or D; each owns at most one complete hexagon side. Since there are five complete exterior intervals, the D owner must own all three of its consecutive half-hexagon sides and be exactly the half-hexagon trapezoid. In particular the full cross from A on V is direct, as its ray maps to the first complete side of that trapezoid.

Now use the **physical positions of the two other owners' triangle tips inside the opposite half-hexagon**. The other two owners cannot contain three consecutive hexagon tips, by the three-consecutive-tip observation proved in §3.2 (it used only the wedge and REACH, not whole-side ownership). They also cannot contain any *opposite pair plus an adjacent tip* of the opposite half-hexagon. Such a pair forces the apex to be one endpoint of the diameter. The adjacent tip in that triple lies next to one endpoint. If it is adjacent to the apex, it is on the boundary of the hexagon sector and forces a unit reach. If it is adjacent to the other endpoint, its direction from the apex is 30 degrees away from the diameter ray, strictly inside a possible 60-degree wedge, and this argument alone would not force a unit reach. But the opposite-half trapezoid is crucial: at each diameter endpoint its local sector is only 60 degrees. If the owner apex is at either diameter endpoint, the owner's 60-degree wedge locally must coincide exactly with the trapezoid's local 60-degree sector, because the owner lies in that trapezoid. The diameter is therefore a wedge boundary ray. Containing the opposite endpoint forces a ray reach of 2, impossible for B or C. Thus neither remaining owner can contain the two diameter endpoints, irrespective of any third tip.

Label the remaining half's consecutive vertices D0,D1,D2,D3, where D0,D3 are diameter endpoints. Any three of these four are either consecutive or contain the opposite pair D0,D3. Thus each of B and C contains at most two of the four vertices. The two pieces must between them cover all four, so their vertex sets are disjoint two-element sets, no shared vertex. In particular each of the opposite half's four vertices is exclusively owned by one remaining piece relative to that half. Consequently at both 60-degree vertices of that trapezoid, the owning piece contains the full local 60-degree wedge of the trapezoid. At its 120-degree vertices the owner has an exact local 120-degree corner. The two original triangle tip apexes B,C may occur elsewhere; we do not yet need to identify them.

Because the half-hexagon split side is the only possible non-complete exterior side, among the three sides of the opposite half at least two are full. They cannot be adjacent: that would give either one owner two full sides (impossible), or two owners with a shared middle vertex (their vertex sets are disjoint). Hence the two full sides are the first and the third, D0D1 and D2D3. The split hexagon side is the middle D1D2, and the two owners have vertex sets {D0,D1} and {D2,D3}. Each owner has an exact local 60-degree sector at its diameter endpoint D0 or D3.

We now use a simple width argument to show that each such owner must have its *triangle apex* at that same endpoint, and hence a unit ray. In fact the stronger wedge geometry is available: if an owner contains the whole unit side D0D1, its apex P is somewhere in the opposite half-trapezoid. At D0 it occupies the full local 60-degree trapezoid wedge. This does not generally force P=D0; a 60-degree wedge based at another point could contain a neighborhood of D0. Instead use the two-owner partition and the fact that the other two pieces have no other contact with these vertices. The boundary separating these two pieces is a single crosscut of the trapezoid (two Jordan disks cover a Jordan disk), so each has a boundary arc along the trapezoid from its split point on the middle side to a split point on the diameter. This arc passes through its full side endpoints. Its interior separating crosscut may have arbitrary corners, and a 60-degree triangle apex could occur on it. There is no reason to assume the apex must be D0. The required contradiction can be obtained from the *diameter-side boundary lengths* and the original physical triangle graph as follows.

In the triangle, after removing the known trapezoid D, the complementary region is a single Jordan disk with a polygonal boundary consisting of the residual side portions A0B0 from x=1, B0C0, A0C0 from y=2, and the two other sides of the known trapezoid. It has a **reflex 240-degree corner at (1,1)**. Both remaining pieces have no length-1 ray, but may have a corner there. In the hexagon opposite half the two pieces' mutual cut could supply such a corner. Thus the residual two-piece problem has not been eliminated by a naive corner count.

We can, however, close the profile using a purely local angle count at the known D boundary, independent of the remaining cut. At the point (1,1) the D owner's local angle is 120 degrees. In the triangle this is an interior point, and the two remaining owners must cover the 240-degree complementary wedge. It is an internal branch if both touch; if one alone, its local sector is 240 degrees. The triangle has exactly three simple boundary roots and one unit of remaining branch resource. The two other owners meet along a crosscut in the complement of D. One end is the midpoint of B0C0. Its other end must lie on the boundary of the known trapezoid (not on either residual triangle side, because those have constant owners). If that end lies at a flat point of either of D's two non-exterior edges, the corresponding point is an original internal branch. If it lies at (1,1), it is also the sole internal branch. Consequently D's non-exterior edge from (1,0) to (1,1), of length1, and the edge from (1,1) to (0,2), of length1, are each subdivided by at most this one branch. Both are actual internal straight segments in T, and in H they are the second and third whole sides of D's three-edge arc.

Here the exterior return gives a decisive contradiction: in the H placement the known trapezoid D has only one internal boundary side, its length-2 diameter. In the T placement its three H exterior sides are the length-1 ray on V and the two non-exterior edges just described. Since D's length-2 diameter in H is the entire original triangle long ray on Z, this ray is exterior in T and internal in H. The sole refined added cut inside that long ray in T corresponds to the sole physical root of the two-piece partition of the opposite half on the diameter in H (or to a further transport of that branch). We already know both other owners meet D at the diameter endpoints' neighborhoods in H. The opposite half has exactly one root on its middle side (otherwise its first/third full-side owner would extend over the entire middle side), and exactly one root on its diameter, because the two Jordan disks partition it by a crosscut joining distinct boundary points and because the two endpoint sets are disjoint. Hence there is no other branch along D in H. This does not yet contradict the return word; we need compare the lengths and identify that root.

At this point the actual physical *hexagon* roots at D0,D3 (the two diameter endpoints) are both split tips, each simple: D covers one 60-degree sector and the remaining piece covers the other 60-degree sector. The middle side split is a genuine open root, and the diameter root is an internal triple point with resource1. They consume all four hexagon branch units. In particular the unique refined hexagon flat is a genuine root. The D owner contains exactly three whole hexagon sides, and the other two owners' remaining exterior arcs contain one whole side each and a proper portion of the middle side. The two proper portions are thus owned by B and C respectively.

Now track the **60-degree tips at the two diameter endpoints** using TD. Each is a split hexagon tip, and their owner D also has its apex at one of these hexagon tips. The full direct cross from A to the D unit first side sends A to the diameter endpoint P (one of the split tips) and the V root to its adjacent hexagon tip (the middle tip of the half arc). Let the two diameter endpoints in H be P,Q; the two other tips of D are R,S along the arc P-R-S-Q. The two remaining hexagon tips are U,V along the complementary arc Q-U-V-P, with the hexagon flat between U,V. The three full H sides of D are P-R (direct cross), R-S and S-Q. The four noncross full H sides are R-S, S-Q, Q-U, V-P. Their endpoint partitions and the two proper crossings on Z can now be analyzed by TD. We do this directly with the physical root resource at P,Q, and at the H flat.

Every tip disk containing P or Q uses at least one unit q for that split hexagon tip, and the H flat uses one unit q in its own component. The remaining q unit is the internal branch. At the triangle V root, the class contains R, not P, because the direct cross sends the length-1 ray endpoint to R. At the triangle apex A, the class contains P. The triangle Z physical root at distance2 from A maps directly under D to Q (but the exterior return at Q is not necessarily direct; this is a congruence of physical points, not an exterior flag match). The added Z flat in the length-2 ray maps to the interior of the diameter in H, and its singular path terminates at an internal through state, by R1 Klocal.

There is an important **local fact at the diameter root**: D's boundary passes straight through it, since D occupies the whole diameter and its interior is locally a half-disk. Hence that root is the unique H internal through state. The unique added T flat follows a finite path to that through state. Starting at this T flat, the congruence of D takes it straight to the diameter. Because the flat lies strictly inside D's actual triangle ray and the path starts with that owner (the T point has no other exterior owner), if its image were an ordinary point on the diameter, ordinary matching would continue through the other owner, potentially until the unique through state. But since D's diameter coordinate is known only up to that path, equality of the added cut's immediate image with the branch cannot be assumed.

We now close the profile without that assumption, using just the total q budget and *which component contains each physical tip*. The sole hexagon flat is a root, and its incident intervals cross to the two proper triangle intervals on Z. Each of those has at one end a hexagon tip U or V and at its other end the hexagon flat. Let F be the endpoint class containing the H flat. Both U and V are distinct and are not split hexagon tips. We distinguish the two orders on Z with D at A, using the labels of triangle flats a (added in the length-2 ray), b (true root at length2), c (root on V), d (root on U). Thus triangle intervals around T can be written:
 V: A --1-- c --(L-1)-- B;
 U: B --L/2-- d --L/2-- C;
 Z (from A to C): either A --(3-L)-- a --(L-1)-- b --(L-2)-- C (order O), or A --(L-1)-- a --(3-L)-- b --(L-2)-- C (order I).
Here B,C can be exchanged by reflection of the triangle if the short and long sides are relabeled. These are the only orders yielding reach2 from A. The residual V pair cB matches ab (O) or Aa (I). The loop U self-pairs Bd,dC. The two proper crosses match the two intervals on Z described above to U_H--F--V_H (use U_H,V_H for the hexagon middle-side tips). The full V cross identifies A=P and c=R.

We can now make a finite *path* calculation rather than enumerate all matchings. The triangle-side internal matches plus known full cross constrain the partition as follows.

**O: separated proper crosses.** Each of the triangle flats c,a,b or tips B,C belongs to an endpoint path. Since c=R, the class of c contains a hexagon tip. The residual pair identifies c with a or b and B with the other. If the U loop is reversed, d is a singleton, B and C are in the same disk (or nondisk if no tips, impossible). If it is preserved-order, B,C,d are in the same disk. In either case B,C belong to a t>=2 disk, hence exactly t=2 and v=1, unless it has t=3. Since A=P has a hexagon tip it cannot be in a t=3 disk. Thus B,C's class Y has exactly one hexagon tip. The remaining triangle tip A is in another disk X with exactly two hexagon tips. The third disk Z0 has three hexagon tips and no triangle tips (it may contain triangle flats).

One of a,b is in Y by the residual pair, the other in c's class. The two proper crosses at A-a and b-C identify their endpoints with U_H,F and F,V_H, in some order (the two proper intervals meet at F, and the two other endpoints are distinct tips). Neither A nor C can be matched to the H flat if F is tip-free? We do not assume F tip-free. Rather A belongs to X, C to Y. Since F is the common endpoint, its two partners among A,a,b,C must be in the same class.

If the residual matching puts a in Y and b in c's class, then A-a has classes X,Y. The interval b-C has classes [c],Y. The common class F can be Y (a and C) or X=[c] (A and b). If F=Y, the other endpoints A and b match U_H,V_H, so X contains P and one of U_H,V_H, while [c] contains R and the other. If [c]=X, then X has at least P,R,U_H,V_H, impossible; if [c]=Y, it has R plus one of U_H,V_H, exceeding its single H tip. Therefore [c]=Z0, and Z0 contains R and the other H tip. Y then has no H tip from the proper crosses, since a,C matched the flat, so its one H tip must come from the four noncross full side pairs. The Y physical vertices include B,C,a,F (at least), with d possibly. TD w even requires d not in Y when these are its only two flats; indeed b,c are in Z0. The loop is reversed and d singleton. The remaining nondisk must have two flats; available flats are a,b,c,d,F and all except d are now in tip disks (a,F in Y; b,c in Z0). Thus the sole nondisk would have only one flat. Contradiction.
 If F=X=[c], then X contains P,R,F,b,c; the other endpoints a,C in Y match both U_H,V_H, impossible for Y's single H tip.
If the residual matching puts b in Y and a in c's class, then A-a has classes X,[c]; b-C has both endpoints Y. Thus F=Y, forcing [c]=Y or X=Y. X!=Y, so [c]=Y. The two endpoints b,C both belong to Y and one maps to the nonflat tip of its proper crossing, and c=R belongs to Y as well. The nonflat tip is U_H or V_H, distinct from R. This contradicts Y's single H tip.
This excludes O.

**I: adjacent proper crosses.** The residual pair identifies A with c or B and a with the other. If A=B then B,C are connected via the U loop, so all three T tips lie in the disk containing P, impossible since that disk also has an H tip. Thus A=c and a=B. Hence X (A's disk) contains P,R, precisely its two H tips; Y (B,C's disk) contains exactly one H tip and a. The two proper crosses a-b and b-C have endpoint classes (Y,[b]) and ([b],Y). The shared H flat F must match either both b flags or both outer flags a,C (unless [b]=Y, in which case both nonflat H tips would be in Y, impossible). If F matches both b flags, the two nonflat H tips U_H,V_H both belong to Y, impossible. If F matches the outer flags a,C, both U_H,V_H belong to [b]. Thus [b] cannot be Y (one H tip), cannot be X (already P,R), and must be the third disk Z0 with three H tips and no T tip. Its flat b is a true triangle root. Its w is even, so it needs another flat; but c is in X, a,F in Y, leaving only d. If d belongs to Z0 it must not be the U loop's singleton, and cannot be in Z0 because preserved-order U loop puts d with B,C in Y. If d is singleton, the sole nondisk again would have only one flat (all other flats in tip disks). Thus impossible. This excludes I.

The path argument covers both possible residual bits and both U-loop bits. It uses actual endpoint classes, not component identifications for the nondisk. We did not need to place or classify the four remaining full H-H pairs. In particular it does not depend on their determinant signs. All failed geometric shortcuts discussed above are not proof premises: the actual closing proof is this O/I endpoint argument. Therefore the extra loop-on-degree-two profile is excluded.

Together §§3.1–3.4 close all W_T profiles. The triangle–hexagon lower bound TH follows.

## 4. Square–hexagon: geometric exclusion of the two-annulus profiles

Normalize H side to 1 and the equal-area square side to

    a=sqrt(3 sqrt(3)/2),     3/2 < 8/5 < a < sqrt(3).

Use H in coordinates with vertices (1,0),(1/2,h),(-1/2,h),(-1,0),(-1/2,-h),(1/2,-h), h=sqrt(3)/2. The two auxiliary geometric lemmas here are independent of complement words and all curve regularity.

### 4.1 Four consecutive hexagon tips cannot fit the square

After a hexagon symmetry take the four tips (-1,0),(-1/2,h),(1/2,h),(1,0). For any square orientation choose one undirected axis making angle at most pi/4 with the horizontal; using the set's vertical-axis symmetry and reversing the axis if needed, take its unit vector (cos theta,sin theta), 0<=theta<=pi/4.

For theta<=pi/6, the two opposite endpoints give projection width >=2cos theta>=sqrt(3)>a. For pi/6<=theta<=pi/4, the projection difference between (-1,0) and (1/2,h) gives width >=(3/2)cos theta+h sin theta. This positive concave function has minimum on that interval at an endpoint, whose values are sqrt(3) and (3+sqrt(3))/(2sqrt(2)). Both exceed a: the latter squared is 3/2+3sqrt(3)/4 >3sqrt(3)/2 since sqrt(3)<2. Thus no square of side a contains those four tips in any orientation/translation. The argument is a containment test for a finite point set; it does not assume a piece is convex.

### 4.2 A half-hexagon arc and a full square side cannot coexist (FIT)

For 0<=x<=1/10 let H_x denote the boundary arc of H along the right half, starting at (x,-h), passing through (1/2,-h),(1,0),(1/2,h), ending at (x,h). The endpoints are on the two opposite horizontal sides.

Claim. There is no square S' of side a that contains H_x and has one complete side contained in H.

Proof. Let v be the inward unit normal to that purported side, so its line is v dot z=t, and H_x lies in v dot z>=t. Since the side segment of length a is in the unit disk, its line has distance from the origin at most b=sqrt(1-a^2/4). Hence |t|<=b.

If v_x<=0, the points (1,0),(x,h),(x,-h) imply

    t <= -max(|v_x|,h|v_y|).

The maximum on the right is at least sqrt(3/7), since v is a unit vector and h^2=3/4. But b^2=1-3sqrt(3)/8<3/7. Contradiction.

Otherwise v_x>0. Reflect the picture in the horizontal axis if needed to take v=(c,s) with c=cos theta>0, s=sin theta>=0, 0<=theta<pi/2. The other square axis is u=(-s,c). The projection difference between (x,h) and (1/2,-h) along u is

    2h c+(1/2-x)s >= sqrt(3)c+(2/5)s.

For theta<=pi/6 this is at least the minimum of its endpoint values sqrt(3) and 17/10, both greater than a (square the inequalities). It cannot fit in a width-a square. Thus theta>pi/6.

The purported square side's supporting line satisfies t<=xc-hs. Intersect that line with y=-h at (x0,-h), where x0=(t+hs)/c<=x<=1/10. Parameterize the line by (x0,-h)+lambda(-s,c), with lambda in R. Any point on the line in H must have lambda>=0, from y>=-h. The hexagon also satisfies -X+Y/sqrt(3)<=1. Substitution gives

    lambda(s+c/sqrt(3)) <= 3/2+x0 <= 8/5.

Since s+c/sqrt(3)>=1 on [pi/6,pi/2] by concavity and the endpoint values, the length of the line section in H is at most 8/5<a. It cannot contain a complete square side. This proves FIT.

The special case x=0 is the half-hexagon arc between opposite side midpoints. If an arc starts farther to the left than x=0 (and ends at the same left coordinate), it contains H_0, so FIT still excludes it.

### 4.3 Apply FIT to R3's two-annulus cases

R3 §3.3 gives the following two residual beta_tot=2 profiles for k=3:

- W=4: each cap has two refined flats.
- W=6: square has four refined flats, hexagon two.

Both have no cross, exactly two mixed annuli, each annulus containing one singleton flat endpoint circuit per cap, and all other complements pure disks. On each cap there are exactly two true simple open roots. The two square roots lie on opposite open sides, and all square tips unsplit; extra square flats in W=6 are added cuts, not roots. On hexagon the two refined flats are exactly its two physical roots, with no split hexagon tip. Each is a singleton endpoint circuit, hence its two incident intervals are paired reversed on that full side. Since the roots lie on distinct sides, each is the midpoint of its side.

The two physical exterior arcs between the hexagon roots each have a constant owner. Their owners are distinct (ownership switches at each simple root). Since all six tips are unsplit, the two arcs distribute six tips, and if the roots were not on opposite sides one arc would contain four consecutive hexagon tips. Such a piece cannot fit the square by §4.1. Hence the roots are on opposite sides and each of the two exterior owners contains exactly one half-hexagon boundary arc between opposite midpoints.

On the square, each of its two exterior owners contains one full physical square side, because its two roots are opposite open-side roots. In W=6 the added cuts do not change physical ownership of a full side. Of the three owners, at least one belongs to both two-element sets of exterior owners. Transfer the square placement of that owner to the hexagon chart by its actual isometry. The resulting square S' contains the owner's half-hexagon boundary arc (it contains the whole piece), and the owner's full square side is a complete side of S' lying in H. This contradicts FIT with x=0, irrespective of reflections and of whether the other exterior owner sets coincide.

Thus both residual rank-two profiles of R3 are impossible. Together with R3's connected-rank-two exclusion, every surviving square–hexagon three-piece diagram has beta_tot=1. The all-disk case remains excluded by R2 DFA_min.

## 5. Additional square–hexagon exclusion: a single tip-free annulus with disconnected N

This is a concrete application of the same FIT geometry, allowing arbitrary true split fractions rather than assuming midpoint roots.

Suppose beta_tot=1 and N is disconnected. Its unique nondisk must meet both caps to connect X; it is an annulus, not a Mobius band, because there must be at least one boundary circuit on each cap. Every disk complement is pure in cap. In this section assume that this annulus is tip-free. All polygon tips occur in pure disks.

Use n=6 first, square second, resources p and q respectively, R=4. From ANGLE every pure hexagon tip group has three or six tips. A pure hexagon disk with six tips has q=3+w/2>=3, and contains no square exterior vertex. This leaves at most one unit of q for the square roots, impossible since J_S>=2. Hence there are two hexagon disks with three tips each. Each has p=w/2 and q=1+w/2. The square roots require at least two q units outside them, forcing both w=0,p=0,q=1. In particular neither disk contains a physical hexagon root.

All hexagon roots must then occur in the tip-free annulus (square disks are pure in cap). Its p=q=w/2 (chi=0), and q<=2 because the two hexagon disks already use q=2. At least two hexagon roots give p>=2, hence w=4 and p=q=2. No square disk has q resource. Thus both square roots are simple and belong to the annulus, are open (no tips there), and by SQARC lie on opposite sides. No cross implies the number of refined intervals on either cap is even. Since the annulus has four flats total, contains at least two hexagon physical roots, and meets square, it must have exactly two hexagon flats and two square flats. All hexagon flats are genuine simple open roots, and all hexagon tips unsplit. The remaining square flats, if any, occur in its pure disks and are added cuts. The two profiles are W=4 or6 according as the square tips are in one pure disk of four tips (w=0), or two pure disks of two tips (w=1 each), by EULER and q=0. These are single-annulus profiles, distinct from the two-annulus profiles in §4.3.

By §4.1 the two hexagon roots lie on opposite sides. The two corresponding flats are in the **same** endpoint circuit on the hexagon cap (one annulus boundary), not two singleton classes. On each of the two split hexagon sides there are exactly two proper intervals, all other four sides full. The four proper intervals must pair among themselves. A same-side self-pair would either give a singleton flat (if reversed) or identify a hexagon tip with the flat (if endpoint order preserved). Both contradict the annulus's one two-flat tip-free class on H. Thus there are two parallel pairs between the two split sides, matching flat endpoints to flat endpoints. Both matchings have the same endpoint-order bit: either both preserved, or both reversed.

### 5.1 Actual tip classes force reverse order

Label the six H tips cyclically A,B,C,D,E,F, with the split opposite sides AB and DE. If the two parallel pairs preserve endpoint order, their tip matches identify A with D, and B with E. These opposite-tip pairs cannot be in the same disk, because every H tip disk has exactly three tips. The remaining tips C,F must be one each in the two classes. In either assignment, among the four full H sides BC,CD,EF,FA there is exactly one with both endpoints in the first class, exactly one with both endpoints in the second, and two with endpoints in different classes. For example if C is in the A,D class and F in B,E, then CD is the first-class internal side, EF second-class internal, and BC,FA mixed. The other assignment just changes which sides are internal. The unique internal full side of the first class cannot have a full-side partner with those same endpoint classes. No full side can match a proper side, and no cross. Contradiction.

Thus both parallel pairs reverse endpoint order. Their actual length equalities imply that the two split points have equal geometric coordinates on the two opposite sides: measured in a common horizontal coordinate, the directed cap orders along the opposite sides are opposite, so reversing the endpoint order identifies positions measured from the same geometric end. In the standard H chart with the split sides horizontal, the roots are (x,h),(x,-h) for some -1/2<x<1/2.

### 5.2 The shift from the midpoints is small, and FIT applies

The two exterior owners on H contain the two boundary arcs between these roots. If x>=0, the left arc, after reflection in the vertical axis, contains the four corners of a rectangle of width 1/2+x and height sqrt(3). If x<=0, the right arc contains such a rectangle with width 1/2+|x|. This assertion is about containing the four points (the square containing the piece must contain their convex hull); we do not assert the piece contains the whole rectangle.

For any square enclosing a rectangle of width w<=height h0, choose its axis making angle theta<=pi/4 with the longer rectangle direction. The projection width is at least h0 cos theta+w sin theta (after choosing signs of the axis, the rectangle is centrally symmetric in its own coordinates). By concavity its minimum on [0,pi/4] is min(h0,(h0+w)/sqrt(2)). Here h0=sqrt(3). If |x|>=1/10, both values exceed a, since w>=3/5 and (sqrt(3)+3/5)/sqrt(2)>a by squaring. Thus both exterior pieces fitting individually in the square forces |x|<1/10.

After a vertical reflection if necessary, each H exterior arc is a right-hand arc starting/ending at a common coordinate x' with |x'|<1/10. If x'<0 it contains H_0; otherwise it is H_x' from §4.2. The two square exterior owners each contain a full square side, as in §4.3. There is at least one common exterior owner. Transform its square placement into the H chart. FIT excludes that owner in either possible sign of x'. This contradiction proves the single-annulus tip-free disconnected exclusion.

The remaining square–hexagon rank-one cases are therefore:
- N connected: one nondisk (annulus or Mobius) of free rank one; its tip and flat inventory is constrained by R3, but not exhausted here.
- N disconnected: one mixed annulus containing at least one genuine polygon tip. Every other component is a pure-cap disk. This regime is not excluded here.
We have not proved that either residual regime admits an actual dissection.

## 6. Impact on concrete minima and sequence bounds

Under the fixed paper inputs the triangle–hexagon three-piece lower-bound problem is solved. Since R1 already excludes distinct regular-polygon two-piece dissections, the new statement is d(3,6)>=4, not merely the failure of some special three-piece family. This is not an exact determination of d(3,6): the inherited construction upper is five and no four-piece construction or four-piece impossibility is established.

The combined candidate theorem CAND follows from the R1/R2/R3 reduction of all distinct pairs to (3,6),(4,6), with inherited Dudeney exclusion, then TH. The proof is not circular: the new TH argument uses the arbitrary-Jordan geometric interface and the specific R3 triangle–hexagon reduction, not a presumed general d>=4 theorem.

| Pair | R3 lower–upper | R4 lower–upper | New status |
|---|---|---|---|
| (3,6) | 3–5 | 4–5 | three pieces excluded |
| (4,6) | 3–5 | 3–5 | all beta=2 and disconnected tip-free beta=1 excluded |
| (4,8) | 4–5 | 4–5 | no new terminal exclusion asserted |
| (4,12) | 5–6 | 5–6 | no new terminal exclusion asserted |

The only changed entry in the R3 A110000/A110312 lower table is n=6 in the triangle series, from 3 to 4. The previously corrected d(3,19)>=7 remains unchanged. Upper values are inherited construction catalogue bounds from R1, not newly inspected public OEIS status or independently rerun witnesses. No OEIS conjectural value is promoted to an exact minimum. The no-new-upper decision is deliberate: this round prioritizes an impossibility proof for at least one concrete small-pair problem rather than spreading time among four independent numerical searches.

## 7. Verification boundary

The core new mathematical ingredients are REACH, the type-B/type-D ownership incompatibilities, the exact diamond case, the small W_T=3 endpoint proof, and the exceptional W_T=4 O/I argument. For square–hexagon, the width and supporting-line inequalities use only convex containment of forced finite boundary data, together with the pinned rank/endpoint resources. No convexity of any piece is assumed. The required straight segment local half-disk fact is valid for Jordan domains, and no claim of a finite number of nonlinear corners is made.

Exploratory calculations of a few endpoint paths and point-set fitting configurations helped identify useful inequalities. They are not the proof premises; the manuscript gives direct arguments. No large matching enumeration, complete synchronized internal boundary, or general polygonalization is used. In particular the unknown reflection axes in the disconnected square–hexagon two-annulus case do not enter the geometric contradiction.

The discussion in §3.4 retains explicit warnings about tempting but invalid shortcuts (e.g. a triangle apex need not be a target vertex unless the actual wedge argument forces it, an exterior return need not be direct, a branch may be reached only after a word, and a piece need not contain its convex hull). The proof rests on the final O/I actual endpoint argument and the earlier type/geometry necessities, not on those unsuccessful shortcuts.

No Lean kernel run, independent referee check, re-verification of the full R1 arbitrary-k exterior supply, or replay of the Dudeney proof was undertaken. The result is a paper proof with explicit inherited dependencies. Prior Round 01–03 files remain unchanged; this file is the only new research artifact in this branch.
