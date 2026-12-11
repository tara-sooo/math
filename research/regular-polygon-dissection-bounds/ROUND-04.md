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

If the loop side has no cross, it has degree two; one leaf has degree three (two crosses), and the other degree two (one cross). Equality of the two leaf cross totals is impossible for all-full crosses. In the other case it forces the two proper intervals, of total length 1, to cross to the degree-three leaf, and the single full unit crossing to the degree-two leaf. This genuine extra profile is handled in §3.4 below. It is important not to assume that the loop lies on the degree-three side.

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

We return to the only arrangement not yet disposed of in §3.2. The loop side U has two equal intervals of length L/2. The degree-two leaf V has one full cross of length 1 and a residual L-1. The degree-three leaf Z has two proper crosses of lengths x and 1-x and a residual L-1; its residual pairs to V's residual. The sole hexagon flat lies between the two proper crosses. Four remaining full hexagon intervals pair within H.

There are five full hexagon exterior intervals, so G5 forces a type D owner. The only possible reach of length 2 is on Z: no refined distance on U or V equals 2. The only other side that can supply the required unit reach is V (U has two equal halves). Therefore the D owner's triangle tip A is the shared tip of V,Z, with its unit ray along V and length-2 ray along Z. Name the other tips of V,Z respectively B,C. The degree-three side Z's length-2 reach consists of the residual L-1 and one proper cross, of length 3-L; the remaining proper cross has length L-2. REACH makes the intermediate flat of that length-2 initial segment an added cut, not a physical root. Since each triangle side needs a true root, exactly one true root per side remains. The reaches of B and C on V,Z are respectively L-1,L-2, and their reaches along U are both L/2. None equals 1. Thus neither B nor C is type B or D, so each can own at most one complete hexagon side. To account for the five complete sides, D must own all three edges of its half-hexagon arc. Its boundary also contains the diameter; as in the diamond argument, the Jordan boundary equals that quadrilateral cycle. D is exactly the half-hexagon trapezoid.

The unit ray of D from A along V maps to the first whole side of its half-hexagon arc. It is a direct exterior return: the T ray has no mark in its open interval, and the corresponding H side, entirely owned by D, has no physical root there (straight-through exterior ownership excludes another owner). The one-step congruence to the opposite exterior is regular on the entire open interval, so no additional return cut there is possible. In particular the unique full cross is this unit ray. Denote the H tips on D's arc by P,R,S,Q in order, with P,Q the diameter endpoints, and the other H tips by U_H,V_H in order along the complementary arc Q-U_H-V_H-P. Write F for the H flat. We need to justify that the split side is U_H V_H, so that the two nonflat endpoints of the proper crosses are distinct from P,R.

The remaining owners lie in the opposite half-hexagon trapezoid, since D is the whole first half. Neither remaining owner can contain three consecutive hexagon tips. To see this, apply the wedge/chord argument of §2.2 to their three tips. If the apex is an endpoint of the triple, the adjacent tip direction is an extreme ray of the local hexagon sector and hence an owner-wedge boundary ray; REACH forces length 1. If it is not an endpoint, the two extremal rays force lengths in {1,sqrt(3),2}. Neither of the remaining reach pairs (L-1,L/2),(L-2,L/2) contains any of these lengths. They cannot contain the two opposite diameter endpoints either: the opposite-pair dot product forces their apex to be one of those endpoints. At that endpoint the local sector of the remaining trapezoid has angle 60 degrees, so the 60-degree owner wedge must agree with it, and its diameter ray would have length 2 by REACH. Every triple among the four consecutive tips Q,U_H,V_H,P either is consecutive or contains Q,P. Thus each remaining owner contains at most two of the four tips; their two tip sets must be disjoint and together cover the four.

Among the opposite half's three exterior sides at least two are full intervals. They cannot be adjacent: if owned by the same piece, it has two full sides, contrary to the absence of both types B,D; if by distinct pieces, their common tip belongs to both, contrary to the disjoint two-tip sets. Thus the two full sides are Q U_H and V_H P, and the split side is U_H V_H. The two proper crosses have endpoints (U_H,F),(F,V_H), with U_H,V_H distinct from P,R. This establishes the necessary physical labels without assuming that an indirect exterior return is a direct congruence.

Label the triangle flats a (the added cut in the length-2 ray), b (the true root at distance 2), c (the root on V), d (the root on U). The full direct cross identifies A with P and c with R in the actual endpoint circuits. The orders on the three sides, written from their named tips regardless of the cap direction, are

    V: A --1-- c --(L-1)-- B
    U: B --L/2-- d --L/2-- C
    Z: either
       A --(3-L)-- a --(L-1)-- b --(L-2)-- C   (O)
       A --(L-1)-- a --(3-L)-- b --(L-2)-- C   (I).

These are the only orders giving the length-2 initial ray. The residual V interval cB pairs to ab in O, or Aa in I. The U loop identifies B,C, either directly (reverse order, d singleton) or through d (preserved order). Thus B,C belong to one tip disk Y. Since A's disk contains P, it cannot contain all three triangle tips, so A belongs to another tip disk X. The disk Y has exactly two triangle tips and one hexagon tip, and X has one triangle tip and two hexagon tips. Call the third tip disk Z0; it has three hexagon tips. As usual, equality of endpoint classes is necessary for every paired endpoint, and no nondisk class can contain a tip.

**Order O.** The residual pair identifies one of a,b with B (hence Y) and the other with c (whose class contains R).
- If a is in Y and b in c's class C_c, the two proper crossing intervals A-a,b-C have class pairs (X,Y),(C_c,Y). The shared H flat F must match either the two Y endpoints, or the two other endpoints when C_c=X. If F matches the Y endpoints, the remaining endpoints A,b match U_H,V_H in some order. C_c cannot be X (P,R,U_H,V_H would all be there) or Y (R and one of U_H,V_H would be there), so C_c=Z0. Now a,F are in Y and b,c in Z0. All four of these flats belong to tip disks, leaving at most d for the nondisk, which requires at least two flats by TF. Contradiction. If F matches the other two endpoints, both U_H,V_H belong to Y, contradicting its one hexagon tip.
- If b is in Y and a in c's class, the crossing interval b-C has both endpoints in Y, hence F is in Y and one of U_H,V_H is also in Y. In A-a the endpoint A is not in Y, so a is in Y, and thus c=R in Y. Two distinct hexagon tips in Y, contradiction.

**Order I.** The residual pair identifies A with c or B. If with B, then A,B,C belong to the same disk containing P, impossible. Thus A=c, a=B; X already contains exactly P,R as its two hexagon tips, and a is in Y. The two proper crossing intervals a-b,b-C have class pairs (Y,C_b),(C_b,Y). If C_b=Y then both U_H,V_H are in Y, impossible. Otherwise F must match either both b flags (giving both U_H,V_H in Y, impossible), or the two outer flags a,C. In the latter case both U_H,V_H belong to C_b, which cannot be Y (one H tip) or X (already P,R); therefore C_b=Z0. Then a,F are in Y, c in X and b in Z0. All four flats are in tip disks; only d could belong to the nondisk, contradicting TF.

Both O and I are excluded. This small endpoint proof covers both residual bits and both U-loop bits, without classifying the four remaining full H-H pairs or their reflection signs. In particular it does not identify an endpoint circuit with an entire annulus.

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

The exceptional §3.4 proof uses the actual type-D trapezoid and the two remaining owners' vertex sets to identify the split hexagon side; it then needs only two endpoint orders O/I. No indirect return is assumed to be a direct congruence. A triangle apex is identified with a target vertex only when the wedge or opposite-pair argument forces it. The containment inequalities in §§4–5 concern the convex target containing a piece, not an assumption that the piece contains its convex hull.

No Lean kernel run, independent referee check, re-verification of the full R1 arbitrary-k exterior supply, or replay of the Dudeney proof was undertaken. The result is a paper proof with explicit inherited dependencies. Prior Round 01–03 files remain unchanged; this file is the only new research artifact in this branch.
