# D — round 3: affine cycle orbits and a common-center obstruction

Date: 2026-12-03 JST. Continue research/dudeney-reflections-D from 36980dd25d17e8d664c4d27e76143ac5c9a3626a.
Assignment: [round-03-synthesis.md at 435cd129](https://github.com/tara-sooo/math/blob/435cd1297427c16cc909c54236564b7332af022b/research/dudeney-reflections/round-03-synthesis.md), sections 2–4.
Results are paper proofs and one exact local geometric example; not Lean checked, no full three-piece impossibility or literature priority claim.

## Dependencies and normalization

Use E/F's area/diameter/corner assignment and F2 simple polygon model, B4 actual length incidence graph, D1/D5 signed outward normals, C7 signed length deformation and synthesis G1–G3. These are the actual geometric graphs, not arbitrary independent owner words or endpoints.
Pinned previous results:
- [D round 2](https://github.com/tara-sooo/math/blob/36980dd25d17e8d664c4d27e76143ac5c9a3626a/research/dudeney-reflections/D-round-02.md).
- [C round 2](https://github.com/tara-sooo/math/blob/67a14e2dd817ab0b6de6316afbb8ac80ecacca31/research/dudeney-reflections/C-round-02.md), C7.
- [B round 2](https://github.com/tara-sooo/math/blob/092deae759c43a6fb33157f27640a8c10fc46775/research/dudeney-reflections/B/round-02-joint-endpoints.md), B2.2.
- [A round 2](https://github.com/tara-sooo/math/blob/26d8b75a22fc075b268ccf0f5158db7149d21267/research/dudeney-reflections/route-a-round-02.md), A7–A10.
- [F round 2](https://github.com/tara-sooo/math/blob/edfd48e021d002374b615a6eafdfd2514f657cc8/research/dudeney-reflections/F-round2.md), F6–F9.
Normalize T side 2, S side a=3^(1/4), a/2 irrational, diameter D=sqrt(2)a<2. Compose all target maps with g1^{-1}, so g1=id. In mixed signs g2 preserves orientation and g3 reverses. Their linear parts are I,R,M. The affine parts are retained throughout.

## D9. Exact two-owner pure-cycle classification, including affine translations

A pure degree-two cycle of the unmerged B4 length graph consists of intrinsic material side vertices each incident to one T and one S shared edge, with no boundary terminals or partial-sharing branches. Thus every such adjacency is a full common segment of two distinct owners in the relevant placement. Parallel graph edges are permitted. Consider one using exactly two owners i,j.

Theorem D9. Put h=g_i^{-1}g_j. The cycle is the orbit of a complete shared T segment E under h, with normal transport by the linear part H of h. More precisely the cycle has 2m intrinsic material vertices, where E_k=h^k(E), k=0,...,m-1 are distinct shared T segments, E_m=E_0, and the outward unit normal n_k of owner j at E_k is H^k n_0, with H^m n_0=n_0. Consequently:
1. If h is a nonzero translation or genuine glide reflection, the cycle cannot exist.
2. If h is a nonidentity rotation, it has finite order m, and the cycle closure contribution is identically zero. Infinite-order rotations admit no such two-owner cycle.
3. If h is orientation reversing, it must be an ordinary affine reflection, and m is either 1 or 2. When m=1, E is perpendicular to the mirror line and its midpoint lies on that line. The contribution of owner j to the unit-length closure column is n_0, nonzero and parallel to the mirror axis. When m=2, the contribution is n_0+H n_0, parallel to the axis, and vanishes iff n_0 is perpendicular to the axis (the two segments are then parallel to the axis and reflected to each other).
4. In an actual three-piece T-to-S dissection h cannot be identity for distinct owners: each owner has a distinct T corner and if their maps agree those two points in S have distance 2>D.

Proof. Start with E shared by i,j in T. Transport its owner-j copy to S. The other material side there is an owner-i side, whose preimage is h(E). Crossing the full T shared edge then selects the owner-j side at h(E). At an S shared side outward normals oppose, giving n_i(h(E))=-H n_j(E); at the T shared side they oppose again, giving n_j(h(E))=H n_j(E). Iterate until returning to the initial owner-j side; because the component is a cycle with no branching, all intermediate owner-j vertices are distinct and this traverses the full cycle once. This is an affine segment orbit, not just the group orbit of a line direction. Every finite set of segments with h permuting it has a finite orbit of their midpoints. A nonzero translation has none; a genuine glide has square a nonzero translation and has none. If h is a rotation, H^m n=n implies H^m=I, hence h^m=id; conversely its order gives segment return, so m equals its order. Sum_{k=0}^{m-1} H^k n=0 for a nonidentity finite rotation, since the sum is fixed by H. For a reflection h^2=id, so m=1 or2. If m=1, fixed normal lies along the axis; the segment is perpendicular to the axis, and invariance makes its midpoint fixed. If m=2, summing the two normals gives twice the orthogonal projection onto the axis. In the unit-length motion only the listed shared T segments contribute, opposite on i and j, so these are exactly the normal closure columns of G1. QED.

This improves synthesis 3a in two ways: existence already forces a finite affine orbit, and the size and zero/nonzero criterion of each two-owner cycle are explicit. Arbitrarily many such cycles may exist in the abstract graph; a reflection pair's individual cycles, however, need at most four material vertices. The rotation pair's order may be unbounded across candidate maps. No positivity or deformation of the actual segments was used in computing the closure column.

## D10. A common-center obstruction for any finite dissection

Theorem. No finite polygonal dissection of an equilateral triangle of side 2 into a square of side a can use piece isometries all fixing a common point c of the plane, even if c is outside both polygons. The number of pieces, orientation signs, angle and length graphs, convexity of pieces and bends are irrelevant. In particular the relative affine isometry group of a common dissection cannot be finite or have a common fixed point.

Proof. If every isometry fixes c, it preserves r(x)=|x-c|. Since polygon boundaries have area zero, additivity of integration over the two arrangements implies
    int_T F(|x-c|^2) dx = int_S F(|x-c|^2) dx
for all continuous F on the bounded union (or smooth compactly supported F). We derive a contradiction without reconstructing the pieces.

For a polygon P=T or S, for each outer edge e of P with outward unit normal n_e set h_e=(x-c) dot n_e, constant for x on e, and d_e=|h_e|. For any smooth compactly supported real f on R, apply the planar divergence theorem to V(x)=(x-c)f(|x-c|^2); its divergence is 2 f(|x-c|^2)+2 |x-c|^2 f'(|x-c|^2). The radial integral equality therefore gives equality of finite signed measures on the squared-radius coordinate:
    sum_{e in T} h_e (r^2)_*(ds_e) = sum_{e in S} h_e (r^2)_*(ds_e).     (D10.1)
Here ds_e is ordinary length along the edge. Equality for test functions implies measure equality. This can alternatively be tested interval by interval using smooth compactly supported f there.

Edges with h_e=0 contribute nothing. For the others choose a signed arclength coordinate t on the supporting line from the foot of c, so r^2=d_e^2+t^2. The finite segment is a bounded interval of t. On any open interval of squared radius z containing none of the finitely many squared endpoint radii or values d_e^2, the pushforward has density
    k_e(z)/(2 sqrt(z-d_e^2)),
where k_e is the number (0,1,2) of roots t in the segment and is constant on that interval. Terms with k_e=0 are omitted (in particular when z<d_e^2). This follows by the two monotone branches t<0,t>0 of the substitution; there are no atoms even at t=0. Thus (D10.1) on that interval becomes
    sum_d c_d / sqrt(z-d^2)=0,
    c_d=(d/2) [sum_{T edges with d_e=d} sign(h_e) k_e
               -sum_{S edges with d_e=d} sign(h_e) k_e],
where the finite sum uses the distinct positive active d. The density equality holds everywhere in the interval by continuity.

The displayed functions of z for distinct active d are linearly independent on the interval. At one interior z0 differentiate j=0,...,m-1 times for m active distances. Divide each row by the nonzero common derivative coefficient (-1)^j(1/2)(3/2)...((2j-1)/2), with coefficient 1 for j=0. The resulting matrix has columns (z0-d^2)^(-1/2) times powers j of the distinct real numbers 1/(z0-d^2), a Vandermonde matrix with nonzero determinant. Therefore every c_d vanishes separately. Since there are only finitely many excluded radii and no atoms, this proves equality of the signed length pushforward measures separately for each nonzero distance d after division by d. Integrating their total masses yields
    sum_{T edges with d_e=d} sign(h_e)|e|
      = sum_{S edges with d_e=d} sign(h_e)|e|.                  (D10.2)

Every T edge has length 2, every S edge length a. Since a/2 is irrational, (D10.2) forces the signed integer counts on EACH side separately to be zero for every d>0. In particular
    sum_{e in T} h_e |e|
      = sum_{d>0} d * 2 sum_{T edges with d_e=d} sign(h_e) = 0.
But the divergence theorem for x-c gives the left side as 2 area(T)=2sqrt(3)>0. Contradiction. The treatment includes repeated distances, c on a supporting line or at a corner, c outside T or S, and intervals with no active edges. No generic-position condition, analytic continuation or approximation is required. QED.

Generalization (same proof): If each outer side length of a polygon P is a positive integer multiple of b and each side of Q is a positive integer multiple of s with b/s irrational, no common-center polygonal equidecomposition exists between nonzero-area P,Q. More generally it suffices that the Q-linear spans of the two lists of edge lengths intersect only in {0}. The statement does not preclude dissection with arbitrary independently centered isometries. A finite group of affine isometries has a fixed point (average an orbit), so is excluded here. A bounded orbit likewise suffices, via the unique center of the smallest enclosing disk, but is not needed below.

## D11. Strengthen G3: BOTH reflection owner-pair cycle types cannot occur, even when their closure contributions vanish

Theorem. In a mixed-sign three-piece common dissection normalized g1=id, g2 preserving, g3 reversing, there cannot be a two-owner pure cycle of type {1,3} AND another of type {2,3}. There is no assumption on R being nonidentity or on either closure column being nonzero.

Proof. D9 implies h13=g3 and h23=g2^{-1}g3 are ordinary reflections in affine lines l13,l23. Hence g2=g3 h23, since h23 is an involution. If these lines meet (in particular if they are equal), their common point is fixed by g1,g2,g3. D10 excludes this. If they are distinct parallel lines, their composition g2 is a nonzero translation perpendicular to the common line direction e. Here R=I. D1's necessary condition in this regime says that the linear mirror direction of M is parallel to a side of T. This also follows immediately by applying nu(T)=(I-M_*)nu(P3) to the G=<M> orbits of triangle normals. Thus the common line direction e is parallel to some triangle side. All three affine maps preserve the scalar coordinate x dot e: g2 translates perpendicularly, g3 reflects in a line parallel to e, and g1 is identity. As the pieces cover both targets, their projection onto e must be the same set, hence have the same width. T has width 2 in that direction, while S has width at most D<2. Contradiction. QED.

The proof in fact excludes simultaneous genuine-reflection relative maps g1^{-1}g3 and g2^{-1}g3, whether or not they arise from cycles. Therefore in the mixed-sign branch at least one of the two reversing relative affine maps MUST be a genuine glide. No extra assumption about common rotation center is permitted. This is an affine restriction missing from D1, D5 and G1–G3, which use only linear parts.

Consequences for closure compression:
- For R != I, every {1,2} pure cycle vanishes as a closure column (G1 already gives this; D9 adds the finite-order condition).
- All two-owner pure cycles with a reversing owner are of at most ONE owner-pair type, and their individual orbit contributions are given by D9. This holds even if every such column is zero. Thus one need not enumerate a joint family with both reflection types in searching for rank >=2.
- If R=I, g2 is a nonzero translation by the corner obstruction, so there are no {1,2} pure cycles either.
- If both reversing relative maps are genuine glides, every pure cycle must involve all three owners, regardless of R except for a possible finite rotation pair {1,2} whose column is zero. More precisely the latter is the only possible two-owner type and it has zero column.
- If a reflection-type cycle has nonzero column, G3 in the R!=I branch forces every homogeneous open-path and three-owner cycle projected closure vector to be collinear with its axis. Taking scalar projection perpendicular to this axis removes all homogeneous motions from the piece-3 closure equation; the remaining boundary coefficients determine a by one nonzero ratio, as in G3. This is a reduction, not a contradiction for all remaining maps.
The eliminated obligation is stronger than synthesis 3a's exclusion of two independent nonzero columns: the two physical cycle types cannot coexist, including the zero-column cases. No claim that either type must occur.

## D12. General pure-cycle affine word certificate (all three owners allowed)

There is also an exact extension of D9 to a pure degree-two cycle with arbitrary owner sequence. Start with a full T segment E and its selected owner i. Traverse the S shared edge to an owner j != i, then the T shared edge to the next owner k != j. At that step the actual segment becomes g_j^{-1}g_i(E), and the outward normal of k at the new segment becomes L_j^{-1} L_i n. The T crossing leaves the segment fixed and reverses the normal for the second time. Continue with k selected. A cycle of 2m material vertices gives a word W in the actual affine maps g_j^{-1}g_i from its m S crossings (in the actual order). At return,
    W(E)=E,  L_W n=n.
It follows that:
- If det L_W=+1, W is the IDENTITY AFFINE MAP, not merely a scalar or identity linear holonomy: the unit normal forces L_W=I and the segment midpoint forces zero translation.
- If det L_W=-1, W is a genuine reflection with mirror line through the midpoint of E in the direction n. This follows from the fixed midpoint and the fixed normal. In particular its glide displacement is zero.
The same certificate is required for the actual word around each pure cycle; cannot apply it to a graph cycle in a merged boundary-row graph or a partial-sharing path. The endpoint exchange is also fixed: identity holonomy returns both endpoints; reflection holonomy exchanges them because its axis is perpendicular to E. The two endpoint traces in VD are internally nonbacktracking by A1 (consecutive material links have distinct owners). They close separately, or join to close after two tours of the length cycle, respectively. This produces VD closed nonbacktracking walks (and hence cycles in their components), not necessarily distinct or simple cycles. It is not legitimate to assume these walks avoid exceptional vertices.

In the R!=I branch one may put the center of g2 at the origin, so g2(x)=Rx, g3(x)=Mx+t. For any fixed ordered word W its translation part is a sum of preceding linear products applied to its letters' translations (0 for g2 or g2^{-1}, t for g3, -M^{-1}t for g3^{-1}). Therefore it is a homogeneous real-linear function B_W t of the two coordinates of t; B_W has entries in K0. The affine certificate demands B_W t=0 in the identity-linear case, or (I+L_W) B_W t=0 in the reflection-linear case (the +1 axis component of the translation must vanish). The latter is equivalent to existence of a fixed point for an affine reflection-linear map, and its exact axis location and segment midpoint must additionally agree. This can reject actual owner words even when their normal/length holonomy is valid. It does not bound the length of words involving all three owners, and linear constraints can be tautologies for some words. No independent choice of endpoint bits is needed.

## D13. Exact local geometry refutes universal nonzero-cycle and single-orbit assumptions

D9 says reflection pair cycles may vanish. Here is a genuine local geometric example with three valid polygon pieces, distinct triangle corner owners, diameter constraints, and two different contributions from the same owner pair. It is a common dissection of a triangle with ITSELF, not of a triangle and a square, so does not refute an obstruction depending on the square boundary.

Let h=sqrt(3)/2; T vertices B=(0,0), C=(2,0), A=(1,2h). Set P=(1/2,h), Q=(3/2,h), Z=(1,0), U=(7/8,h), V=(9/8,h), U'=(7/8,h/2), V'=(9/8,h/2).
The three closed simple polygons (vertices in boundary order) are
    P1 = (B,Z,Q,V,V',U',U,P),
    P2 = (Z,C,Q),
    P3 = (A,P,U,U',V',V,Q).
The chain P-U-U'-V'-V-Q is a horizontal crosscut with rectangular downward protrusion. At y=h/2 the ZQ chord has x=5/4>9/8, and throughout the protrusion height that chord stays to its right, so the protrusion does not touch P2. The chain and chord partition T, meet at Q and otherwise have disjoint relative interiors; the three pieces have connected interiors/complements (simple polygon disks) and finite triangulations. P1 is contained in [0,3/2] x [0,h], diameter squared <=3; P3 in [1/2,3/2] x [h/2,2h], diameter squared <=43/16; P2 has diameter 1. All are <D^2=2sqrt(3). Every corner has its own owner.

Take g1=id, g2 rotation by 120 degrees about the centroid of P2 (an equilateral triangle), and g3 reflection across x=1 (P3 is symmetric). Each piece maps onto itself, so both configurations are actual identical T tilings with mixed signs and R!=I. For the pair {1,3}, the two full vertical sides UU', VV' are exchanged by reflection. They form one pure four-material-vertex cycle and their P3 outward normals (-1,0),(1,0) cancel in its unit closure column. The horizontal bottom U'V' is fixed with swapped endpoints, yielding a distinct two-material-vertex pure cycle and P3 normal (0,-1), nonzero. The other horizontal portions P-U and V-Q also exchange, with equal downward normals and nonzero column, since no other cut lies in their relative interiors. This exhibits both zero and nonzero two-owner pure cycles in the same actual local geometry. In particular a proposed lemma that every such cycle must contribute nonzero closure, or that a reflection pair can have only one pure cycle, is false under the local partition/diameter/owner/affine-map hypotheses. The example satisfies D9 and does not satisfy the S target premise of G1/G3 or D10/D11. The third map's center is (3/2,h/3), not on the mirror x=1, so g2^{-1}g3 is a glide, consistent with the one-reflection-pair geometry.

## D14. Audit B2.2's interacting-flat complement hypothesis

Scope: B2.2 step 2 at the pinned B note, with the actual simple polygon cut model F2 and total F<=2 from F3, AND the assumed A4 equality l+r=|long side|. This is a local conditional proof, not a derivation of A4 applicability for every cut.

At a trivalent flat v the long material side L has endpoints p,q and v in its interior. On the other side of its line the two true material corner flags at v run in opposite directions along L. Call the associated full material lengths l,r. Without another flat on that line, these material sides end at p,q respectively: any intermediate termination while L continues would be a genuine vertex on the straight material side L (therefore a flat); any continuation beyond p or q would require that endpoint to lie inside the opposite material side (also a flat). Ordinary collinear subdivision points can be ignored. This argument uses positive elementary intervals, not distinct marked labels.

With at most one other flat w, any shortening of a short material side compared with the length from v to the corresponding endpoint of L requires w strictly inside L, in the relative interior on that side of v; any extension requires w exactly at the corresponding endpoint of L. These positions are disjoint. A single w cannot affect both rays (the rays are disjoint off v). If a deviation occurs, its sign is strict and the other ray's length is unchanged. Therefore the equality l+r=|L| forces neither deviation. Both shorts are precisely the two elementary subsegments of L at v, with no intervening true cut vertex. In particular a second flat strictly inside L would terminate the opposite short there by the three-distinct-owner local sector structure and so is impossible under the equality.

If there is a remaining flat s outside the A4 tree and v in the tree is the sole other flat, the elementary property at v implies the same property at s, even without assuming a separate complement length equality at s. Otherwise:
- a shorter-than-expected short at s would require v inside its long side, so v's long material side would be that same side (the material occurrence with straight sector there is unique); contradicting elementary two-short property at v;
- a longer-than-expected short at s would require v at an endpoint of s's long side, with that extending short the long side at v. The material long side at s is then a short at v and contains s in its relative interior, again contradicting v's elementary property.
This exhausts interference because there is at most one other flat. Sharing a noncollinear arm and coincident labels are not excluded. Thus B2.2's local step 2 is sound under its stated complement/full-side hypotheses, without a new generic-position premise.

Additional check of B2.2 steps 5–6: the companion trace between two T roots lies in a path component by the degree-two/leaf and weight assumptions. Its two +6 roots require exactly two -3 S leaves and the sole -6 S divide; any extra T root contradicts balance. Parity forces that S divide strictly inside the companion trace. In the flat case the terminal multiset argument needs all six consumed S terminal occurrences to be distinct, and the remaining long/short occurrences genuine; these follow from the conditional full-path model and the local elementary argument above. The square width bound can be shortened without using a<4/3: for L>a and 0<=theta<=pi/4,
    L cos(theta)+(a/2)sin(theta) > a(cos(theta)+sin(theta)/2) >= a,
since the latter bracket is concave and has endpoint values 1 and 3/(2sqrt(2))>1. No orientation choice is needed. This is a targeted audit, not a new proof that all actual cuts enter A4 or all divided lengths equal a. The q-in-T all-a conditional residual need not be re-enumerated for adjacent-flat interference.

## Status

New unconditional physical obstruction: common fixed point impossible for any finite polygonal dissection of these targets, and in mixed signs both relative reversing maps cannot be ordinary reflections. Thus both two-owner reflection cycle types are excluded together even for zero closure columns, and D9 classifies each remaining two-owner orbit exactly. D12 gives an affine translation and endpoint constraint for every pure three-owner word. D13 supplies exact local geometric countermodels to unjustified cycle nonzero/uniqueness claims. D14 verifies B2.2's interacting-flat step and companion width proof in their actual scope.

Remaining proof obligations: no proof that both reflection types must occur (indeed D11 forces at least one glide), no elimination of all three-owner words, no universal rank>=2 or contradiction in the rank-one determinant, no exclusion of all bent or nonflat-Y cuts, no full lower bound. D10 uses a radial measure/differentiation argument independent of finite angle/length enumeration; it does not assume a common center for all candidates. The affine constraints should be passed to A/B/C/F before further word enumeration; use glide requirement and D12 word translations, not just linear group holonomy. No Lean code/build, no external literature priority check, no numerical candidate search or public submission. Original plan, shared synthesis, other branches and RandomPascal/CI untouched.
