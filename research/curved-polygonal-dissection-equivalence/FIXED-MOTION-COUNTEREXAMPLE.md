# Three Jordan pieces that admit no polygonal replacement with the same motions

2026-12-07 JST. Standalone counterexample to the fixed-isometry strengthening. This is NOT a counterexample to equality of minimum piece counts when motions may change.

## Statement

There are convex simple polygons P,Q and a dissection into three closed Jordan disks, with exact closed covers and disjoint interiors in both placements, for which no dissection into three nondegenerate polygonal Jordan disks can use the same list of three plane isometries. The counterexample uses only rotations and identities. It persists even if the replacement is allowed to discard all the original seam incidences and change all three piece areas.

Together with FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md, three is the least number of pieces at which this fixed-motion obstruction can occur.

## Explicit construction

Let P=Q=[-2,2]×[-2,2]. Put D={ (x,y): x²+y²<=1 }. Define

    A_1 = D,
    A_2 = P ∩ {y>=0} ∩ {x²+y²>=1},
    A_3 = P ∩ {y<=0} ∩ {x²+y²>=1}.

The upper piece has boundary obtained by following the upper half of the square boundary from (-2,0) to (2,0), then the horizontal segment to (1,0), the upper semicircle to (-1,0), and the horizontal segment back to (-2,0). These arcs are simple, meet only at consecutive endpoints and form a Jordan curve. The bounded closed region is exactly A_2 (e.g. by its vertical interval sections). A_3 is its reflection. A_1 is a Jordan disk. Thus all three are nondegenerate closed Jordan disks with disjoint interiors and union P.

Let alpha=2π√2 and let g_1 be rotation about the origin by alpha. Set g_2=g_3=id. Since g_1 D=D, the second placement has exact cover Q and pairwise disjoint interiors as well.

## Impossibility for arbitrary replacement shapes with the fixed motions

Suppose B_1,B_2,B_3 are polygonal Jordan disks with these same motions and both covers, regardless of their locations, areas or contact graph. Let K=B_2∪B_3, unchanged between placements. For any finite Jordan partition X=B∪K with pairwise disjoint interiors,

    B = closure(X minus K).

Proof: X minus K subset B by the closed cover. Also int(B) is disjoint from K: a point of int(B) on the boundary of another Jordan disk would have every neighborhood meet that other's interior, contradicting disjoint interiors. Hence int(B) subset X minus K and B=closure(int(B)) proves the equality. This argument uses no null-boundary assumption.

Applying this identity to the two placements with X=P=Q gives B_1=closure(P minus K)=g_1 B_1. In particular B_1 is a nonempty compact regular closed set invariant under the irrational rotation.

The powers of g_1 are dense in the group of rotations about the origin (the elementary density theorem for irrational multiples modulo one). By closedness, B_1 contains the complete circle through each of its points. Let r=max{|x|:x∈B_1}, which exists by compactness and is positive since B_1 has nonempty interior. The circle of radius r is contained in B_1 and consists of boundary points: every neighborhood of one of its points contains a point with norm>r outside B_1. A finite union of segments cannot contain that circle, since each line meets it at at most two points. Contradiction.

Alternatively, an irrational rotation cannot permute a nonempty finite set of polygon vertices away from the origin.

This rules out every polygonal replacement using g_1,g_2,g_3, not only those locally close to the original or with prescribed adjacency. Allowing a common coordinate change of the entire placement conjugates the motions and does not remove this obstruction. Dropping the rotating piece is not a replacement preserving the prescribed three nondegenerate pieces and their motions.

## Dense residual saturation in this example

In the straight-skeleton notation of FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md, F_1 is empty since the circle has no straight segment. In P the two triple sites on the circle are (1,0) and (-1,0); in Q they have the same physical coordinates, hence on the intrinsic A_1 boundary the Q marks are g_1^{-1}(±1,0). The other two pieces have ordinary circular seam points away from (±1,0); those circular points do not belong to their F either.

Start at x=(1,0) on A_1, a seed outside F. In Q it is placed at g_1 x, away from the two triple sites (irrationality). It matches exactly one of the two stationary outer owners on its ordinary circular seam at g_1 x. In P that same stationary occurrence matches A_1 at g_1 x. Repeating Q then P gives g_1^k x on A_1 for every k>=0. For positive k no point equals ±x, again by irrationality. All these steps are legal outside-F links. The points are dense on the whole circle. Thus R is genuinely infinite, and its closure on the central owner is a whole Jordan circle, not a finite list of isolated points. The argument does not rely on postulating an abstract interval exchange unconnected to actual Jordan pieces.

A finite fully synchronized subdivision fixing the original triple sites would force this orbit of subdivision vertices to be finite, so is impossible. Also the nonlinear material cannot be removed merely by replacing an entire arc with a chord and keeping the original motions, by the preceding impossibility proof. The stabilizer of the ENTIRE circular carrier contains the full circle rotation group, whereas the stabilizer of a proper compact arc is finite. The finite-arc theorem therefore does not extend by treating a closed circular component as a single arc.

## Scope relative to the actual minimum and contact topology

Here d_Jordan(P,Q)=d_poly(P,Q)=1 because P=Q. If the isometries may change, one can even preserve the three-piece contact topology: replace D by [-1,1]², use the two closed upper/lower parts of the remaining square outside that inner square, and use identity motions for all pieces. These are polygonal Jordan disks. They have the same three pairwise adjacencies, two triple sites at (±1,0), and same exterior ownership intervals. Thus this example distinguishes three claims:

1. Equality of the unrestricted minima — not refuted.
2. Preservation of contact graphs with freedom to change the motions — not refuted.
3. Unconditional preservation of the original individual motions, with or without contact preservation — false already at n=3 for convex targets.

The motion change is essential here, not a failure to approximate finely enough. An arbitrarily fine regular polygon is not exactly invariant under an irrational rotation. This construction is related to the circular-rotation mechanism in Sloane and Theobald, *On Dissecting Polygons into Rectangles*, author-hosted draft §13, Figs. 56–60 (https://neilsloane.com/doc/Rectangle4.pdf, printed pp. 30–31), but our pieces are all Jordan disks, both targets are convex, and the impossibility is quantified over every replacement with the specified motions. That literature's examples and conjectures about the unrestricted minimum are logically stronger and different.
