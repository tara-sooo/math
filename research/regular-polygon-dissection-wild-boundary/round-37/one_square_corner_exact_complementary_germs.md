# The exact 30-degree and 90-degree germs opposite a single square-corner landing

A geometric/actual reduction for one of the remaining triangle–square strata, not a full exclusion. All distances are in the unit square. Let its corners be A=(0,0), B=(1,0), C=(1,1), D=(0,1). By [the double-corner exclusion](triangle_square_double_corner_exclusion.md) at most one distinguished triangle tip may land at a true square vertex. If it lands at A, [the corner lemma](square_corner_tips_and_rim_sectors.md) allows a square symmetry to put its 60-degree compulsory sector between the rays at 0 and 60 degrees. Its whole finite triangle mask W₀ contains B but misses C by the strict gap (1+√3)/2−H>0, and misses D by its aperture. Its actual germ at A, not just its enclosing mask, is that whole local sector.

The two other apexes lie away from A and C. For every such y in Q, the angle A y C is at least 90 degrees, since the square lies in the disk of diameter AC. No 60-degree triangle mask based at y can contain both A and C. At A some foreign actual label must occur, because the known sector is only 60 degrees of the true 90-degree quadrant. At C some foreign actual label must occur, since W₀ misses C. Consequently exactly one of the other masks contains A, and exactly the other one contains C. Call their labels j_A and j_C, respectively.

It follows that **C is an exclusive 90-degree square corner** of j_C with its full open-sector germ, whereas **A has exactly the two true sectors of angles 60 and 30 degrees**, the second belonging to j_A on directions from 60 through 90 degrees. Indeed W_{j_C} has positive clearance from A and W_{j_A},W₀ have positive clearance from C. In a sufficiently small neighborhood at A, j_A must fill the remaining open sector and its closure; no part of the known open 60-degree sector is in that closed regular core. Both actual sectors pull back by their own inverse isometries to prescribed local material fans on the source triangle.

Since D is outside W₀, at least one other core holds D. If j_A does, it genuinely holds the adjacent square-corner pair A,D; if j_C does, it genuinely holds C,D. Both alternatives may occur simultaneously. In the first case j_C is the exclusive opposite-corner owner, not a second owner at A. In the second case j_A is still a true 30-degree tip owner at A. Any normalization which assigns the double label without preserving these complementary forced sectors loses information.

## Uniform and pose-dependent clearances

Here is a simple explicit clearance independent of the detailed placements. For a triangle mask W containing one diagonal endpoint C as a *nonapex*, let its apex y differ from A,C and suppose the compulsory radius-r sector at y is in Q, where
```
     r = L−√2 > 1/10,     L=2/3^(1/4),      H=3^(1/4).
```
That radius is available for every actual source tip: the other two inverse squares each have diameter √2 and contain a different source vertex a distance L away. Closed radius r follows by taking closures from the open compulsory sector. All directions from y into W are within 60 degrees of yC, while yA is at least 90 degrees from yC. Therefore
```
                 dist(A,W) ≥ |y−A|/2.
```
This is a bound by distance to a cone, not a statement that A is outside the square.

Also |y−A|>1/500. Suppose otherwise. Each of the two unit extreme rays e of the compulsory cone obeys e_x,e_y≥−(1/500)/r>−1/50, as y+re lies in the closed square. A unit direction obeying both component bounds is within arcsin(1/50) of the first quadrant. Choose arguments of both rays in [−arcsin(1/50), π/2+arcsin(1/50)]; that interval has length <π, so their inward bisector n is within arcsin(1/50) of some n₀ with argument in [π/6,π/3]. The elementary inequalities sin(1/40)≥1/40−(1/40)³/6>1/50 give |n−n₀|≤arcsin(1/50)<1/40 (unit chord is no longer than angle). As C∈W its base constraint would require
```
 H ≥ (C−y)·n ≥ (1+√3)/2 − √2/40 − 1/500 > H,
```
a contradiction. For the last strict inequality use √3>1.732, √2<1.415 and H<1.317 (by squaring or taking fourth powers). Thus **dist(A,W)>1/1000**. Interchanging A,C gives the corresponding clearance from C of any mask containing A as a distinct vertex-direction site.

Applying this to W_{j_C} at A and to W_{j_A} at C, the two full complementary sectors at A, and the exclusive sector at C, hold on the entire relative open radius-1/1000 disk (and its closure by regular closure). For C the fixed W₀ gap is already >(1/1000). The actual available radii can be much larger, and the pose-dependent bound above is intended for use in sharper interval tests. No arbitrary-boundary local-connectedness or finite length is used.
