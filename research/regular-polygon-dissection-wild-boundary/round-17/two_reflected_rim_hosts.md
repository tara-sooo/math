# Two rim-covering labels related by a reflection: unequal regular hosts are impossible

Paper result independent of periodicity, rotation order, boundary area, and affine line balance. It must not be applied when the third label has no *bad* rim traces but can own an exclusive open rim segment.

Let S,T be distinct equal-area regular polygons. Normalize the two proposed rim-covering placements to identity and an actual reflection h. Assume their two closed cores cover both host rims in their respective placements. A sufficient variant is that they cover dense subsets of both rims, since the cores are closed. Then pointwise geometry gives

    ∂S ⊂ T ∪ hT,             ∂T ⊂ S ∪ hS.

Taking convex hulls and using h²=1 proves

    K := conv(S ∪ hS) = conv(T ∪ hT).

We prove such equality cannot occur for any distinct equal-area regular polygons and any single reflection h, whether or not the polygons have a common side normal.

## 1. Circumcircles, chords, and exposed vertices

A vertex of K must be one of the original or reflected vertices of EACH host, since these are finite convex hulls. The circumradii of S and T differ: at fixed radius R the area of a regular j-gon is R² j sin(2π/j)/2, strictly increasing in j≥3 by the decrease of sin u/u for 0<u≤2π/3. Thus each pair of one source and one target circumcircle (choose either original or reflected) intersects in at most two points. The four choices give at most eight vertices of K.

Put the reflecting axis horizontal and choose the original or mirrored copy of each host with centroid on or above the axis. If the centroid lies on the axis, all its original vertices lie on the common circumcircle of this host and its reflection, and are exposed in K. If the centroid is strictly above the axis, every original vertex with radial vector having strictly positive y-component is exposed in K: in its radial normal direction the circumdisk of the reflected host has strictly smaller support. Its reflected point is exposed too. A horizontal radial normal uniquely exposes one vertex in each copy, with their common support segment having both endpoints exposed as hull vertices. It follows that an even j-gon supplies at least j vertices of K (exactly j/2 upward vectors unless two horizontal vectors, which then supply four endpoints), and an odd j-gon supplies at least j−1. Thus no host with j≥10 can occur here; in particular the CORE scale exception (4,12) is already impossible.

Outside the two CORE scale exceptions (3,6) and (4,12), two distinct equal-area regular polygons cannot share a nonzero chord length. Indeed each chord squared is its parent squared side length times a nonzero sum of two squares in a real cyclotomic field (choose axes along a side and express the chord as a sum of unit side vectors). Equality of chord lengths would make the square of the side-length ratio a ratio of nonzero sums of squares in a common real cyclotomic field, strictly positive under every real embedding. This contradicts CORE §6's negative-conjugate statement and its lifting to the common field. For the (3,6) exception the triangle side length is √6 times the hexagon side length, larger than the hexagon's diameter (twice its side). Every triangle chord is a side, so there is still no common chord.

Now any one choice of source and target circumcircle can contain at most one vertex of K. If it contained two, their distance would be a chord of the original or reflected regular polygon represented by each circle, unless a centroid lies on the axis and the two circles of that host coincide. In that on-axis case, assign separate original/reflected vertex families: two shared vertices assigned to one such family would still give a chord. To bound sharper in the on-axis situation, observe that all K vertices lie on the same circle for the on-axis host, and its vertices from either family form a union of two interlaced regular angle sets; every original j-gon vertex is exposed. In the other host there are at most two circumcircles, each intersects this circle in at most two points; hence K has at most four vertices. If both hosts were axis-centered, there would be at most two vertices, impossible. If exactly one is axis-centered, its count j is therefore 3 or 4. For j=3, reflection either preserves all three vertices or contributes three distinct vertices except possibly one common vertex. Two angle sets of an original and its reflected regular polygon have equal or disjoint vertex sets, since each is a coset of the same finite rotation subgroup. Thus an axis-centered triangle gives 3 or 6 vertices (not 4 or 5); similarly square gives 4 or 8. The off-axis host must fit the corresponding exposed-vertex lower bound; the cases with ≤4 K vertices are addressed below.

If neither host is axis-centered, its two circles are distinct. A K vertex on both circles of a given host might be an original vertex of just one copy, so assign each K vertex an actual original/reflected copy for each host. Each cross-pair of actual vertex-copy families can contain at most one common vertex by the chord obstruction, regardless of circle overlaps. Hence K has at most four vertices in this case too. The same assignment actually gives the four-vertex bound in the on-axis case as well; the circle count in that case highlights the remaining small possibilities.

## 2. Exhaust the 3- and 4-vertex hulls

The bounds now exclude every count j≥6 (the odd lower bound j−1 suffices). An axis-centered pentagon has at least five exposed vertices. An off-axis pentagon with at least three strictly upward radial vertices has at least six exposed vertices. If it has only two, they are adjacent, separated by 72°, so cannot realize both horizontal extrema: a maximizer of x lies within 36° of its rightward direction and a minimizer within 36° of its leftward direction, and the two angular distances are at least 108°. Thus at least one horizontal support level is not represented by the four already exposed original/reflected points; it supplies an additional vertex of K. This excludes five.

Only the pair triangle/square remains. If the square is axis-centered, K has four vertices (eight is impossible), so reflection preserves the square. Then the triangle is contained in that square and has equal area, impossible for distinct compact convex bodies with nonempty interiors. If the triangle is axis-centered, K has three vertices (six is impossible); an off-axis square has at least four exposed vertices, impossible. We may assume both centroids are strictly above the axis after reflection choices.

An off-axis square with a horizontal radial vector has six or more vertices in K: one strictly upward radial vertex and its reflection, and two segment endpoints at each horizontal extreme. Thus exactly two adjacent strictly upward original radial vertices and their reflections furnish K's four vertices. Their x coordinates are distinct (otherwise these two upward vertices would be endpoints of a vertical square side, whose two adjacent radial vectors have opposite vertical signs). K has exactly two distinct x levels, and its two upper vertices belong to the same square copy.

For the triangle, if it has two strictly upward radial vertices, these and their reflections exhaust K; hence its two upper vertices also come from the same original copy. This gives a common chord length with the square, contradiction. If it has exactly one strictly upward vertex and no horizontal radial vector, that positive radial angle lies strictly between 60° and 120° since the other two angles differ from it by ±120° and point downward. Those two other vertices then realize the distinct strict x extrema, and the exposed upper vertex has a third x value. Incompatible with the square K. Finally if a radial vector is horizontal, its vertex supplies the upper endpoint of one x-extreme at the centroid height, and the other two original vertices share the opposite x-extreme. The higher of those original vertices beats both reflected heights there, since the centroid is strictly above the axis. Both upper K vertices thus belong to the original triangle, again giving a common chord length.

This excludes every pair. No assumption that either full host is itself invariant under h was used.

## 3. Direct width check for a fixed common normal

When the axis of h is parallel to a common outward normal, a shorter contradiction is available. The width in that direction is unchanged by reflection symmetrization. For even j its square divided by area is 4/(j tan(π/j)), strictly increasing to 4/π from below. For odd j the width is the apothem plus the circumradius. Setting t=π/(2j), y=tan t, its square divided by area equals

    (4/π) arctan(y)/(y(1−y²))
      = (4/π) ∫₀¹ 1/((1−y²)(1+y² z²)) dz.

The integrand strictly increases with y>0, since the denominator is 1−y²(1−z²)−y⁴z², so odd widths strictly decrease in j to 4/π from above. Thus distinct equal-area counts give different widths in a common side-normal direction. The convex-hull proof handles the absence of a common normal too.

