# No proper crossing in either transport direction for the two adjacent domino owners' common source side

**Theorem.** Take the three regular-closed connected-core residual for an equal-area equilateral triangle and square; reflections and arbitrary original compact pieces are allowed. In the two-adjacent-domino case, AB and AD are held whole by 0 and 1, A is shared just by them, B,D,C are exclusive to 0,1,2. Write v0,v1 for the unique source triangle tips of 0,1. On their true common side [v0,v1] take *any* closed true i-owned prefix from v_i for each i=0,1. Their two transported finite straight segments cannot meet **transversely in both relative interiors**. In particular the two **maximal** actual prefixes cannot do this, even if their crossing-point preimages would be in reverse order. Conversely [the inverse whole-side theorem](https://github.com/tara-sooo/math/blob/628f35fec096ef98d8280fd5f3295af04d425cac/research/regular-polygon-dissection-wild-boundary/round-37/two_adjacent_full_square_sides_never_cross_in_triangle.md) already rules out a transverse crossing of the two inverse AB/AD bars. This new bidirectional conclusion holds for all three motions and translations; the third is entirely absent from the new certificate.

## Geometric input; neither a common switch choice nor a length estimate

Suppose x is a proposed proper target crossing of the true source prefixes. Denote the inverse images by a=g0(x) and b=g1(x) in [v0,v1]; they may be either way round or coincide. The two target lines support their respective full materials since each is the image of a source supporting line. Both roots y0=f0(v0),y1=f1(v1) are accessible from the appropriate material open sets. The [support-tail theorem](crossing_support_arms_inaccessible_tails.md) therefore puts each root **outside** the opposite source-side supporting half-plane transported into the target. Its positive, forward inward tail starting at x is inaccessible to its own open material.

The points a and b are ordinary points of the source side, because each is interior to its finite rooted prefix. Neither of these points is exclusive: if a were exclusive to 0, a relative neighborhood where its true material fills the whole local source half-disk would give access to nearby points on the incoming transported line, including along its inaccessible positive inward tail. Similarly at b. No third color meets this side ([zero remote](triangle_square_all_actual_opposite_contacts_excluded.md)), so **both a and b belong to both true materials**. In particular

    x=f0(a)=f1(b),         f0(b) in Q,         f1(a) in Q.

The proof below uses exactly these last two cross-image memberships, not extended inward tails of equal length. Thus there is no order condition or 60-degree hypothesis. Compare [the general 60-degree return](https://github.com/tara-sooo/math/blob/408c21d64edce8d6e7c8f51990dec22284bda342/research/regular-polygon-dissection-wild-boundary/round-37/one_source_side_opposing_arms_angle_exceeds_sixty.md), whose separate sign-free theorem remains available for other polygonal hosts. Here the opposite-direction *whole-bar* obstruction, specific to this triangle and square, replaces that argument.

## Exact finite calculation

[Standalone Node verifier at its immutable commit](https://github.com/tara-sooo/math/blob/234176146b91ab1a091f2057e512316c2edce856/research/regular-polygon-dissection-wild-boundary/round-37/check_two_domino_common_source_side_no_forward_crossing.mjs), blob contents checked both at the commit and on the research branch. Run:

    node check_two_domino_common_source_side_no_forward_crossing.mjs

The square is the side-one [0,1]^2, with A=(0,0), B=(1,0), C=(1,1), D=(0,1). In the checker's oriented source frame the vertices are (0,H),(-r,0),(r,0), with H=3^(1/4), r=3^(-1/4), in 0,1,2 order. The outward source-face normals opposite these vertices are W_0=(0,-1), W_1=(sqrt(3)/2,1/2), W_2=(-sqrt(3)/2,1/2). Despite their name as face normals, these same vectors are the **inward angular bisectors at their corresponding source tips**, which the matrix construction transports. The common actual source side is face 2. The two ordinary tilted tip-bisectors are parameterized by independent signed rotations delta_i from the outward target normals of AB and AD. Each |delta_i|<=30 degrees: the nonapex vertex-to-edge perpendicular lies in the triangle cone since its foot is on the owned square side. The true-corner exception is already excluded by the global corner theorem; a surviving ordinary tangent is fully included. Both determinant signs of each independent O_i are enumerated.

For each i use f_i(z)=y_i+O_i(z-v_i), its true inverse g_i, in Q coordinates. The six continuous unit-cube unknowns (apart from the two angular parameters) are the two pairs of apex coordinates y0,y1 and the fractions for a from v0 and b from v1 along the common side. Fixed angles make all the following conditions linear or a four-arm disjunction of linear ones:

1. The inverse images g0(A),g0(B),g1(A),g1(D) are in the closed source triangle.
2. f0(a)=f1(b) and that point and f0(b),f1(a) lie in the closed square.
3. g0(y1) and g1(y0) are not in the strict inner half-plane of true source face 2, by the rooted support rule (closed necessary inequalities).
4. The inverse AB/AD segments do not cross properly. Equivalently, either both ends of inverse AD are weakly on one same side of inverse AB's line, or both ends of inverse AB are weakly on one same side of inverse AD's line. Parallel lines and all endpoint contacts are retained by this relaxation. In the code hb(0,z) is the target ordinate of f0(z), hb(1,z) the target abscissa of f1(z); their zero lines are the respective actual pulled-back supports.

No restriction on the order of a and b, their separation, a third angle, ternary sites, protected triangle caps, fractional area, or a neighborhood of any one angular placement enters this calculation. The closed angular half-tangent enclosure [-267950,267950]/1000000 contains the whole [-tan(15 degrees),tan(15 degrees)] independently twice. The third zero-width input axis is unused. The printed rows are sign, visited angular boxes, certified leaves, LP calls, maximum angular depth, leaves closed by contraction alone, unfinished indicator, unfinished box:

    0 305 153 1072 11 5 0 []
    1 85 43 99 6 11 0 []
    2 73 37 78 7 8 0 []
    3 331 166 918 10 21 0 []

These are 794 boxes, 399 contradiction leaves, 2167 LP calls, maximum depth 11, all four roots exhausted. No fixed-angle grid or translation samples substitute for the continuous test.

The verifier uses the same positive-guard integer/Farkas scheme as [the former all-angle certificate](check_three_full_sides_all_angle_interval_dag.mjs). Rational half-angle endpoints and the three radical enclosures are outward rounded or checked by integer powers. Every DAG coefficient is evaluated on the *whole* angular box, replacing it by its lower bound against nonnegative unit-cube variables. Coordinate contraction is outward; at the contracted origin the interval coefficients are rebuilt before certificates. Floating simplex is only a nonnegative integer-multiplier proposal generator. Every accepted inequality contradiction verifies all signed integer products under 2^52, and a strictly positive minimum of the aggregate affine form on the entire unit cube. If a disjunction is used, every child must close; rejected multipliers/undecided LPs instead cause the continuous box to split or the program to report an unfinished leaf. The area equalization is used only in the physical problem's dimensions, not as an added boundary hypothesis.

**Scope.** The two adjacent whole square sides no longer cross when sent to the triangle; now the two corresponding true prefixes on their common source side cannot cross in the other direction either. No conclusion is made here about unrelated two-arm pairs, endpoints touching, all remaining poses in this two-domino case, the exclusive-whole-side case, or the general lower bound. In particular the two-direction no-cross property is necessary, not a model realizing an alleged counterexample.
