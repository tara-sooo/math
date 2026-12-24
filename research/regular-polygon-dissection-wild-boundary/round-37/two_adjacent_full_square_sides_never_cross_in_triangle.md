# No proper crossing at all between the two actual adjacent square dominoes

**Hand theorem, all placements.** In the triangle–square three-core residual with arbitrary compact original pieces and independent Euclidean motions, suppose the square sides AB and AD are wholly held by different materials 0 and 1, A is shared by those two, and B,D,C are exclusive to 0,1,2, respectively. Then the two **finite inverse unit segments** do not cross transversely in their relative interiors, for every translation and orientation, including independent mirrors, all placements of the third material, and boundary-tip charts. This does **not** claim that a disjoint, tangential or endpoint contact cannot occur, nor that every such two-domino pose has been excluded.

We use [the geometric two-hinge lemma](https://github.com/tara-sooo/math/blob/1dcf5c8bafe0ff6943688972bf4dc7e86daa7c80/research/regular-polygon-dissection-wild-boundary/round-37/two_shared_hinges_force_obtuse_source_crossing.md), including its proof by explicit triangular or quadrilateral Jordan curves. The new last step below is elementary and requires no interval program, no external numerical premise, no measure bound, and no constraints on the third isometry.

## 1. Exactly which genuine material points are needed

If the two bars cross properly at x, let a=g_0(A), b=g_1(A), p=|x-a|, q=|x-b|, so 0<p,q<1. Let d_0,d_1 point from a,b toward x and their respective exterior endpoints; n_0,n_1 are the corresponding inward unit normals. The two physical support tails go from x toward a,b rather than the accessible exterior endpoints. The source contains the entire original unit bars and in particular their exterior endpoints x+(1-p)d_0, x+(1-q)d_1.

The same lemma proves that each material actually owns both target initial arms [A,f_0(x)] and [A,f_1(x)]: each image of x is nonexclusive as a limit of its own inaccessible inward tail, no third material can occur on AB or AD, and the other label's rim trace cannot jump across its missing exclusive far endpoint. Thus the two **secondary** source endpoints
```
a+q n_0,             b+p n_1
```
are in the true triangle. This is the key strengthening over just testing the two target solid masks. At a right-angle target vertex the new arm really points along the respective inward normal regardless of determinant.

The same earlier result rules out all beta<=90 degrees, where beta is the angle between d_0 and d_1. Its circuit goes through the proper crossing x in the ordinary interior of the source, so the possible exception of the whole triangular rim is inapplicable. We now rule out beta>=90 degrees geometrically as well.

If one of the two protected triangle tips lands at an endpoint of its held side, it cannot be the exterior endpoint: an exclusive square corner has a filled 90-degree germ whereas the source tip brings just 60 degrees. If it lands at A, then a or b is its original exclusive source tip. The inward support tail makes that terminal point belong also to the other material, impossible. Thus in a proposed proper crossing both first two charts are ordinary. We do not need the full, separate true-corner-landing classification.

## 2. A strict length contradiction

Normalize the equilateral source triangle in some orthonormal coordinate system to
```
v_0=(0,0),           v_1=(L,0),          v_2=(L/2,H),
L=2/3^(1/4),          H=3^(1/4).
```
In each ordinary chart the inverse bar is tilted at most 30 degrees from the base opposite its own true tip: the perpendicular from the target tip meets the owned finite square side and its ray is in the 60-degree cone. Moreover d_i is the choice nearest to the base direction **from the other full-side material's tip toward v_2**. For clarity, the dot product of that untilted base direction with the other untilted, source-tip-facing normal is cos(150 degrees). The combined two directional errors are at most 60 degrees, so this choice has nonpositive scalar product with the actual other inward normal. The opposite choice has nonnegative scalar product. Since x is a proper crossing with a,b the two privileged inward ends, d_i has strictly negative scalar product with that normal. This fixes the direction, without assuming any rotation signs for the motions.

Consequently the polar angle of d_0 lies in [90,150] degrees and that of d_1 in [30,90] degrees. If beta>=90 degrees, the first angle is in [120,150] and the second in [30,60]. Write them 90+u and 90-v. Thus
```
30 deg <= u,v <= 60 deg,
d_0=(-sin u, cos u),       n_0=(-cos u,-sin u),
d_1=( sin v, cos v),       n_1=( cos v,-sin v).
```
The normal signs follow from b being inward for bar 0 and a inward for bar 1, equivalently n_0 dot d_1<0 and n_1 dot d_0<0.

Write x=(X,Y). Both new true endpoints must lie above the horizontal source base. Using a=x-p d_0 and b=x-q d_1 gives
```
Y >= p cos u + q sin u,       Y >= q cos v + p sin v.
```
Meanwhile the two original exterior endpoints must lie inside the source triangle. Use only the **left** inclined side y<=sqrt(3)x for the first one and the **right** inclined side y<=sqrt(3)(L-x) for the second one. Adding yields
```
2H = sqrt(3)L >= 2Y + (1-p)(cos u+sqrt(3)sin u)
                       + (1-q)(cos v+sqrt(3)sin v).
```
Insert the two lower bounds for Y. Since both sines lie in [1/2,sqrt(3)/2], one has sqrt(3)sin u >= sin v and sqrt(3)sin v >= sin u. The right-hand side is at least
```
cos u+cos v
 + p sin v + (1-p)sqrt(3)sin u
 + q sin u + (1-q)sqrt(3)sin v
>= (cos u+sin u)+(cos v+sin v)
>= sqrt(3)+1.
```
The last bound follows from the minimum of sin t+cos t on [30,60] degrees, which is attained at either endpoint. But
```
sqrt(3)+1 - 2H = (3^(1/4)-1)^2 > 0.
```
This contradiction finishes the obtuse branch, and hence forbids **every** proper crossing of these two real full bars.

## Consequences and limits

In any remaining two-domino pose the actual two inverse edges are disjoint or have only a nonproper contact (including collinearity unless excluded separately). Thus any orientation region which independently forces proper crossing is a complete all-translation exclusion for this stratum. In particular the earlier [barycentric unit-bar rule](barycentric_unit_bars_force_true_crossings.md) yields the whole two-heading nearly-parallel-to-base band with the third heading free, without any computational certificate. This proof eliminates the entire positive-crossing branch, **not** the whole adjacent-two-domino alternative, the exclusive-whole-edge alternative, the full 3x4 theorem, or the other regular polygon cases.

Only the final AM–GM margin uses the equilateral-triangle/equal-unit-square dimensions. The hinge-cycle inequality beta+gamma>pi for any nonacute true target angle gamma and two physical shared hinges remains applicable independently to other polygon pairs. The exact geometrical separation in the remaining zero-crossing case does not follow from that earlier general inequality.
