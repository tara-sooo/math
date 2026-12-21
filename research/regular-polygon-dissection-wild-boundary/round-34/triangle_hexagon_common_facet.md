# Triangle–hexagon: the three compulsory tip images cannot lie on one facet

Normalize S and T as in [the true-vertex-anchor certificate](triangle_hexagon_vertex_anchors_all_angles.md). This time allow the three triangle tip images y_i to be *any* points on one **closed** hexagon edge, including repeated points and either endpoint. No angular group or determinant hypotheses are imposed. **Every such pose has an open Hall failure of rank ≤3.** Consequently any fractionally feasible pose stays a uniform positive distance from the common-facet stratum. This statement does not exclude poses with the three anchors on different facets or in the interior of T.

## Only two types of continuous boxes

Rotate the hexagon so the common facet is horizontal at height r=√3/2 with horizontal coordinates −1/2≤x≤1/2; the target lies below it. Each one of the three full 60-degree tip germs is mandatory, since only its map is legal near its source vertex. Thus its cone is contained in the closed *lower* half-plane based at its apex, including at endpoints of the facet. Call a cone right-tangent or left-tangent if its boundary ray runs horizontally in the corresponding direction. One cone cannot be both.

* If both tangent types are present, use the full source-triangle permutation group to index the right-tangent cone by 0 and the left-tangent cone by 1. Their inward bisectors have angles −π/6 and −5π/6 respectively. Their facet coordinates x_0,x_1 are arbitrary; the remaining x_2 and inward-bisector tilt t_2 relative to the downward vertical are arbitrary in [-1/2,1/2] and [-π/3,π/3]. This includes further tangencies and endpoints.
* Otherwise there has to be at least one tangent cone, since three isolated apices cannot cover the whole facet. Reflect the target horizontally if necessary so that there are right-tangent cones but no left-tangent one. To cover the facet arbitrarily near its left endpoint a right-tangent cone must be **based at** that endpoint. A cone based elsewhere on the facet cannot reach that endpoint without its missing left tangent. Thus the 120-degree target corner there must be covered by cones based at the corner itself; one 60-degree cone cannot suffice. Exactly two of the three have this apex, since three compulsory 60-degree cones at the same 120-degree corner have an open overlap. These two mandatory sectors must tile the 120-degree corner, with the second bisector directed vertically down. The third apex ranges over the entire facet with arbitrary inward tilt as above.

This covers even the cases in which no general-position block of paired vertices has been identified. For each of the two types all eight determinant triples are needed and are enumerated. If solid coverage or obligatory tangent-cone containment failed in the reduction, a positive-area obstruction already exists.

## Integer verification

[triangle_hexagon_common_facet.py](triangle_hexagon_common_facet.py), immutable source commit `7e114800f8e8c19d5531c8786a568ae2a9e70399`, uses the same strict cover and open two-to-one/three-to-two box predicates as [the original certificate](triangle_hexagon_vertex_anchors_all_angles.md), without any unique-apex vertex shortcut. The exact pose is
`
y_i = x_i + i r,
psi_i = −π/2 + t_i,
f_i(z)=y_i+exp(i psi_i) conj(C_sign(−v_i/√2)) C_sign(z−v_i).
`
At the center of each box the angle multiplier uses the exact Cayley rational at the dyadic midpoint of s_i=tan(t_i/2), as before. The forced tilt endpoints s=±1/√3 are outward-enclosed between the rational endpoints ±.57734 and ±.57736 in the indicated order; the free interval uses ±.578. For x one uses closed dyadic intervals with independent bisection. The largest x and s widths are split, with equal coverage of the shared midpoint. The change of y is at most half the x-width; it is simply added to the previous per-step variation bound. The support, multiplier, integer overflow and roundoff bounds from §3 of the original note continue to hold (midpoint horizontal flooring <1 scaled unit, fixed vertical anchor error <2; the 700-unit allowance is unchanged).

|type|splits|vertex miss|uncovered|two-to-one|fork|maximum depth|
|---|---:|---:|---:|---:|---:|---:|
|both tangent types|7397|264|4323|2818|0|15|
|two coincident at the endpoint|617|0|208|404|13|13|
|all|8014|264|4531|3222|13|15|

All 16 roots terminate, with 8030 terminal boxes = 8014 splits + 16 roots and no unresolved parameter. In particular there is a fixed δ>0 such that for each target facet E in a feasible pose at least one tip image is at distance ≥δ from E. Otherwise, after relabeling by source tips, take a convergent subsequence of isometries and dominated source submeasures, and use continuity of pushforwards on the fixed compact source. Some limiting common **closed** facet then supports all three apexes, contradicting the result; the six facet choices are finite. No numerical δ, no different-facet exclusion and no complete triangle–hexagon proof are claimed.
