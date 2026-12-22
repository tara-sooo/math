# Mixed-angle translation cube around the all-two-point-Hall control

**Theorem.** In the unit-area coordinates
\[
 S=\operatorname{conv}\{(0,h),(-r,0),(r,0)\},\quad h=3^{1/4},\ r=1/h,\qquad Q=[0,1]^2,
\]
write $f_i(x)=Y_i+U_i(x-v_i)$, labeling the source tips in the displayed order. Set
\[
 t=(3732/1000,\ 350/1000,\ -550/1000),\quad e=(-1,+1,-1),\quad
 U_i^0=R_{2\arctan(t_i)}\operatorname{diag}(1,e_i).
\]
If $\|U_i-U_i^0\|_{\rm op}\le1/500$ independently for all three labels, **no choice of any of the six translation coordinates** yields a three-core dissection. No placement of the tips is fixed. No boundary regularity, null area, or finite length is assumed. This is a genuine subfamily of triangle–square, not a result for the full angular space.

This family includes the exact three linear parts of the [all-two-point-Hall control](triangle_square_all_two_point_hall_is_insufficient.md). Indeed $\tan(5\pi/12)=2+\sqrt3$, and by the mean-value theorem
\[
 |5\pi/6-2\arctan(3.732)|
 \le 2|2+\sqrt3-3.732|/(1+3.732^2)<7\cdot10^{-6}.
\]
The other two nominal rotations coincide exactly. Thus **even after one changes all three translations**, these control angles cannot produce three connected interiors. The control itself passes every geometric one- or two-point Hall test, in both directions, including exceptional points. We do not claim that the area tests here disallow every bare fractional allocation at these angles: the universal translation proof also uses actual ordered rims, genuine common points and the physical crossing restriction. Nor do we assert that rank three suffices at other angles.

## 1. Shared physical base and a third-order area rule

Use the same 48 exhaustive named-rim types and the identical outer affine base as in [the direct adaptive theorem §§1–2](adaptive_direct_angle_cube_and_physical_crossings.md). Those types include coincident switches and all permissible distributions among three actual exclusive arcs. Evaluate in both directions. Keep all four lower true host guards after mapping into the square and all three after mapping into the triangle. Two common points in the two tags are separate variables. The direct-angle fixed example and the present, mixed example use different data. In particular this calculation does not assume that rank-two tests by themselves will succeed.

Here is the extra finite **three-to-two disk template**. Fix a current tag $H$ for the three *origin* disks and write $T_i:H\to H'$ for the three ambient isometries. For a root $p$ and distinct $i,j$, set
\[
 u=T_i p,\quad v=T_jp,\quad b=T_l^{-1}u,\quad c=T_m^{-1}v
\]
where $l\ne i,m\ne j$; $l=m$ is allowed. Certify the following with a common strict margin:
* $p,b,c\in H$ and $u,v\in H'$, in their interiors;
* the three points $p,b,c$ are pairwise separated (one chosen signed coordinate lower bound for each pair is sufficient);
* at $p$ the remaining label $k\notin\{i,j\}$ misses $H'$; at $b$ every label other than $l$ misses $H'$; at $c$ every label other than $m$ misses $H'$.

Three equally sized disjoint origin disks must then lie, as area demands, over at most the two equal-radius disks around $u,v$. It is unnecessary that the latter disks be disjoint. This is an ordinary open area contradiction for the **necessary coupling** of any actual dissection, not a count of isolated frontier points or a summation of the areas of overlapping closed pieces.

For clarity the common scale here is $\rho=1/1000$, geometric numerical allowance $\varepsilon=1/10^5$ and angular radius $\eta=1/500$. With the rational reference hosts and matrices of [the previous cube](adaptive_direct_angle_cube_and_physical_crossings.md), require the unperturbed-root guard margins $\rho+\varepsilon$, the one-step site margins $\rho+1.6\eta+2\varepsilon$, and the two-step site margins $\rho+3.2\eta+3\varepsilon$. For *half* a signed coordinate of $b-p,c-p$ use $\rho+1.6\eta+4\varepsilon$, for half a signed coordinate of $c-b$ use $\rho+3.2\eta+4\varepsilon$. The missed one-step competitor at $p$ is outside a selected facet by at least $\rho+1.6\eta+2\varepsilon$. The missed three-step words ending from $b,c$ use $\rho+4.8\eta+5\varepsilon$. To verify these margins, the levers from a point in the correct host are at most $2r<1.6$ forward and $\sqrt2<1.6$ backward. Thus the change of one more nominal isometry costs at most $1.6\eta$ plus error of the reference source vertex and of the incoming point; the unit guard error is smaller than $\varepsilon$ in the bounded hosts. The zeroth-step host inequalities first confine the movable root to the bounded host, then the one- and two-step valid-site guards apply in order. Miss tests are justified by comparing the third output if it were in the relevant host, or directly using its preceding true input inside the appropriate host. The true disk radius $\rho/2$ leaves clearance in all tests. True triangle constants are enclosed by comparing exact powers with the stored rational brackets.

## 2. Covering the translations with certified affine choices

Every displayed nominal point is affine in the two coordinates of $p$ and in the six translations, since the three reference matrices are fixed. For one specified origin tag, labels, competitor facets and separating signed coordinates, solve for $p(Y)$ where three selected sufficient rows have the same value. Their two direction differences must have nonzero determinant. This is simply an affine proposal: substitute it into **every** guard row. No choice of center is accepted on the basis of a maximizer or a grid sample. As in the earlier theorem, the forbidden intersection of all sufficient halfspaces yields an exhaustive disjunction of their weak failures. The solver used searches of both possible origin tags; for its difficult bases it intersected the actual two-dimensional affine halfplanes in the proposed receiver rather than relying only on a finite grid. All discovery calculations are omitted from and unnecessary for the certificate verifier.

If the outward failure rows are $R_j\ge0$, then a feasible solution has some $R_j\ge0$. One can condition that alternative on $R_1,\ldots,R_{j-1}\le0$: choose its first nonnegative row. This covers all feasible poses even if some inequalities vanish identically or at a boundary. The tree supports both this ordered weak cover and the ordinary disjunction; it never infers nonexistence from a missing numerical witness.

Also retain the adaptive two-disk template and the actual supported-arm crossing rules proved in [the direct theorem](adaptive_direct_angle_cube_and_physical_crossings.md#2-turning-a-genuine-arm-crossing-into-affine-inequalities). All crossing tests include the actual inward normal, hence apply unchanged when some frames are reflected. The checker implements optional one-point and bilateral-exclusive-rim rules, but the fixed result here uses **zero** of either. Nor does its tree require any unverified finite frontier-depth claim.

## 3. Reproduction, result and limits

The [standard-library exact verifier](check_adaptive_rank_three_movable_windows.py) is fixed at **94a2d0a7bec5b6a22b1199d574739fa0c7d50fcf** and the [complete 48-root data](rank_three_mixed_full_translation_tree.b85) at **5491de811bd2adde3196cbd1ffd3ccf3343a03bf**. The latter is ordinary base85 text around zlib-compressed JSON; the verifier decodes it using the Python standard library. Fixed-commit and dedicated-branch readback matched for both (data blob `3d94c9ded07a1b3b682302b877cfda12ab25b903`). Replay:
~~~sh
python3 check_adaptive_rank_three_movable_windows.py rank_three_mixed_full_translation_tree.b85
~~~
Do not pass the optional partial-report flag when certifying all 48 roots. Every coefficient and signed multiplier is reconstructed in exact rational arithmetic; rows are rounded outwards on the stated variable box and the final weighted contradiction is checked strictly. The observed tally is:
* 48/48 rim types, **5,732** exact contradictory leaves;
* **29** physical supported-arm crossing nodes;
* **77** adaptive two-to-one disk nodes;
* **184** adaptive three-to-two disk nodes.

These 6,022 nodes have no unresolved branch. The input determinant word is explicitly $(-,+,-)$ and the angular radius is exactly $1/500$, independent of all translations. The result is not extrapolated to different sign patterns except by legitimate rigid symmetries, or to the full problem or a Lean proof.
