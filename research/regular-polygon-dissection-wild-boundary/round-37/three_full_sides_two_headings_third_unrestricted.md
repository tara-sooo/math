# Two prescribed headings, the third entirely free, with zero or one physical full-bar crossing

In the triangle-square three-different-owner full-unit-side stratum, label the bottom, left, right owners 0,1,2, and normalize their corresponding source tips to (0,H),(-1/H,0),(1/H,0), H=3^(1/4). Write W_i for the true source inward bisector direction and N_i for the target **inward** normal of the owned square edge. For det O_i=e_i=+1 or -1 define delta_i by O_i W_i = Rot(delta_i)(-N_i). This angle convention is in the **target** plane and does not silently identify e_i=+1 and e_i=-1.

**Concluded family.** If tan(delta_0/2) lies in [-.123170,-.120170] and tan(delta_1/2) in [.120170,.123170], no physical three-material dissection exists, for **all three translations, all signs, and every possible third heading**. The two intervals vary independently. This includes every zero-crossing, every solitary crossing, all endpoint contacts/parallelisms, and all three possible choices of the solitary pair. Multiple proper full-bar crossings were previously excluded [in the matching theorem](https://github.com/tara-sooo/math/blob/de10e5162dd31d5d9dc62be1242ba053ce641cf3/research/regular-polygon-dissection-wild-boundary/round-37/three_true_side_crossing_graph_is_a_matching.md). The separate elementary 1/16 small-sine result is not used. No angular assertion outside the stated first two ranges is implied.

## Effective dimension and the whole direction range

The only variables for fixed headings/signs are the two coordinates Y_i=f_i(v_i) in the square for each material; three switch fractions on the three source edges; a switch fraction on the top square edge; the two coordinates each of one actual common source point and one actual common target point; and two parameters on the potentially intersecting full bars. The sixteen variables all range in [0,1] by the linear source change x=(2u-1)/H, y=Hv and ordinary square coordinates. Source and target common points are not identified with one another.

For a positive distance from Y_i to the line of its own full unit side, the direction from Y_i to its perpendicular foot is -N_i. The foot is on the unit side, which is contained in f_i(S); therefore this direction is within 30 degrees of O_i W_i. This covers every tip on a different side as well. Consequently |tan(delta_i/2)|<=2-sqrt(3)<.268. If Y_i itself is on its owned full side it cannot be a relative interior point (a 60-degree cone cannot contain two opposite rays). At an endpoint the exact 60-degree tip wedge is contained in the square corner and owns the tangent ray along the side; that ray must be an extreme ray of the wedge, since it is extreme in the containing square tangent quadrant. The angle from -N_i to its bisector is +120 or -120 degrees. Thus the three third-heading charts [-.268,.268], +120 degrees, -120 degrees really cover all physical cases. No finite orientation sample or unverified density assertion substitutes for this coverage.

## Linear inequalities imposed at each angular box

Translations enter as f_i(x)=Y_i+O_i(x-v_i); every scalar constraint is affine in the 16 unit variables. Both determinants are included.

1. Each square full edge has both inverse endpoints inside the finite source triangle. On each source edge between v_i,v_j a true switch belongs to both labels (the other tip holder has positive clearance there). The trace of each named label on the true source rim is connected and avoids its opposite edge; the two segments from its tip to its switches are actual supported arms. The left/right labels meet on the top edge: bottom owner reaching top would, by connected rim trace and full bottom, own diagonal corners. Impose that top mark is in both finite triangle masks. Impose one source and one target common mark in all respective masks.
2. For every pair of source arms transported to the target, distinct owners only: a failure of proper transverse crossing entails that both endpoints of one arm are in a common closed half-plane of the other's supporting line (four choices). Collinearity/endpoint contacts are admitted. If the arms properly cross, their accessible true tips must both start outside the opposing support by the [inaccessible-tails lemma](https://github.com/tara-sooo/math/blob/2548806ce4f2277ee269f8ccca0e45162949dfeb/research/regular-polygon-dissection-wild-boundary/round-37/crossing_support_arms_inaccessible_tails.md). Simultaneous inward entry cannot occur for equally handed arms (opposite oriented determinants). We allow a fifth relaxed alternative, both roots weakly outside, only for the opposite-handed case. This is necessary, not an assumption that noncrossing of finite arcs is sufficient.
3. For the inverse unit square sides in the source, choose one of pairs 01,02,12 potentially allowed to cross. For all others retain the four noncrossing choices. For the allowed pair, also admit real crossing branches: the two intersection parameters give the identical source point; each terminal endpoint on an inward tail lies in the other material and so maps by that other's motion into the square. The vertical holders' upper corners are actually exclusive and accessible, so may **not** be the inward terminal. The two lower corners of the bottom holder are both considered separately.
4. At the target images of this crossing, the named square rim points must also be covered by appropriate true partners. Indeed every strictly inward bar tail is inaccessible from its owner, so each relative interior point of that tail is shared on the true square rim (an exclusive rim point on the side would own a half-disk and give access). Take closures to the crossing. On a vertical edge the only possible other label is the bottom owner: the other vertical holder already owns the entire opposite edge, and reaching this edge in its connected true rim trace would force diagonal corners. On the bottom edge, the tail is a connected interval without exclusive bottom points. The left and right holders have disjoint closed bottom traces (otherwise a rim triple), with one of them at its terminal corner and no opposite holder at that corner. Thus a bottom tail going to bottom-left is all held by the left label, and similarly at bottom-right. The finite triangle masks must contain the corresponding extra marks. The proof does not require a quantitative half-disk at a possibly wild shared point.
5. Each ordinary angle is parametrized by t=tan(delta/2), using the rational expressions (1-t^2)/(1+t^2) and 2t/(1+t^2). Directed integer intervals enclose every coefficient throughout the entire input box; the singular headings use exact cosine -1/2 and sine +/-sqrt(3)/2. Source algebraic constants are enclosed with integer-power checks. For a row d+sum a_j x_j<=0 with x_j nonnegative, using each coefficient's lower interval endpoint gives a necessary ordinary rational inequality, even when coefficients of different rows are correlated. All orientation constraints are outer relaxations of the actual physical problem.

## How to verify the certificate

The [complete checker fixed at 0a157042f3fcb5040090352a77e76dd0db241446](https://github.com/tara-sooo/math/blob/0a157042f3fcb5040090352a77e76dd0db241446/research/regular-polygon-dissection-wild-boundary/round-37/check_three_full_sides_dual_arms.py) uses Python, NumPy and scipy.optimize.linprog. Run `python check_three_full_sides_dual_arms.py free-third`. A solver is an **untrusted suggestion generator**, not a proof authority. For every accepted leaf with integer necessary rows Ax<=b it supplies a vector rounded to nonnegative integers y. The program then verifies, by unbounded integer arithmetic,
    sum_k min(0,(y^t A)_k) - y^t b > 0 .
This proves impossibility for the whole variable unit cube. Successful internal returns exhaust every alternative of a required physical disjunction; successful angular branches cover both closed halves. A budget stop or a remaining unresolved angular interval cannot produce a success code.

The fixed code and branch were read back in full and identified by blob 143066fe2d376be9e549ec0960dc87c1bc4c548b. On a fresh execution from the read-back bytes the process exited 0, all 24 combinations finished: 384 examined angular boxes, 228 completely excluded angular leaves, 4411 linear search nodes, maximum angular depth 5, zero unfinished roots. Columns below are sign bits (bit i reverses i), possibly crossing pair index, angular boxes, angular leaves, linear nodes, maximum angular depth, unfinished roots.
```text
0 0 3 3 25 0 0
0 1 3 3 19 0 0
0 2 3 3 19 0 0
1 0 25 14 125 5 0
1 1 25 14 119 5 0
1 2 25 14 121 5 0
2 0 19 11 345 4 0
2 1 19 11 289 4 0
2 2 19 11 289 4 0
3 0 19 11 278 4 0
3 1 19 11 258 4 0
3 2 19 11 252 4 0
4 0 3 3 25 0 0
4 1 3 3 19 0 0
4 2 3 3 19 0 0
5 0 13 8 192 3 0
5 1 13 8 164 3 0
5 2 13 8 165 3 0
6 0 25 14 360 5 0
6 1 25 14 340 5 0
6 2 25 14 324 5 0
7 0 21 12 234 4 0
7 1 21 12 214 4 0
7 2 21 12 216 4 0
```

This is a strict two-parameter band in the three-distinct-full-square-side case, not a proof for all triangle-square poses. The optional general box/all modes are tools for further calculation; the presence of an `all` option is **not evidence of a finished all-angle run**. The zero- and one-crossing geometric controls in [the barycentric note](https://github.com/tara-sooo/math/blob/00a682c23275cec2519b0ceb03e7b4f54b90fe37/research/regular-polygon-dissection-wild-boundary/round-37/barycentric_unit_bars_force_true_crossings.md) explain why ignoring the transported source arms does not solve this family.
