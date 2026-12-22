# Two tangent rim roots, with third motion free: verified directed-edge regions

All seven unordered relations are now excluded. This is the verification ledger for the [proof/algorithm](two_tangencies_on_one_square_side.md) and the fixed [integer checker](check_two_tangent_square_apexes.js) `5041674668811df134d17ab0622abb15667962b8`. The last relation uses a separate stronger verifier after selecting the winning tangent. Together the regions include ordinary rim points, coincident ordinary positions when geometry permits them, and square-corner endpoint degeneracies. Each row covers all four rotation charts, all eight determinant triples and the entire continuous 5-dimensional box for that normalized directed-edge relation. The third apex can be anywhere in the **closed** square. The arguments use actual spatially connected open cores and do not amount to an unrestricted fractional-matching theorem.

Normalize the first tip to the bottom side with tangent pointing right. The second side index e=0,1,2,3 means bottom,right,top,left; d=0 means counterclockwise around the square and d=1 the reverse. The inputs/interval proof for arbitrary e,d are exactly the shared checker. The case-specific same-edge prefix overlap test is made only for e=0; there is no extension of that test to different supporting lines.

| e,d | Relative tangencies | Completed roots | Nodes | Max depth | Unresolved |
|---|---|---:|---:|---:|---:|
| 0,0 | same side, same direction | 32 | 97,376 | 36 | 0 |
| 0,1 | same side, opposite directions | 32 | 1,288,016 | 34 | 0 |
| 1,1 | adjacent sides, both pointing towards their common corner | 32 | 2,458,892 | 41 | 0 |
| 2,1 | opposite sides with parallel arrows pointing in the same physical direction | 32 | 1,321,684 | 36 | 0 |
| 1,0 | adjacent head-to-tail (also 3,0 by swapping labels) | 32 | 6,252,580 | 45 | 0 |
| 3,1 | adjacent sides, both pointing away from their common corner | 32 (all directly replayed) | 6,676,416 | 41 | 0 |
| 2,0 | opposite sides with opposite physical arrows; winning-tangent normalization | 32 | 1,570,044 | 34 | 0 |

All 32 roots of each row were directly replayed: successful exit, zero depth-limit leaves and empty DFS stacks at every root. For the first six rows run `node check_two_tangent_square_apexes.js e d` with the two indicated integers. The last row instead runs `node check_opposite_tangent_rear_corner.js` with no arguments. Both fixed programs have no external dependencies. The full cut-code vectors (in the same order as the program) are:
```
0 0  [48672,6530,12824,17300,478,6252,219,1571,1309,2221]
0 1  [643992,50650,229036,100262,3007,61167,17864,27885,34434,119719]
1 1  [1229430,224315,115430,296316,2044,205898,14620,41976,159289,169574]
2 1  [660826,106775,138734,121405,2110,6987,5128,35819,70807,173093]
1 0  [3126274,477951,208414,755760,4363,168861,161955,97572,399450,851980]
3 1  [3338192,323068,449770,895965,6369,21769,129548,93762,406911,1011062]
2 0  [785006,26700,130829,284518,0,0,20922,60214,103129,158726]
```

The seven possible *unordered* relations identify (1,0) with (3,0) by exchanging the two tangent tips and applying a square symmetry. Indeed these are the two orders of a head-to-tail pair on adjacent sides, whereas (1,1) and (3,1) are the inward- and outward-pointing pairs respectively. Exchanging the two distinguished source vertices is permitted by a triangle symmetry; the signs and third rotation are unrestricted. The opposite-side/opposite-arrow case is settled below by the dedicated winning-chart contraction; the other six types do not require that reduction.


## Exact reflection for the outward-adjacent row

For (3,1), y₀=(a,0) points right and y₁=(0,1−b) points up. Exchange the two source labels by the triangle reflection ψ:(x,y)↦(L−x,y) and apply to the target the reflection τ:(x,y)↦(y,x). These maps return the first two directed roles to the same normalized class, with (a,b) replaced by (1−b,1−a); the first two determinant signs interchange, and the third is unchanged. Although all four quarters were subsequently directly replayed, the first half also independently suffices. To check the **third angle chart** exactly, use complex coordinates and write C for standard conjugation. The derivatives of ψ and τ are −C and iC; the third linear map before conjugacy is R C^t, R=exp(iθ), t=0 or 1. After the two reflections it is
```
       (i C) R C^t (−C) = −i conj(R) C^t .
```
Therefore (q,u) is carried to (3−q,−u) in the four rational quarter charts. The full square of allowed third apexes is invariant. Thus all 8 determinant roots of q=0 cover q=3 as well, and the 8 roots of q=1 cover q=2. The direct checker outputs for the two completed sectors, with no open root or stack, were:
```
sector 3 1 0 8 2458258 41 0
sector 3 1 1 16 3331478 41 0
```
This proves the entire outward-adjacent relation; the symmetry is invoked *after* checking all roots in each representative sector, not to justify terminating an individual DFS early. For independent analytic necessary conditions on the two opposite arrows and the adjacent outward arrows see [directed rim order and compulsory polygons](two_tangent_rim_order_and_contact.md).


## Opposite sides with opposite arrows: all closed endpoint cases

Normalize the first exterior tangent at ((a,0)) rightwards and the second at ((1-b,1)) leftwards, without restricting the third apex. The [winning-bar and rear-corner reduction](two_tangent_rim_order_and_contact.md), fixed `ee95282cc47119235be1209fdd125c58efb18218`, §§4–10, proves that, after possibly exchanging the first two labels and applying a half-turn of the square, the east-edge winner can be labelled 0. Both the original source-side switch and a particular west-side segment of the third true material are then required. Ordinary double-rim configurations use §§4–8; §9 proves the weaker **closed east bar plus exclusive forward corner** sufficient at a true-corner endpoint. It does not impose an exclusive far endpoint in that case. Both determinant signs of each of the three motions are unrestricted after this symmetry reduction.

The shared-cloud run used the [fixed rear-corner checker](check_opposite_tangent_rear_corner.js) `e46ddade4766d793d8629574e47c12ec9ce5aaf1` (blob `b96773d87effa10866772eaa21e3f0a84d248b5b`). Each quarter independently enumerated all eight sign triples using the fixed entry point. The resulting quarter totals (roots, nodes, maximum depth, unresolved-plus-remaining-stack) were:
```
q=0 [8,313408,31,0]
q=1 [8,359350,31,0]
q=2 [8,297882,34,0]
q=3 [8,599404,33,0]
all [32,1570044,34,0]
```
All four processes exited 0. The cut-count vector appears above. This is not an extrapolation from the previous 23-root prefix or a claim about the old uncontracted (2,0) program reaching its own limit. The six old rows used 18,094,964 nodes; the seven displayed runs together used 19,665,008 nodes on 224 continuous root boxes.

**Consequence.** No two transported triangular tips can be tangent on the true square rim in any actual three-core witness. Since an individual nontangent landing has already been [excluded](triangle_square_no_nontangent_rim_apex.md), at most **one** of the three transported triangle tips can lie on the square rim, and that possible one must be tangent. At least two tips are therefore in the open square. This does not exclude exactly one tangent or the entire all-interior case, give a uniform distance from the rim, establish a fractional-allocation impossibility, or prove the full four-component lower bound.


## Redundant direct replay of (2,0) without the new rear-corner construction

As a separate check of the **mathematical route**, the common [six-row checker](check_two_tangent_square_apexes.js) at `5041674668811df134d17ab0622abb15667962b8` also finishes this seventh case, without its later special contractions or the east-winner/third-rear-corner results. Use `trun([2,0,q,s0,s1,1],48,5000000)` for each of the four quarters and four choices of the first two signs. This is 16 root boxes. The other 16 are equivalent without any assumption on the materials: exchange the first two source tips by reflection in the perpendicular bisector of their common source side and apply the square half-turn, permuting the two material names. The normalized pair of arrows is unchanged. Since the source reflection has linear part `-conjugation` in this horizontal-base convention and the target has linear part `-I`, the rotation factor of the third map is unchanged while its determinant switches. The third landing is simply the square half-turn of its earlier position; the two other determinants are exchanged and negated. Thus this involution preserves each free quarter but pairs the two values of the last sign even at closed endpoints.

Actual quarter counts for that positive last sign (four roots each) were:
```
q=0 [4,2912390,42,0]
q=1 [4,2025522,41,0]
q=2 [4,1956280,41,0]
q=3 [4,2486310,37,0]
all  [16,9380502,42,0]
cuts [4690243,462473,757470,1125070,5378,34205,101271,253790,691994,1258608]
```
The four runs terminated with exit 0; none reached a depth or node cutoff with a live box. The earlier 1,570,044-node full-determinant replay with the new geometric reduction remains substantially cheaper and was independently repeated by the project auditor. The 9,380,502-node computation here is a second route from the older hypotheses, not an assertion that a second researcher independently ran all four of these extra processes.
