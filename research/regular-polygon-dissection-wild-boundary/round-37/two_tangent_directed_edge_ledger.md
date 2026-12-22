# Two tangent rim roots, with third motion free: verified directed-edge regions

This is a resumable work ledger for the [proof/algorithm](two_tangencies_on_one_square_side.md) and the fixed [integer checker](check_two_tangent_square_apexes.js) `5041674668811df134d17ab0622abb15667962b8`. It gives true mathematical exclusions of the completed regions, not a claim for a region not recorded below. Each row covers all four rotation charts, all eight determinant triples and the entire continuous 5-dimensional box for that normalized directed-edge relation. The third apex can be anywhere in the **closed** square. The arguments use actual spatially connected open cores and do not amount to an unrestricted fractional-matching theorem.

Normalize the first tip to the bottom side with tangent pointing right. The second side index e=0,1,2,3 means bottom,right,top,left; d=0 means counterclockwise around the square and d=1 the reverse. The inputs/interval proof for arbitrary e,d are exactly the shared checker. The case-specific same-edge prefix overlap test is made only for e=0; there is no extension of that test to different supporting lines.

| e,d | Relative tangencies | Completed roots | Nodes | Max depth | Unresolved |
|---|---|---:|---:|---:|---:|
| 0,0 | same side, same direction | 32 | 97,376 | 36 | 0 |
| 0,1 | same side, opposite directions | 32 | 1,288,016 | 34 | 0 |
| 1,1 | adjacent sides, both pointing towards their common corner | 32 | 2,458,892 | 41 | 0 |
| 2,1 | opposite sides with parallel arrows pointing in the same physical direction | 32 | 1,321,684 | 36 | 0 |

Every listed run exited successfully with no depth-limit leaf and empty DFS stacks on all 32 roots. To replay a row, run `node check_two_tangent_square_apexes.js e d` with its two integers, no external dependencies. The full cut-code vectors (in the same order as the program) are:
```
0 0  [48672,6530,12824,17300,478,6252,219,1571,1309,2221]
0 1  [643992,50650,229036,100262,3007,61167,17864,27885,34434,119719]
1 1  [1229430,224315,115430,296316,2044,205898,14620,41976,159289,169574]
2 1  [660826,106775,138734,121405,2110,6987,5128,35819,70807,173093]
```

The seven possible *unordered* relations identify (1,0) with (3,0) by exchanging the two tangent tips and applying a square symmetry. Indeed these are the two orders of a head-to-tail pair on adjacent sides, whereas (1,1) and (3,1) are the inward- and outward-pointing pairs respectively. Exchanging the two distinguished source vertices is permitted by a triangle symmetry; the signs and third rotation are unrestricted. At this checkpoint the remaining unordered relations are (1,0)≃(3,0), (2,0), and (3,1). No run for these is being declared complete from a prefix or depth limit.
