# A signed tube identity for three material frontiers, with arbitrary positive-area walls

Let S and T be the two closed convex polygonal hosts of equal area, furnished with the same three regular closed materials carried individually by Euclidean isometries. Within each tag their nonempty open interiors are disjoint, their closures cover the host, and each material is the closure of its interior. No modulus, boundary area, rectifiability, or restriction on the isometries is assumed. In fact the proof does not require the open interiors to be connected. Write F_i for each entire material frontier, F for their union, K for the genuine triple intersection, p(H) for true perimeter and l_sh(H) for the arclength of the true polygonal rim with two or three closed owners. We show
```
    C_H(r) = intersection_i {x in the whole plane : dist(x,F_i) <= r},
    lim_(r down to 0) (|C_S(r)| - |C_T(r)|)/(2r) = l_sh(T) - l_sh(S).
```
Consequently the actual triple contacts have the same planar area, including when some boundaries have positive area. The expression C_H(r) is **not** asserted to equal the r-neighborhood of K. Both tags may have a large common-frontier tube, even when their *difference* has a first-order asymptotic.

## Exact finite-radius identity

For compact X put X[r]={x:dist(x,X)<=r}. Every true rim point belongs to F: it is in a closed owner, and no ambient interior point of that owner can be on the host rim. If x is an interior point of an open material U_i, then its distance to F equals its distance to F_i, since the other closed materials are disjoint from U_i. The latter disjointness follows by regular closedness and disjoint interiors. If x is outside H then dist(x,F)=dist(x,H), since any nearest host point is on the true rim. The inner open sets in the following expression are therefore exactly the holes in the union tube inside the offset host:
```
       |F[r]| = |H[r]| - sum_i |{x in U_i : dist(x,F_i)>r}|.
```
The three subtracted terms match individually between the tags. Convex polygon offsets have area |H|+p(H)r+pi r^2 (the side rectangles and exterior vertex sectors), so for every r>0, with delta meaning source minus target,
```
       delta |F[r]| = delta p * r.
```
The three |F_i[r]| also match individually. Put E_H(r)={x lying in exactly one F_i[r]}. Counting at multiplicity 0,1,2,3 gives
```
       sum_i |F_i[r]| = 2|F[r]| + |C_H(r)| - |E_H(r)|,
       delta |C(r)| = delta |E(r)| - 2 r delta p.             (1)
```
This is an exact identity, not just a comparison of liminfs.

## Exclusive true rim supplies the single tubes

If x belongs to E_H(r), fix a point z of F nearest x. An interior-host frontier point cannot have only one closed owner: if the other owners missed it, a relative neighborhood in the open host would be wholly in that owner, so it would not be a frontier point. Its two owners are both frontier owners. Consequently z is on the true rim; indeed z must be an exclusive rim point. In particular E_H(r) lies in the ordinary whole (two-sided) r-neighborhood of the true rim.

In the strip orthogonal to the relative interior of a true side, use coordinates (q,u) with q arclength on the side and signed normal offset ru, -1<=u<=1. For every fixed q with at least two owners, both corresponding tubes contain q+ru*n, all r>0. For each exclusive rim q the other two compact frontiers miss q by a fixed positive distance (depending on q); hence this whole short normal fiber is singly covered for sufficiently small r. The union of the side strips counts the true rim tube up to area O(r^2): vertex caps and overlaps of strips of nonparallel incident sides give this error; disjoint nonincident sides have positive separation. Dominated convergence in the finitely many scaled strips proves
```
        |E_H(r)|/(2r) -> p(H)-l_sh(H).
```
Insert this in (1) to give the formula. The closed C_H(r) decrease to K as r decreases to zero, inside bounded area; continuity from above and (1) also give |K_S|=|K_T|.

## What this detects, and what it does not

A common straight segment of length d in K_H gives |C_H(r)|>=2rd+pi r^2. More generally a compact connected subcontinuum of diameter d gives the same lower bound: choose two diameter endpoints, project onto their line, and slice the r-neighborhood perpendicular to the line. Every intervening coordinate has an interval of slice length at least 2r by connectedness; the two outer endpoint semicircles supply pi r^2. Thus small common-frontier tubes on the opposite placement, or a genuine bound for them, constrain actual connected contact diameter on the first. In particular if |C_S(r)|=o(r), then every connected subset of K_T has diameter at most l_sh(S)-l_sh(T). This does not assume any piece boundary has finite length.

An isolated true common point does **not** by itself give an O(r^2) upper bound: separate frontiers can come within r of one another outside the r-ball about the point. The condition must be checked on C_H(r), not just on K_H[r]. No global exclusion of triangle–square or of the other regular pairs is claimed.

Mathematical derivation and independent audit of the formula, 23 December 2026. See the separate local rectifiable/singleton application when available.