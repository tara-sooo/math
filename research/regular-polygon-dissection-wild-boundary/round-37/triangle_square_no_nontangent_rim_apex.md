# Individual nontangent square-rim tips: normalized eight-parameter certificate

**Theorem.** In any actual three-core triangle–square witness every triangle tip landing on the square rim has a triangle side tangent along a square side. Equivalently, there is no nontangent rim landing whatsoever. This is about **one** triangle tip landing nontangentially; the other two images may be in the open square. It is not confined to all three landing on the rim. The proof uses actual connected open cores and their true frontier points; it is not a claim about arbitrary fractional allocations.

## The normalized domain

Use the [one-apex/opposite-mask theorem](at_most_one_nontangent_rim_apex.md) and the [two protected boundary chains](protected_opposite_chains_and_frontier_pruning.md). The nontangent tip p is on a horizontal side, meets both other closed cores, and is the only nontangent rim apex. There are no square-corner landings. A symmetry makes p=(h,0), the other two closed cores R,L contain respectively the entire right and left edges, and both R,L contain p. A horizontal reflection swaps left and right assignments without switching p off bottom; central inversion interchanges top and bottom and the two assignments. Thus we can simultaneously arrange the R apex near the bottom, the L apex near the top, and p on the bottom. The apices are
```
 y_R=(x,a),    y_L=(1−z,1−b),    y_I=(h,0).
```
Assign them to source vertices V₀=(0,0), V₁=(L_s,0), V₂=(L_s/2,H), L_s=2/3^(1/4), H=3^(1/4). All eight isometry determinant triples are retained, including reflections. Write Delta=1−x−z. The quantitative theorem gives
```
 Delta ≥ 1/√3,     a,b<1/6,
 √(a(1−a))+√(b(1−b)) ≤ (√3 Delta−1)/2.
```
It is enough to allow x,z in [0,7/16], a,b in [0,11/64]. Neither of the two other apexes is required to be on a square edge.

Set d_R equal to the angle from the lower extreme ray of the R cone to the positive horizontal in an inverted-upward convention: its extreme directions are −d_R and 60 degrees−d_R. Put t=tan(d_R/2). For L, rotate the entire picture by 180 degrees about the square center and use the same construction, writing v=tan(d_L/2). The physical bisectors are 30°−2 atan(t) and 210°−2 atan(v), respectively. A tip handling the right vertical side has these signs because the directions to its two ends straddle the horizontal. The ray to the far upper corner has slope at least (1−a)/(1−x)≥5/6, so tan(60°−d_R)≥5/6. At t=3/16 the tangent of 2 atan(t) is 96/247, and (247√3−96)/(247+96√3)<5/6 (equivalently 1002√3<1811). Thus 0≤t,v≤3/16 is a valid enlargement. The bottom p is in the L mask, so h≤1−(1−b)/√3≤1−5/(6√3)<9/16. The single remaining angular parameter w=tan((angle of the I bisector−90°)/2) lies in [−5/8,5/8], enlarging [−1/√3,1/√3]. The 8 real parameters in each sign root are ordered (x,a,t,z,b,v,h,w).

## A rigorous interval contractor

The executable is [check_nontangent_square_rim_apex.js](check_nontangent_square_rim_apex.js), fixed `a80cfd90e809a146586ed2929e9594cdca6bfcfc`. Its contractor makes necessary interval substitutions; none approximates a correlated pose by a single chosen pose. For d=2 atan(t) put Dn(t)=cot d and Up(t)=cot(60°−d). Dn is decreasing, Up increasing. Looking at the overlap of the R/L cone traces on each horizontal edge gives
```
   a Dn(t) + (1−b) Up(v) ≤ Delta,
   (1−a) Up(t) + b Dn(v) ≤ Delta.
```
Bottom membership of p in both masks requires
```
          x+a Dn(t) ≤ h ≤ 1−z−(1−b) Up(v).
```
At t=0 the distant bottom cannot be met if a>0; if a=0 its required horizontal progress is 0. The implementation uses a finite lower bound as a sentinel for the infinite cotangent at an upper interval endpoint equal to zero; this only weakens the inequalities. The same convention is used for v.

Take an enclosing box. Replace every nonnegative term on the left by its available lower bound and every right-side allowance by its upper bound. Isolate any individual variable in these inequalities to raise its lower endpoint or lower its upper endpoint. The code's successive cap/floorcap operations perform precisely these substitutions. For example,
```
 a ≤ (Delta_max−(1−b_max) Up(v_min))/Dn(t_max),
 a ≥ 1−(Delta_max−b_min Dn(v_max))/Up(t_min).
```
The bound on the sum of the two square roots above also applies with a,b at their lower endpoints for the purpose of contradiction, because depths never exceed 1/2. For d<1/6, sqrt(d(1−d))≥sqrt(5)d>2.23d; this supplies the inexpensive cap on the other depth. In the padded starting domains the a priori theorem d<1/6 still applies to every actual feasible point.

Lastly the far corner of the R pair lies below the base of its finite triangle:
```
       (1−x)cos β + (1−a)sin β ≤ H,   β=30°−2atan(t).
```
For the enlarged coordinate box and angles 0≤β≤30°, its left side increases with β: (1−a)/(1−x)≥1−11/64>tan30°. Thus testing the box's *least* β gives a lower bound even with the two coefficients kept correlated. Bound each resulting trigonometric coefficient below before solving for a lower x or lower a. The L formula is identical after central inversion. These are necessary conditions, not an assumption that the masks themselves have disjoint interiors.

## Closed-owner and real-frontier tests

All tested configurations would have the following actual inclusions (brackets denote closed segments). The R/L source vertices remain exclusive; the third source vertex too. Every source true side is covered by its two endpoint labels, by [the physical source arm theorem](triangle_square_physical_source_arms.md). In the square the right and left full edges are in R and L, [p,(1,0)] is in R and [(0,0),p] is in L. The entire top and bottom edges are covered by these two closed labels. At the moving p both are required, not just one.

The code confirms that a box violating one of these conditions can be discarded in three different ways.

* Strict finite host-miss/positive-forcing contradictions in ordinary interior probes are as in [the double corner proof](triangle_square_double_corner_exclusion.md).
* The positive-forcing test is also allowed at prescribed closed material points on the true sides: the induction in [the closed test](protected_opposite_chains_and_frontier_pruning.md) rules out an actual closed label, not just its density. The opposing site used to force a rival to be open is tested strictly **inside** its host.
* Every owner required at a true boundary site must be a frontier owner. At its transported frontier point in the strict host interior, at least one other actual frontier owner must occur. If both possible next nonbacktracking edges have been excluded, the original candidate frontier is excluded. Geometric uncertainty that permits landing on the true rim stops this particular exclusion. The code's recursion is only a sufficient finite refutation: it never assumes infinite recurrence from a surviving finite path, nor a uniform depth bound for mathematical existence of witnesses.

At a fixed bottom probe the right owner is compulsory on all box poses only when the probe is ≥h_max (and the left owner similarly for probe ≤h_min). Both owners are separately checked at the *variable* p with its position uncertainty. The moving source vertex probes are fixed in the chosen source frame up to the explicitly bounded vertex rounding below.

## Integer and interval details

D=2²⁰. All box endpoints are fixed-point integers. H·D, L_s·D and √3·D are replaced by exact integer floors using BigInt roots; write P=floor(√3D). For T=the integer coordinate of t, Z=D²−T², B=2TD, common univariate lower bounds in fixed-point units are
```
 Dn_lb = floor(D Z/B),  Up_lb = floor(D (D Z + (P+1)B)/((P+1)Z−D B)).
```
For the second expression substituting an upper bound (P+1)/D for √3 lowers (1+√3 tan d)/(√3−tan d). Denominators there are strictly positive. BigInt computes these quotients exactly. Integer square roots of a(D−a) are rounded down. When a projected coordinate bound is installed, it is widened outwards by at least one fixed-point unit *in addition* to outward floor/ceil. If a cotangent product is enormous, its nonnegative left side already exceeds D² by a wide margin; otherwise near a decision the sums/products are below 2⁵³ and exact in Number. Signed comparisons of the contraction that can be close to zero are integer or dyadic or have this explicit padding. The rational 2.23 used as a strict lower approximation to √5 has a gap far exceeding its floating representation error.

For completeness, the only angle constants used in the two composed nominal R/L rotation matrices are multiples of **0 or 60 degrees** (the chosen phase minus the signed source bisector, before −2 atan), not arbitrary angles. The base 60-degree rotation has one exact entry 1/2 and the sine coefficient in error ≤1/D. The rational chart sine/cosine has operator error <√2/D before composition. Final coordinate floors add <√2/D. Thus each R/L nominal matrix is at operator distance <4/D from its exact central orthogonal matrix. The I frame has no such base composition beyond multiples of 90 degrees. Transpose has the same bound. Rewriting the maps with precomputed affine intercepts and floors changes no exact central isometry. For a legal input, independent pose variation is ≤D_x+D_y+4D_t in fixed-point units, using 2-Lipschitz phase, true anchor distance ≤max(L_s,√2)<2, and the two coordinate halfwidths. For inverse maps separate changes in position and in rotation. Each true vertex and its stored coordinates differ in Euclidean norm by <2 fixed-point units.

The longest tested frontier walk uses eight maps. Starting at norm <2D, each nominal step contributes less than 3.1D to the norm (the two anchors have norm sum ≤L_s+√2<3). Thus inputs displaced from nominal anchors are <26D up to and including the eighth operation, and coordinate magnitudes at its output <27D. For the signed-distance triangle test the floor error is <18 units on that range. One affine update at the nominal input versus its exact central isometry has arithmetic error <4·26+6; add the final test allowance <18. The previous uncertainty is carried using the **exact central isometry** at unit Lipschitz constant before varying the pose at the true legal input. The recursive update adds E_i+64, namely variation plus ≥144, which exceeds these errors. At first-step probes and the direct two-compulsory check the smaller E_i=variation+80 suffices: input and anchors are within 2D and displacements within 4D, and the two-step test has E_i+E_j+32. All normalized coordinate products are smaller than 100D²<2⁵³. False positives are not permitted by a surviving interval uncertainty.

The input depth and visit cutoffs are safeguards, not mathematical axioms: a root is certified only when the stack is empty with no depth-limit exceptions.

## Completed exhaustions

Each line in the following table covers the full eight-dimensional continuous domain, not one pose. Run `node check_nontangent_square_rim_apex.js` for all roots, or pass `1` and `-1` for the two halves. All eight checks ended with both zero unresolved depth-limit leaves and an empty DFS stack; every per-root cutoff of 18 million visits was respected.

| determinant signs (R,L,I) | tested boxes | maximum depth |
|---|---:|---:|
| +++ | 1,821,559 | 32 |
| ++- | 3,504,449 | 37 |
| +-+ | 268,743 | 28 |
| +-- | 259,099 | 28 |
| -++ | 359,185 | 30 |
| -+- | 329,285 | 28 |
| --+ | 242,653 | 27 |
| --- | 439,307 | 30 |

The 7,224,280 boxes divide by code as `[3612136,27125,1276740,1438633,1126,0,94435,319718,164636,289731]`. There are 3,612,136 internal splits and 3,612,144 terminal certificates. Maximum depth 37 is below the safety cutoff 49. This proves the individual-rim-tip theorem. In particular, combined with [the all-rim exclusion](triangle_square_all_three_rim_apexes.md), the remaining 3–4 configurations have zero, one, or two rim apexes, and any such apex is tangent. General tangent and all-interior configurations are not ruled out by this manuscript, and it does not settle the complete triangle–square or all-pairs problem.
