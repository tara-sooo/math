# Two actual adjacent square dominoes: bilateral genuine-arm certificate and two-heading band

This note does **not** exclude all two-edge-chain poses. It gives a closed, all-sign, all-translation band with the **third material's heading unrestricted**, plus a larger control where three headings are bounded. In the terminology of [the full-edge trichotomy](actual_square_rim_dominoes.md), the three-distinct-edge stratum has been completely disposed of [separately](three_distinct_full_square_edge_owners_impossible.md). Here the shared intermediate square corner is A, and B, C, D in cyclic order are exclusive to materials 0,2,1 respectively. Actual material 0 holds the whole AB, material 1 holds the whole DA; A is shared by exactly these two. We consider the ordinary chart for each whole-edge owner: its tip is not an endpoint of its held edge. Each of the three materials can be reflected independently. The upper and lower boundary of every angular interval are retained.

## The angle range and the third slot

Use the existing circumradius-one diamond A=1, B=i, C=-1, D=-i, with original source labels in cyclic order. The two nonapex corners held by 0 are A,B; by Thales the 60-degree cone cannot include either of the two opposite corners. The same argument gives the exact pair D,A for 1. The third tip cannot coincide with any corner: C is exclusive with a true 90-degree sector, and 2 is absent at the other three corners. Its cone counts C and can count neither diagonal opposite pair nor three nonapex vertices. Thus its only codes are 6,9,10 meaning respectively C; B,C; C,D. This is a statement about whole angular masks; 2 need not physically hold B or D (it does not).

For a code counting two corners, measure delta from the outward normal to their square side to the transported true source-tip inward bisector. The old chart parameter is v=sqrt(3) tan(delta/2); the exact angular endpoints have |v|=sqrt(3)(2-sqrt(3)). With native scale 10^7, the outer limits +/-4641018 contain these endpoints. The **full-third-angle theorem** here is the exclusion when the first two parameters both lie in
```
[-4641018,-4630000] / 10000000.
```
The third cone has no angular restriction in any of its three admissible charts, including side or supporting ray contacts and flips. Source tips on an ordinary square edge are not summarily discarded. The code here does not purport to cover a tip at its own true full-edge endpoint; those are a separate specialization.

## Bilateral true rim arms

On the triangle, zero physical opposite contacts leaves just the two endpoint materials on each true side. On the square the actual connected rim trace and the exclusive corners allow exactly 0/2 on BC and 1/2 on DC: the absent third label could reach neither edge through its exclusive endpoints. On AB, the third label is absent (it would have to pass through A or B from C), and the other owner's possible portion starts at A; the corresponding statement holds on DA. Each pair portion is a closed interval on the chosen side, since its connected rim arc omits another corner.

Use the fixed continuous frontier-word interval outer enclosure from the [earlier square verifier](check_one_corner_continuous_frontier_words.cpp). Along a side carrying just two labels i from a and j from b, let U be the latest endpoint of the connected initial portion in the possible i-frontier window, and L the earliest start of the connected terminal portion in the possible j-window. Then L<=U (with outward grid rounding), by closed cover. Before L the true material is **exclusively i**; after U it is exclusively j. An interval is shortened several mesh units before making a positive-purity assertion. For AB and AD the named entire owner also has a mandatory unshortened genuine bar, whether or not pure; the far end A is not treated as accessible. The prefixes at the other end remaining beyond the competing footprint are genuinely exclusive.

A proper transverse crossing of a transported **exclusive open portion of a true host side** with any other transported true frontier arm is impossible. At the preimage of the crossing the exclusive relative-interior point has a neighborhood equal to the one-sided host half-disk; its image contains an open half-disk of one material, which the transverse other closed arm would enter. No assumption on topology of the rest of the seam is made. The existing inward bad-tail criterion also excludes a crossing whose inward end is accessible. All target arms can be rooted at B,D,C, respectively; the source arms at their triangle tips. The checker keeps the correct supporting half-plane in each tag. It does not require that every point on a shared actual rim be accessible.

For the stronger version the actual fractional transport from Round 8 sums near each true exclusive triangle tip to 2/12 of a full disk, near B,C,D to 3/12, and at A the two named weights sum to 3/12. At a relative interior point of a compulsory **exclusive** rim interval the weight of its owner is 6/12. Points of the protected three source tip pockets have weight 12/12. In the ordinary whole-edge chart both 0 and 1 are nonapex finite-mask owners of A. The explicit antipodal-corner bound in [the uniform angular anchor theorem](uniform_angular_anchors_and_two_clear_square_sides.md) therefore clears both infinite cones by more than 1/160 from C, so the chosen corner-2 point at distance 0.002 is strictly inside a true exclusive disk sector and has weight 12/12 for 2. No claim of a positive mass at a nonexclusive frontier point is made. All 3 true triangle/square triple stars remain necessary; the inherited branch, disk and fractional Hall tests keep outward error bounds at every return. These uses do not require that physical closed pieces be measurably disjoint on their common boundaries.

## Reproduction

Use the unchanged header `check_square_closed_apices.cpp` at `077966d721500b96a007e735a8cf4e0d8cefdcfc`. The basic arm program is [f6e10d61](https://github.com/tara-sooo/math/blob/f6e10d613a9f24a1d62a7089fe64345eba66ad2b/research/regular-polygon-dissection-wild-boundary/round-37/check_two_adjacent_domino_bilateral_arms.cpp), the strengthened mass and triple-star program [c98a8563](https://github.com/tara-sooo/math/blob/c98a85633bc8a3e3053b906f38a21e7870bea771/research/regular-polygon-dissection-wild-boundary/round-37/check_two_adjacent_domino_corner_mass.cpp). Compile each with `g++ -O2 -std=c++17`. The mass version, sign 0..7 and third code 6/9/10, gives the following **24 disjoint label/sign keys**. Last six numbers: visited, interval-contracted, one-label rejections, other rigorous exclusions, unresolved, maximum depth.

```text
0 6 -4641018 -4630000 42 0 219803 18747 0 91155 0 32
0 9 -4641018 -4630000 42 0 15611 1494 0 6312 0 32
0 10 -4641018 -4630000 42 0 34585 3237 0 14056 0 32
1 6 -4641018 -4630000 42 0 407955 18149 20 185809 0 34
1 9 -4641018 -4630000 42 0 175637 11045 0 76774 0 36
1 10 -4641018 -4630000 42 0 76141 6015 0 32056 0 30
2 6 -4641018 -4630000 42 0 16817 1243 0 7166 0 21
2 9 -4641018 -4630000 42 0 843 207 0 215 0 19
2 10 -4641018 -4630000 42 0 5165 767 0 1816 0 20
3 6 -4641018 -4630000 42 0 223217 8212 0 103397 0 32
3 9 -4641018 -4630000 42 0 3833 703 0 1214 0 31
3 10 -4641018 -4630000 42 0 80747 4334 0 36040 0 32
4 6 -4641018 -4630000 42 0 302901 26567 0 124884 0 32
4 9 -4641018 -4630000 42 0 2255 561 0 567 0 23
4 10 -4641018 -4630000 42 0 230309 31992 0 83163 0 32
5 6 -4641018 -4630000 42 0 286975 13704 13 129771 0 33
5 9 -4641018 -4630000 42 0 15359 1631 0 6049 0 35
5 10 -4641018 -4630000 42 0 64047 5287 1 26736 0 29
6 6 -4641018 -4630000 42 0 17993 1399 0 7598 0 21
6 9 -4641018 -4630000 42 0 739 188 0 182 0 19
6 10 -4641018 -4630000 42 0 5681 876 0 1965 0 20
7 6 -4641018 -4630000 42 0 187239 7237 0 86383 0 32
7 9 -4641018 -4630000 42 0 12489 1379 0 4866 0 32
7 10 -4641018 -4630000 42 0 31919 2220 0 13740 0 32
```

Totals **2,418,260 nodes; 167,194 interval contractions; 34 one-label rejections; 1,041,914 other terminal rejections; unresolved 0; max 36**. For example `./mass 7 6 -4641018 -4630000 42 0`. All three angular valuations for the third label, whatever its near-boundary apex, are accounted for.

Another regression with the basic verifier only allows all three angles to range in the **wider** interval [-4641018,-4530000]/10^7, and the third cone in the B,C two-corner chart 9. It excludes all eight signs/apex positions:
```text
0 9 -4641018 -4530000 34 111018 15753 784 0 7093 0 24
1 9 -4641018 -4530000 34 111018 88189 2730 0 41365 0 33
2 9 -4641018 -4530000 34 111018 699 65 0 285 0 23
3 9 -4641018 -4530000 34 111018 3377 296 0 1393 0 24
4 9 -4641018 -4530000 34 111018 983 72 0 420 0 16
5 9 -4641018 -4530000 34 111018 8277 437 0 3702 0 28
6 9 -4641018 -4530000 34 111018 253 12 0 115 0 13
7 9 -4641018 -4530000 34 111018 21469 1579 0 9156 0 24
```
Total 139,000 nodes, 5,975 interval contractions, 63,529 other rejections, zero unresolved, max depth 33. This is not substituted for the unrestricted third angle in the preceding theorem.

Neither this band nor control proves the entire adjacent two-domino case. No claim about the whole one-exclusive-edge alternative or the general both-at-least-four sides case follows.
