# 第48報　A bounded four-edge fan band and the cost of an intact convex fan

This is **not** a square dissection or an upper bound. For n=16k the n-gon can be cut into J=n/4 convex heptagons and one fixed central square; the former can be placed as a single bounded polygonal ribbon. But the heptagons cannot remain intact in a square dissection with just O(1) subdivisions of the central square.

## 1. Strict source and band assembly

Let H have circumradius 1, u=π/n, J=n/4, s=sin(4u), c=cos(4u). Put D=[−1/2,1/2]² centered at the same origin. The circumradius of D is 1/√2<cos u, so D is strictly inside H. Choose an outer vertex ray at a diagonal of D, and θ_j=π/4+8ju for j=0,…,J. Consecutive rays encounter four complete outer edges. All D-corner rays occur since 4 divides J. The ray θ_j hits ∂D at radius r_j=(1/2)/max(|cos θ_j|,|sin θ_j|), with 1/2≤r_j≤1/√2 and r_J=r_0.

Let T_j be H clipped to the jth closed fan sector and then to the exterior closed half-plane of the unique side of D between the two ray hits. All these intersections are convex. Along this angular interval the boundary of D is on that one line; the T_j and D have interior-disjoint closed union H. The sides of T_j are four full H edges; two nonzero radial edges, since D is strictly inside; and the positive-length chord in one D side. In particular the D edge is never radial (a D-side line does not contain the origin), adjacent H edges turn strictly, and a true radial line through an H vertex is not its incident polygon-edge line. Thus every T_j is a convex heptagon with seven strict vertices, including at rays through D corners.

Use a rigid frame for each T_j in which its outer endpoints are (−s,0),(s,0), the parent center is (0,−c), and the cap lies above y=0. (A reflection is allowed to identify the cyclic angular order with left-to-right order.) Its inner endpoints are (−r_j s,−(1−r_j)c),(r_{j+1}s,−(1−r_{j+1})c). Its four-edge outer arc is the same for all j, going up two edges then down two; it stays inside |x|≤s and 0≤y≤1−c. The whole heptagon is contained in |x|≤s and −c/2≤y≤1−c by convexity.

Send (x,y) in these local frames to (X_j+x,Y_j+(-1)^j y), starting (X_0,Y_0)=(0,0) and iterating
```
X_{j+1}−X_j=(1+r_{j+1})s,
Y_{j+1}−Y_j=−(−1)^j(1−r_{j+1})c.
```
The adjacent outer/inner endpoints meet in reverse order. Opposite-side placement is necessary, not a consequence of shared endpoints alone. Before the parity reflection assume j is even (otherwise apply a common reflection). The common right-hand edge of T_j is on the line through (r s,−(1−r)c) and (s,0), slope c/s; its supporting half-plane for T_j is the one containing its left outer endpoint (−s,0). For the mapped successor its right outer endpoint is ((2+r)s,−(1−r)c) relative to (X_j,Y_j), strictly across this line. Convexity then gives the common radial segment as exactly their intersection. Nonconsecutive heptagons are disjoint even on the boundary: X_{j+2}−X_j≥3s>2s and each is inside its translated |x|≤s. The union is a simple Jordan polygon by induction gluing two polygonal disks along just one full boundary edge. No wraparound gluing of T_{J-1} back to T_0 is made.

Bounds independent of n: horizontal span ≤2s+(J−1)(1+1/√2)s, bounded since Js≤π. The r_j sequence is monotone on each of the eight 45-degree angular subintervals, of total variation ≤8(1/√2−1/2) (the same inequality holds for the sampled sequence by variation of the continuous radial function). Absolute two-step changes of Y at even j are c|r_{j+1}−r_{j+2}|. Thus |Y_even|≤8c(1/√2−1/2), |Y_odd|≤8c(1/√2−1/2)+c/2. Together with the heptagon height enclosure this bounds the global height uniformly. There is no square fit asserted.

## 2. Corner excess and an exact obstruction

For a simple Jordan polygon P let v(P) be its number of strictly convex vertices minus its number of strictly reflex vertices, ignoring collinear subdivisions. This quantity is isometry invariant, including under reflections. If a convex h-gon is dissected into m simple Jordan polygons (arbitrary many finite sides, edge bends and T-junctions permitted), then
```
h+2(m−1) ≤ sum_P v(P) ≤ h+6(m−1).
```
For details, form the planar graph of the union of piece boundaries, splitting at all endpoints/intersections and changes of direction, including all parent corners. Each bounded face is the interior of one piece since the pieces are Jordan and cover the convex parent. The union is connected: each closed piece meets the rest of the connected parent through its boundary unless it is the only piece; the intersection graph of finitely many closed pieces covering a connected set is connected, and their individual Jordan boundaries are connected, with any intersection of two distinct pieces lying on both boundaries. There are m+1 faces, hence sum_v(deg(v)−2)=2m−2 by Euler. No valence-one vertices are possible (every graph edge lies on at least one closed simple polygonal boundary). At interior valence 2 the net v contribution is zero. At interior d≥3 let f,r count straight and reflex sectors: f+r≤1, r≤1. Its v contribution d−f−2r is between d−2 and 3(d−2). At an ordinary boundary point with d≥3 there are d−1 convex face corners, giving d−1 within the same two bounds; at d=2 a flat boundary has none. At a true convex parent vertex there are d−1 convex corners; subtracting its baseline 1 leaves d−2. Sum these bounds over vertices.

Now keep each T_j unchanged and dissect D into q simple polygon pieces. The total corner excess is at least 7J+4+2(q−1). A square tiled by the same J+q pieces would have total at most 4+6(J+q−1). Accordingly **q≥1+J/4=1+n/16**. This is an obstruction to using the given intact fan cells with bounded-cost central material: not a bound for the unrestricted problem. It holds regardless of how the pieces are actually positioned in the square. Recutting or redesigning a linear number of the original fan cells, or choosing a genuinely different nonconvex center, is not excluded.

More generally, for an H_n/square dissection into m pieces, let A=sum v(P)−[n+2(m−1)] and B=4+6(m−1)−sum v(P). Then A+B=4m−n exactly. At an interior branch of the source, A gets 2−f−2r; ordinary boundary branches add 1, true parent corners nothing. In the target, B gets 2d−6+f+2r at an interior branch, 2d−5 at an ordinary boundary branch, and 2(d−2) at a true parent vertex. So a construction with m=n/4+O(1) has only O(1) source interior branches without a reflex angle, and only O(1) target interior branches other than all-convex valence three; boundary roots of the indicated kinds are also budgeted. This bookkeeping interprets the standard linear lower bound, not a better universal coefficient.

独立監査は放射切断と帯の厳密Jordan閉被覆、角数の上下限および q≥1+n/16 の限定障害を確認済み。
