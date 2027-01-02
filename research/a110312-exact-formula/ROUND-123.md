# 第123報　A three-piece stock transfer for arbitrarily many holes on a finite isometry orbit

This is a square-completion tool, not itself an upper bound for A110312. In particular, the hypotheses about the two *actual* stocks and their hole orbits must be verified for any proposed regular-polygon construction. Counting an unconnected collection as one piece would be invalid; the construction below keeps each of the three moving materials a single simple polygon.

## 1. The band and the theorem

Let $D$ be a closed simple polygonal disk with four boundary arcs called left, upper, right, lower in cyclic order. An isometry $g$ maps the left arc of $D$ to its right arc, upper endpoint to upper endpoint and likewise below. For $N\ge2$ suppose the disks $D_i=g^iD$ ($0\le i<N$) form a simple strip: consecutive copies meet in precisely the image of the entire common arc, nonconsecutive copies are disjoint, and their interiors are disjoint. In particular their union $U$ is a closed disk. One may use a translation of a rectangular or curvilinear-sided polygonal cell, or a rotation of successive disjoint polygonal annulus sectors with total angle strictly less than a turn. All material boundaries must be polygons, not circular arcs.

Let $E_1,\ldots,E_h$ be pairwise disjoint closed simple polygonal disks strictly inside $D$. For arbitrary $s_j,t_j\in\{0,\ldots,N-1\}$, set
$$
 A=U\setminus\bigcup_j\operatorname{int}(g^{s_j}E_j),\qquad
 B=U\setminus\bigcup_j\operatorname{int}(g^{t_j}E_j).
$$
Then $A$ and $B$ are exactly equidissectable into **at most three closed simple Jordan polygons**, using the maps $1,g,g^{1-N}$. Neither $h$, the exponents, nor the number of vertices contribute to the count. The two holed parents have the same area. Holes themselves are not part of their interiors and are not counted as pieces. Their boundary points are covered.

## 2. A common selector

Choose left and right points $l,r$ on the interiors of the two side arcs, with $r=g(l)$. There is a simple polygonal arc $\gamma:l\to r$, otherwise inside $D$, meeting every $E_j$ in exactly one proper crossing arc (endpoints on $\partial E_j$, open arc in its interior). Here is a direct construction. Slit $D$ minus the open holes along disjoint polygonal arcs forming a tree from the outer boundary to all holes, each ending on the relevant boundary. The slit-open holed disk is an ordinary polygonal disk, with marked paired edges. Build the same slit-tree pattern for a rectangle with small rectangular holes placed along a horizontal diameter; this is also possible after placing its holes in the order prescribed by the tree's planar embedding (equivalently first choose a star of disjoint arcs from separate outer boundary points to the holes). Map corresponding marked boundary intervals linearly after subdivision. A boundary PL homeomorphism between PL disks extends to a PL homeomorphism of the disk (triangulate each disk as a disk, identify with a convex polygon, cone the boundary map there). Reglue paired slits, and extend across each hole disk by the same construction. The inverse image of the horizontal diameter is the required arc. This is the elementary PL fact that a disk with finitely many marked disjoint interior polygonal disks, and two specified boundary points, is equivalent to the rectangular model.

The arc separates $D$ into upper and lower disks. Outside the interior of the crossed holes, label the upper material MOVE and the lower material STAY. For any selection of which full holes to attach to the upper material, its closure is still one polygonal disk: along each chord of $\gamma$ replace that chord by either of the two boundary subarcs of the hole. Distinct hole boundaries are disjoint and interior to $D$, and the rest of $\gamma$ avoids them. The adjusted curve is a simple arc from $l$ to $r$. The upper half bounded by it is the claimed disk. The lower material with any selection of holes is independently a lower disk by the same argument. Upper/lower selections may leave a specified hole out of both, giving the corresponding puncture instead of a gap in the claimed material.

## 3. Which full holes move

Outside the holes use the copied selector in every $D_i$. For $j$ let $I_j$ be the cyclic index interval $[t_j,s_j)$ in the positive direction mod $N$, empty when $s_j=t_j$.
* At $i=s_j$, the hole $g^iE_j$ is absent from both source materials.
* At $i\in I_j$, give $g^iE_j$ to MOVE.
* At the other indices give it to STAY.

The preceding lemma gives a closed upper disk $M_i$ and a closed lower disk $S_i$ in each cell (take the closures of their two-dimensional material). When a hole is absent from both, the closures between them cover the two sides of its boundary together. Adjacent $M_i$ share just the prescribed upper segment of their common side, adjacent $S_i$ just the lower such segment; other copies do not meet. Hence $M_0\cup\cdots\cup M_{N-2}$, $M_{N-1}$, and $S_0\cup\cdots\cup S_{N-1}$ are each polygonal disks. Move them respectively by $g$, $g^{1-N}$, and identity. On every non-hole interior point of the model cell, the MOVE points are advanced cyclically and the STAY points remain. On the $j$th orbit of whole hole interiors, moving the indices in $[t_j,s_j)$ one step and leaving the rest still moves the vacancy from $s_j$ to $t_j$. Thus the interiors tile $B$ off the finitely many polygonal boundaries, and the closed pieces cover $B$ including those boundaries. Their interiors do not overlap; the maps are actual isometries of the whole three pieces.

## 4. Scope for lens constructions

The lemma applies directly if the translated/rotated copies of all defects, brought back to one actual fundamental cell, are pairwise disjoint disks and the common reserve $U$ is available on both sides. It handles variable whole-period offsets even when their maximum tends to infinity, with both the moving and stationary masks connected. A stock with isolated holes must still be paid for in the *full* puzzle: any material placed back in the holes is a separate accounting issue. Several successive corrections with different centers do not automatically cost merely three pieces per stage; overlaying wrinkled masks can create unboundedly many pieces. Disjoint reserves or an explicitly connected intermediate donor and a precise before/after accounting are needed. We make no conclusion yet about the actual lower or upper numerical sequence.


独立監査：共通PL selector、孔の上下maskのJordan性、帯接合、各index vacancy移送・全2次元被覆を確認済。実多角形構成に使うreserve/孔の会計が別途必要。