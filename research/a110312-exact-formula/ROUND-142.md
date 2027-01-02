# 第142報　Five-way true lenses: a nested inventory with telescoping strip widths

All curves below are finite polygonal paths. The source and the endpoint/area calculations are exact. There is **no new bound on a(n)** in this note: independent rectangular exchanges at each generation spend a constant per generation. The issue left open is an actual bounded-stock assembly of all generations.

## 1. A direct fine-polygon five-way cut

Write $\theta=2\pi/n$, $u=\theta/2$, $d=2\sin u$; the circumradius is one. Fix a sufficiently large even integer $n_0$, and put $n=n_0 5^h$. As in R01 §2, take $n_0/2$ pairs of disjoint consecutive exterior $5^h$-edge runs. From the first run of each pair take one full $5^h$-edge lens and from the other a single bow. Transfer that bow by a direct isometry into the notch of the first run. The residual shape is the inscribed regular $n_0$-gon. All untransferred outer bow/stock and its eventual cuts must still be counted (only $n_0$ is fixed). This step is a genuine original material operation, not the deformation of an arbitrary previous-generation certificate. R01 §2's sector separation and reserved central square apply since $n_0$ is fixed sufficiently large.

Between a sorted increasing word of $5s$ fine edges and its reverse lies a lens $L_{5s}$, for $s=5^j$. Divide the increasing path into five consecutive blocks, reverse the edges **inside** each block, and write the resulting descending $s$-edge words $A,B,C,D,E$ in their old left-to-right order. This cuts off five genuine $L_s$'s (empty for $s=1$). They have disjoint horizontal projection interiors; the new lower path is $ABCDE$, the upper is $EDCBA$. Every block is an actual fine arc, not its chord. The intermediate path $ABEDC$ splits off:
- the comparison $CDE$ against $EDC$, based after $AB$, the three-block piece $K(1,1)$;
- the comparison $ABEDC$ against $EDCBA$, the five-block piece $K(1,3)$ with its long block $EDC$.

Here the $K$ notation refers to macroblocks: all their paths are made of real $s$-edge blocks. All directions in an earlier block are strictly below every direction in a later block. Swapping adjacent blocks into descending order raises the path on the interior of their combined horizontal range: compare the two ordered sequences at fixed horizontal distance, using the pointwise slope ordering of the two blocks, or use their identical translates and the strict separation of the two slope cones. Alternatively first bound every path by the increasing/decreasing arrangement of all individual fine directions; for the two macroblock paths being directly compared, the exchanged ordered subpaths occupy strictly separated slope cones. Thus the described cuts have nonoverlapping interiors and cover the lens; both residual pieces are nondegenerate Jordan polygons (the common prefix $AB$ is not extra material). The R73 left/right long-child variants are allowed by first reversing the opposite three-block run instead. Equivalently the reflected variants may be used in the reflection-permitted problem.

At the level $5s\to s$ the number of copies of *each* of these two pieces is exactly $n/(10s)$. The total number of nonempty main pieces at all levels is
\[
 2\sum_{j=0}^{h-1}\frac{n}{10\cdot5^j}=(n-n_0)/4 .
\]
No hypothetical glue of old coarse-polygon seams is used or required by this nested source construction.

## 2. Actual curved-macroblock rows and exact area telescoping

Put $\delta=2su$, $N=n/(5s)$. Take any fixed even $q$ dividing the level's $N$ (choose $q$ dividing the fixed $n_0$ to cover all levels), $c=N/q$. There are $q/2$ groups at this level. In each group place $c$ members of each kind into the two R89 rows. R89 §2–4 applies with its first *edge* now the first $s$-edge arc of the increasing-height half of the roof. Here:
- the whole roof $G$ is exactly $2s$ consecutive descending fine edges, of horizontal width $w=2\sin\delta$, sagitta $h_s=1-\cos\delta$;
- its first macroblock has displacement $(z,\tau)=(\sin\delta,1-\cos\delta)$; the other row roof is the cyclic shift by this whole block;
- for $r=1,3$ the subsequent side $C_r$ uses $rs$ consecutive fine edges with strictly positive slopes above the maximum roof slope $m=\tan((2s-1)u)$, and has displacement $(X_r,Y_r)$;
- the sum of that first block and the side displacements is
\[
 (z+X_r,\tau+Y_r)=(\sin((r+1)\delta),1-\cos((r+1)\delta)).
\]
For instance the angles in the first block and in $C_r$ together form the consecutive list from $u$ through $2(r+1)su-u$ (reordered), all with step $2u$. The first-block-extended row side is a curved path strictly increasing in height, with the same endpoints in both rows. The roof graphs of successive rows are strictly separated because $(\tau+Y_r)/(z+X_r)=\tan((r+1)\delta/2)\ge\tan\delta>m$ when the roots are sufficiently short. The first-block side and the adjacent shifted roof coincide *edge by edge*, not just at their endpoints. Thus the R89 cancellation argument extends, with the same choices of left/right rows and the same four actual Jordan supplement gaps; this does not require straightening any main edge. Choose $q,n_0$ sufficiently large if applying the width/drift/height inequalities of R89.

In particular the physical width, total rise, and area of this group of main pieces are
\[
 W_s=2\frac{n}{5qs}\sin(2su),\quad
 B_s=2-\cos(2\delta)-\cos(4\delta),\quad V_s=W_s B_s.
\]
Writing $W_{5s}$ for the same formula at the coarser scale (also at the very coarsest endpoint, where it can be a virtual width), the exact identity
\[
 \boxed{V_s=\tfrac52(W_s-W_{5s})}
\]
follows from $\sin(5\delta)/\sin\delta=1+2\cos(2\delta)+2\cos(4\delta)$. Consequently the cumulative vertical displacement after a consecutive run of these groups in a width-one stock is exactly $5/2$ times the associated width difference, **provided a single one of the $q/2$ parallel group tracks is being followed**. Summing the groups over all tracks and all levels gives exactly
\[
 (q/2)\tfrac52(W_1-W_{5^h})
 = (n/2)\sin(2\pi/n)-(n_0/2)\sin(2\pi/n_0).
\]
Also $2s c=2n/(5q)$ is independent of $s$: if the roofs in one row could be rigidly joined along the corresponding regular circular arc, each level would present the same fine-arc inventory. R89's actual row instead translates its copies. Neither the angular inventory nor collinearity of the width/height displacements identifies a common motion of the necessary donor material.

## 3. Optional single-coarsening description (not needed for §1)

For $s=1$ one may view the two new shapes directly on *separate* coarse boundary runs. With increasing letters $abcde$ and decreasing $edcba$, use the two separator paths $Q_-=abedc$, $Q_+=cdeba$ (reverses of one another). The $-$ sector extracts a true $K(1,1)$ on its final three edges, the $+$ sector a true $K(1,3)$ between $abcde$ and $cdeba$. The two separator paths are exchanged by half-turn and reverse reading, and their signed areas relative to the common chord cancel. Each path is inside its original coarse side sector for a sufficiently large coarse polygon: every step has slope at most $\tan(2\theta)$ in absolute value, hence obeys the corresponding cones from both endpoints, while the sector legs have magnitude $\cot(5\theta/2)$. Balanced flags therefore leave a deformed coarse parent with the same area as the regular coarse polygon and with exactly one real new main piece per coarse side. Extending these changes through an *arbitrary* previously chosen dissection would require actual clearance and terminal compatibility. The independent nested source construction in §1 avoids precisely that assumption.

## 4. Open square step

The first and last R01 outer frames depend only on $n_0$ in number of pieces; halting here does **not** produce a constant-cost filling of the intermediate slots. Summing the R89/R125 stock per level costs $O(h)$, weaker on this family than R125. A successful improvement must place these *actual* main arcs and a uniformly bounded number of connected pieces of real source stock so that their union is the final square. In particular, moving the level-$s$ pieces of one slot by the vector $(W_s,5(W_s-W_{5^h})/2)$ is not one common rigid translation for different $s$. An algebraic identity of areas, or a zero-width contact between adjacent model collars, is not a dissection.


独立監査：原稿 SHA256 `528e47fed6f50918898e40a835fc5c83cb51ca77d9f221bc76d8483c7dc28b8a` の全証明を承認。