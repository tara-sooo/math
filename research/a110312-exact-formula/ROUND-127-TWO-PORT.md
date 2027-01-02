# 第127報補足　Two independent isometry strips: a nine-piece transfer without overlay of masks

This strengthens the one-strip orbit-mask lemma by composing a gather and a scatter in **two separate physical reserves**. It does not assume two highly nonconvex masks have a bounded number of intersections. It does not prove that the necessary reserves exist in a regular polygon/square construction.

## Statement

Take disjoint polygonal strips $U_A,U_B$ of the type in THREE-PIECE-ORBIT-MASK (each at least two cells). Their consecutive-cell motions are $g_A$ and $g_B$. In a chosen end cell $D_A$ of $U_A$ and a chosen end cell $D_B$ of $U_B$ put simple polygonal disks $V_A,V_B$ strictly in the respective interiors, related by an isometry $h:V_A\to V_B$. The end cells need not be congruent to each other. Let $E_j$ be any finite list of pairwise disjoint closed polygonal disks strictly in $V_A$. All whole-cell indices and motions below are relative to the chosen end cell, so that the signed integer indices $s_j,t_j$ must designate actual cells of the relevant strip.

There is a dissection with at most **nine** simple Jordan polygons between the two disjoint unions
$$
 (U_A\setminus\bigcup_j\operatorname{int}g_A^{s_j}E_j)\ \sqcup\ U_B
 \quad\longleftrightarrow\quad
 U_A\ \sqcup\ (U_B\setminus\bigcup_j\operatorname{int}g_B^{t_j}hE_j).
$$
The named $U_B$ really starts fully occupied. In particular no one has to supply the many intermediate plugs as separate pieces.

## Compatible selectors

Choose a polygonal arc across $V_A$ which traverses every $E_j$ properly just once, as in the one-strip proof. Its endpoints are distinct points of $\partial V_A$. Extend its two ends in the annular region $D_A\setminus\operatorname{int}V_A$ to two corresponding side points of the $D_A$ strip cell by disjoint polygonal arcs, otherwise off $V_A$; with two marked points on each of the annulus boundaries this is always possible (equivalently identify a slit annulus with a rectangular annulus). Do the same in $D_B$ starting with the $h$-image of that exact inner arc. The upper/lower designations inside the ports can be chosen to match, or interchanged if necessary; each side will be assigned its actual second-stage motion. In the specified end cells the resulting selectors meet $\partial V$ exactly twice. Extend those selectors to their full strips as in the previous theorem.

Let $F_1$ be the three-piece map gathering all source holes in $U_A$ into $E_j$ in $V_A$. Let $F_2$ be the three-piece map scattering the holes initially $hE_j$ in $V_B$ to the specified destination cells of $U_B$. At the fully punctured end port, in both the *target* of $F_1$ and the *source* of $F_2$, neither upper nor lower material includes the interiors of the holes. The actual two closed pieces of the port are the upper and lower cap disks: each follows the shared selector with the chords replaced by the upper or lower hole-boundary subarcs respectively. These caps together cover the punctured port; their images under $h$ are the two caps at the other end.

Removing the interior of its port cap from each affected end-cell material leaves a single disk (take the closure of the remaining two-dimensional material): on its boundary a single arc running through the port's holes is now replaced by one of the two subarcs of $\partial V$. All holes were in the interior of $V$, and $V$ was interior to the cell, so the positive-length common interfaces to the neighboring cell are unchanged. Thus the punctured-side portions of each of the three materials *outside* the port are still three disks, both for the output of $F_1$ and for the input of $F_2$.

## Nine actual pieces

1. The preimages under $F_1$ of its three output materials outside $V_A$ follow their original $F_1$ motions (three).
2. The preimages under $F_1$ of the two output caps at $V_A$ use their same first motion, followed by $h$ and the one $F_2$ motion on the corresponding cap of $V_B$ (two). Each composition is a single isometry on an entire disk.
3. The three source materials of $F_2$ outside $V_B$ follow $F_2$ unchanged (three).
4. The initially full $V_B$ goes by $h^{-1}$ to fill $V_A$, not just its holes (one).

These are all the source pieces. In $U_A$ the images in (1) and (4) cover the whole strip, while (2) and (3) are exactly the second-stage tiling of $U_B$ with the final holes. Interiors are disjoint and all boundaries are covered by the closures. No physical piece changes motion in its interior, and no separate piece is used for a single $E_j$.

The strict-disjoint-hole and actual-cell hypotheses remain necessary for this proof. A sequence of three general stages, target holes sharing sides, a reserve occupied by other main pieces, or a nonembedded proposed strip is not covered automatically.

独立監査：分離帯、合同portの位置、共有selector、穴の実素材会計の仮定および9枚のJordan結合を確認済み。