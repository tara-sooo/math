# 第132報　Four actual bows with one unsplit central square, and their exact partial matching profiles

This identifies a source layout and the genuine matching freedoms of its pieces, not an improvement of the unrestricted numerical upper bound. In particular, the rotated partial interfaces at the end are not a proved square tiling.

Let `n=16t+4`, `t≥1`, and use the unit circumradius. Join four vertices separated by `s=4t+1` edges. This leaves an actual inscribed square of area 2 and four mutually congruent bows (each bounded by a true chord and a regular polygonal quarter arc). Below we cut each bow into exactly `t` simple Jordan polygons. Only one of these pieces owns an open interval of the straight chord, and that piece owns the *entire* chord. Hence no ordinary three-piece junction occurs in the interior of the true chord. The four bows use `4t=n/4−1` main pieces and the square remains genuine source stock. There is no borrowing, supplementary hole, upper-sheet reflection, or secondary external bow to move.

## The exact source

In the local frame the chord is horizontal, the bow below it, and its lower arc, read left to right, has edge vectors
`v_j=d exp(i(2j−4t)u)`, `0≤j≤4t`, `u=π/n,d=2sin u`.
Write `A=0`, `B=Σv_j>0`, `z=exp(2iu)`. All vectors have strictly positive horizontal projection, and their slopes increase strictly with their index. A permutation gives an oriented, strictly x-monotone polygonal path A→B. An adjacent interchange of an increasing pair of labels raises the path strictly between the two horizontal endpoint coordinates of that pair: those two paths bound an actual positive rhombus. Other horizontal coordinates are unchanged.

Use simultaneous odd-even interchanges: on the first layer swap positions (0,1),(2,3),…,(4t−2,4t−1), on the second (1,2),(3,4),…,(4t−1,4t), and repeat. Define the cyclic list of length `s`
`L=(0,2,…,4t,4t−1,4t−3,…,1)`; its indices below are modulo `s`. In a complete pair of layers a label's position advances one step along this cycle (check even, odd, and the two endpoint positions). Thus the edge labels of the path `P_l` after `2l` layers are
```
position 2k:   L_{k−l}       (0≤k≤2t),
position 2k+1: L_{−k−1−l}    (0≤k<2t).
```
After `4t` layers they are (4t−1,4t; 4t−3,4t−2; …; 1,2; 0), so one further first layer reverses the entire original list. These `4t+1` layers have exactly `s(s−1)/2` swaps. A swap changes the inversion count by ±1, and the reversal increases it by exactly that many, so *each* swap is of an increasing pair. Consequently the paths increase in height at every horizontal coordinate. In fact `P_{l+1}>P_l` throughout the open chord span: on the first layer only its block endpoints and final singleton edge can be unchanged; the second-layer rhombi contain these former interior block endpoints in their open horizontal projections and change the entire open singleton interval. Likewise the first-layer rhombus covers the left end at which the second layer is idle.

At `l=t` the two labels of each pair have the form `i,4t−i` with `0≤i<2t`. Indeed for `r=k−t∈[−t,t−1]` one has `L_{2t−r}=4t−L_r` and `L_r<2t`, by the displayed list. The final label is `2t`. Each of these pairs descends then ascends back to the chord line, and the singleton is horizontal. In particular `P_t≤AB` and `P_{t−1}<AB` on the open span. Use the bands between `P_l,P_{l+1}`, `0≤l≤t−2`, and the final band between `P_{t−1}` and the *straight* chord AB. They are Jordan disks, by strict separation of two x-monotone paths with only the endpoints in common. Their interiors are disjoint and their union is the bow, by the vertical interval decomposition and finiteness of the closed cover. This works for `t=1` as well, when the single piece is the full bow, and no extra triangular teeth are counted or left over.

## Full-interface rigidity and exact partial freedom

Every `P_l`, `0≤l<t`, lies strictly below the open chord. To map one of these full paths to another in the same frame an isometry must preserve the unordered pair A,B. The reflection in AB and the half-turn about its midpoint take the interior path to the opposite side. The vertical-bisector reflection, with traversal reversed, interchanges label `i` with `4t−i`. The first and last labels of `P_l`, `1≤l<t`, are `2l−1,4t−2l`. Thus a vertical mirror identification of two such paths would require `2j−1=2l`, impossible. The outer path `P_0` alone has that mirror, and cannot coincide with any other by the strict nesting. Therefore moving whole intermediate paths onto each other can only reconstitute the original sheet in a common pose; the presence of four source copies does not add a full-path certificate of a square.

There are, however, exact *proper subpaths* worth testing for a complete assembly. For each listed pair of positions in `P_l` its two labels are:
```
0≤k<l:          (2l−1−2k,  2l+1+2k);
l≤k<2t−l:       (2k−2l,    2k+2l+1);
2t−l≤k<2t:      (2k−2l,    8t−2k−2l).
```
The terminal singleton is `4t−2l`. The even vertices of the first and last parts lie on respective straight lines (the sums of a symmetric pair have the common bisecting direction and positive projection). Between levels `l,l+1`, their common numbers of initial/terminal edges differ by rotations `z²` about A and `z⁻²` about B respectively. The central part winds about one center independent of `l`. In detail let `G(r+1)−G(r)=v_{L_r},G(0)=0`. Then `P_l(2k)=G(k−l)−G(−k−l)` measures position after the first `2k` edges. For `0≤r≤2t`, `G(r)=v_0(1−z^{2r})/(1−z²)` and `G(−r)=−zG(r)`. Consequently on the central part
```
 P_l(2k)=Ω − [v_0/(1−z²)] (z^{−2l}+z^{2l+1}) z^{2k},   Ω=v_0/(1−z).
```
Thus advancing one pair rotates its entire two-edge motif by `z²` about the *fixed* Ω; it is the original parent's center in the chord frame. A relative rotation of one sheet by `z²` preserves the whole middle seam except for one pair at either end. Placing consecutive strips with a relative one-pair shift is therefore an honest interface condition, but no other contacts, packing, auxiliary donations, square boundary, or total target coverage follow from this condition alone. A successful target must also mate the two remaining end regions, and obtain all required material from the actual central square and/or main pieces.

独立監査：二層strict gap、真弦の単一owner・中央実正方形、全seam鏡映判定、部分三分式と共通円心による1pair shiftまで承認。