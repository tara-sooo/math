# A split square rim captures an entire foreign material

**All-angle necessary conditions for a genuine three-core triangle–square dissection.** They apply to independent orientation signs and arbitrary compact pieces by the existing regular-closed core reduction. The first classification does **not** assume that the opposite triangular edge misses the square, geometrically or physically. The stronger *finite* capture and positive-area return have an explicit additional, checkable hypothesis. This does not settle the triangle–square problem. In particular it does not eliminate the branch with three connected square-rim traces.

Normalize the square \(Q\) to side one and the equilateral triangle \(S\) to area one: side \(L=2/3^{1/4}>\sqrt2\) and altitude \(h=3^{1/4}\). Write \(A_i^H=\overline{U_i^H}\), \(U_i^H=\operatorname{int} A_i^H\), for the three material cores and their nonempty connected interiors in the two host tags. Let \(f_i A_i^S=A_i^Q\). Label by the distinct exclusive triangular tips \(v_i\). Set \(Y_i=f_i v_i\), let \(C_i\) be the **closed infinite** forward \(60^\circ\) cone of \(f_i S\) there, with inward unit bisector \(b_i\), and put \(W_i=S\cap f_i^{-1}Q\). Write \(r_i^H\) for the number of components of the **full** actual trace \(A_i^H\cap\partial H\), not the selected arc in a three-arc allocation. These numbers are 1 or 2; all three labels have nonempty exclusive rim intervals in both tags by the [all-labels theorem](square_all_labels_exclusive_rim.md).

## 1. Capturing a foreign core in an infinite cone

Suppose \(r_i^Q=2\). The [finite contact ledger, §2](../round-14/finite_contact_ledger.md) gives
\[
  Q^\circ\setminus A_i^Q=U_j^Q\ \dot\cup\ U_k^Q.
\]
In fact \(A_j^Q\cap A_k^Q\subset A_i^Q\), **including on the true rim**. A contrary point has a small relative disk missing \(A_i^Q\); its connected interior-host part meets both open materials by regular closedness and so cannot have the displayed partition.

The relatively open *rear* \(Q^\circ\setminus C_i\) is connected and nonempty if \(Y_i\) is interior. Indeed pull each point radially towards a small circle about the tip inside the square; the open complementary \(300^\circ\) arc is connected. The same is true for an ordinary tangent tip, with the inward square half-plane of angle \(180^\circ\), the cone occupying its \(60^\circ\) at one end and a connected \(120^\circ\) remainder. For a true corner in the corresponding tangent situation use \(90^\circ-60^\circ\). These statements at the boundary use the true protected local open sector at the triangle tip, not just an arbitrary cone with a ray on a square support.

Therefore the rear is all in one open material, say \(U_k^Q\); the *other entire physical core* satisfies
\[
                     A_j^Q\subset Q\cap C_i .                   \tag{1}
\]
Indeed \(U_j^Q\subset Q^\circ\cap C_i\), and take its closure. Every point of the square rim strictly outside the closed cone has a relative neighborhood with interior in \(U_k^Q\), and is actually exclusive to \(k\) by regular closedness. This is a whole-material constraint; it is stronger than checking that a second named tip is in a candidate cone.

### The \(2,1,1\) conclusion without an opposite-side assumption

Use a cyclic actual square-rim allocation in which one material owns two consecutive true corners and the other two one apiece. Assume the triangle tip lands are interior or on ordinary tangent sides, so all four assigned corners are nonapex. For a nonapex tip \(Y\in Q\) no \(60^\circ\) cone from \(Y\) contains opposite true square corners: their subtended angle is at least \(90^\circ\) when \(Y\) is not on their connecting segment (on the segment it is \(180^\circ\)). This follows from the circle on that diagonal as diameter, which contains \(Q\). Thus such a cone contains at most two true corners, necessarily adjacent.

* The doubly assigned label cannot have \(r_i^Q=2\). Its own two corners and an assigned corner of the captured foreign core (1) would give three.
* A split singly assigned label can capture in (1) **only the other singly assigned label**. In particular its cone contains both singleton corners.
* The two singleton traces cannot both be split. Otherwise they count the same pair of corners while the doubly assigned cone counts the complementary pair, excluded by the [fixed physical shared-double-cone theorem](square_shared_double_cone_residual_excluded.md). That theorem needs cone counts, not finite depth or unique ownership at these corners.
* Consequently at least two full square-rim traces are connected; when each of the two singleton corners lies outside the other singleton's cone, all three are connected. In particular the latter holds if every assigned square vertex belongs to only one of the three geometric cones.

There is no position or angle grid here. In the \(2,2,0\) layout a split primary can capture only the zero-assigned-corner label. If the zero-assigned-corner label splits, its cone contains the entire assigned side and both assigned vertices of one primary by (1). If both primaries split, the whole zero-assigned-corner material lies in the intersection of both primary cones. These are conditional conclusions, not exclusions of \(2,2,0\).

## 2. Which geometric cap can obstruct finite capture?

Within \(Q\) any \(q\) with \((q-Y_i)\cdot b_i\ge h\) lies **strictly** inside the cone: \(|q-Y_i|\le\sqrt2<L=h/\cos30^\circ\). The exterior of the finite triangle in \(Q^\circ\) is therefore the rear and the possible open *forward cap*
\[
      Q^\circ\cap\{q:(q-Y_i)\cdot b_i>h\}.                 \tag{2}
\]
The latter is convex. If nonempty it has a unique extreme square corner \(D\) maximizing \(q\cdot b_i\), strictly inside the cone and outside the finite triangle. Indeed \(h>1\) makes an axis-parallel bisector impossible in this case, and of the four corners only the maximizing one can have projection relative to \(Y_i\) exceeding \(h\): all others can gain at most one nonnegative directional coordinate. The cap is a corner triangle. Its two intercept distances measured from \(D\) along the incident square sides are at most
\[
                         1-\sqrt{h^2-1}.
\]
For example a boundary point with one coordinate \(1-d\) in the reflected unit-square chart and the other 1 gains at most \(\sqrt{(1-d)^2+1}\) relative to \(Y_i\). This also bounds its area by \((1-\sqrt{h^2-1})^2/2\). Any mask **finitely** containing two nonapex square corners cannot have an open forward cap: its cone would also count the different \(D\). A closed contact just at a maximizing corner is harmless for the following result.

If \(r_i^Q=2\) and the open finite-triangle exterior \(Q^\circ\setminus f_i S\) is connected, (1) strengthens to \(A_j^Q\subset f_iS\), by the same argument. In particular this holds when the open cap is empty; it does **not** require a strict positive gap to the opposite triangle side. It also holds when the cap and rear are nonempty but occupy the same foreign color. In the other possible case the entire open cap is colored \(j\), and its maximizing corner is actually exclusive to \(j\). These statements use the two physical complementary components, not a fractional matching.

## 3. A fourth geometric mask and a positive-area return

In the finite-capture case let \(g=f_i^{-1}f_j\), which need not be a listed move. Then
\[
  A_j^S\subset W_j\cap g^{-1}W_i,\qquad
  B=gU_j^S=f_i^{-1}U_j^Q\subset W_i^\circ\setminus A_i^S . \tag{3}
\]
The open connected set \(B\) is a *whole* component there. In the target every interior point outside \(A_i^Q\) is exclusively in one of the two disjoint open material interiors, and \(U_j^Q\), being open and contained in the closed finite triangle, lies entirely in its interior. The corresponding inverse image proves the claim.

Put \(E_j=S^\circ\setminus(W_i\cup W_k)\), an explicitly computable source-only region. It lies in \(U_j^S\), and contains the open \(60^\circ\) sector about \(v_j\) of radius \(\delta=L-\sqrt2\): every \(W_\ell\) is contained in the disk of radius \(\sqrt2\) about \(v_\ell\). Thus \(E_j\) is disjoint from \(\overline B\) in the finite-capture case. Equal area of the **open copies** \(B,U_j^S\) gives
\[
 |B\setminus U_j^S|=|U_j^S\setminus B|\ge |E_j|
       \ge {\pi\over6}(L-\sqrt2)^2.
\]
Each point in \(B\setminus U_j^S\) belongs to \(A_k^S\): it is interior to the host, misses \(A_i^S\), and if it missed \(A_k^S\) it would have a ball in \(A_j^S\). In particular
\[
 \boxed{\quad |W_i\cap W_k\cap g W_j|\ \ge\ 
                  |S\setminus(W_i\cup W_k)|\
                  \ge {\pi\over6}(L-\sqrt2)^2 .\quad}          \tag{4}
\]
The difference between \(S\) and \(S^\circ\) in polygonal area is zero; no statement of this kind is made about **material** boundaries. In addition \(B\cap U_k^S\) is nonempty and open. If \(B\subset A_j^S\), openness gives \(B\subset U_j^S\), contradicting the displayed positive difference. Thus the nonempty open \(B\setminus A_j^S\) lies in \(U_k^S\). We do not estimate its area by ignoring the material frontier.

There is a definite *named gate*: an open true-square-side interval \(I\) exclusively owned by \(j\) with \(f_i^{-1}I\subset U_k^S\). Take a polygonal path in \(U_k^S\) from \(B\cap U_k^S\) to near \(v_k\) outside \(W_i\). Avoid the finite vertices of the polygon \(f_i^{-1}Q\) and take the first exit from \(W_i^\circ\). Up to the exit the path stays in the component \(B\) by (3); the exit is inside \(S^\circ\), in \(U_k^S\), and on a true edge of the inverse square. Its target image belongs to \(A_j^Q\) by closure, and misses \(A_i^Q\) because the original point is in foreign \(U_k^S\). Since \(A_j^Q\cap A_k^Q\subset A_i^Q\), it is exclusive to \(j\) and remains exclusive on a relatively open rim interval. Shrink the interval so its inverse remains in \(U_k^S\). Notice the different subscripts on the move and on the two owners.

Even when only infinite-cone capture (1) is known, set
\[
 D_i=f_i^{-1}\bigl(Q\cap\{(q-Y_i)\cdot b_i>h\}\bigr).
\]
Then \(B^*=gU_j^S\) is contained in \(f_i^{-1}(Q\cap C_i)\), disjoint from \(A_i^S\), and all of \(B^*\setminus S\) lies in \(D_i\). The same open-copy area computation, with its leaked cap explicitly charged, yields
\[
   |W_i\cap W_k\cap gW_j|+|D_i\cap gW_j|
                  \ \ge\ |S\setminus(W_i\cup W_k)| .           \tag{5}
\]
Indeed \(E_j\) is outside the entire inverse square \(f_i^{-1}Q\) (within \(S\) the square intersection is \(W_i\)), hence outside \(B^*\). Inside \(S^\circ\) the preceding foreign-closed-owner argument still applies. If the loss on the right exceeds the second term, \(B^*\cap S^\circ\) contains a nonempty open portion of \(U_k^S\): otherwise its open interior portion would be wholly in \(A_j^S\) and thus in \(U_j^S\). This extension does not identify a whole bounded bay or an exclusive gate when the cap carries another material.

## 4. The footprint bays, in either tag

For any \(i\), the full actual boundary trace of the common convex window is
\[
 A_i^S\cap\partial W_i=(A_i^S\cap\partial S)
                            \ \cup\ f_i^{-1}(A_i^Q\cap\partial Q).
\]
The components of \(W_i^\circ\setminus A_i^S\) correspond bijectively to the open intervals of \(\partial W_i\setminus A_i^S\). To see surjectivity onto the bays, join a point of the open deficit to infinity in \(\mathbb R^2\setminus A_i^S\), using the connected open complement. The first exit gives a gap in the footprint boundary, and paths can be chosen to avoid its finite polygon vertices. A compact subarc of a gap has an interior collar avoiding \(A_i^S\), so all of the gap is adjacent to a single bay. Conversely a path through one bay joining two different open gaps gives a simple crosscut of the convex disk, with ends in those gaps. Each of the two boundary arcs between its ends meets \(A_i^S\) because the gaps are different, contradicting the connectedness of \(A_i^S\) disjoint from that crosscut. This argument applies to arcs and singleton contact components alike. The footprint trace has at most \(r_i^S+r_i^Q\le4\) components, hence likewise at most four bays; if the full window boundary is occupied, connected plane complement implies \(A_i^S=W_i\). No local connectedness of the material is used.

In the triangle–square model every such bay has in its gap a positive interval of the inverse **square** rim, not only a contact on the triangle-bank. Pick a foreign open material point in the bay by density. Its connected material interior joins it to a point near its own foreign triangle tip outside the entire inverse square. As in §3, following a path in that material from the bay and avoiding the finite polygon vertices forces a first exit on the inverse square edge in the same gap. If, in addition, each foreign target material has a point strictly outside \(f_iS\), the reversed argument gives both types of bank in **every** bay gap. In the interior-apex configuration where the geometric opposite side misses the square, the footprint boundary consists of two proper geometric banks meeting at just the two forward-ray exits. The triangular bank is the two segments from the tip to the exits: both other triangle vertices are outside the square and the geometric opposite edge is disjoint. Convexity gives the other bank. Each common endpoint is an actual *geometric* port (not by itself an actual shared material point). A gap meeting the interiors of both banks contains one of these two ports. It cannot contain both if each bank has a point of \(A_i^S\) on it, since a connected open arc containing both ports contains the entire relative interior of at least one bank. Here each bank has such points in its interior by the exclusive rim arcs in both hosts. In this two-sided-exposure case there are consequently at most two bays, and the actual trace restricted to either bank is connected: deleting the gap tails only trims its ends. This last assertion is conditional on exposure of **both** banks, not automatic from geometric zero-opposite incidence.

**Checks and scope.** All areas are ordinary Lebesgue areas of open copies or explicitly described polygons; neither boundary-nullness nor a three-label area identity on the open material sets is used. Positive actual corners, rim assignments, connected complement and the shared-pair exclusion are prior three-core results, not assumptions on arbitrary fractional transport. The true-square-corner-landing case was not folded into the four-nonapex-corner counting corollary. No general dissection or Lean proof is claimed.
