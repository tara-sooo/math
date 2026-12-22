# A triangle material landing at a true square corner cannot reach its own opposite side

**Theorem.** Suppose an equilateral triangle and a square of equal area are realized by at most three connected-interior regularized compact cores, under arbitrary isometries. If the material containing a true source vertex sends that vertex to a **true square vertex**, that material is at positive distance from its opposite true source side. This includes both handednesses of every motion and positions on the boundaries of all parameter charts. No assumptions on the boundaries of the materials are made.

This is a genuine exclusion of the intersection of two previously live strata. It does not exclude a different material reaching its opposite side in the same configuration, the zero-opposite-contact branch, all true-corner landings, or an opposite-side material with an ordinary/interior landing. Neither an area-only realization nor all configurations of the triangle and square are excluded by this argument.

## 1. Fixed geometry

A potential realization has exactly one label per triangle tip: in square-side units, the source side length \(L=2/3^{1/4}\) exceeds the square diameter. Put \(h=3^{1/4}\). [The rim landing theorem](triangle_square_at_most_one_rim_apex.md) says that a true-corner landing is tangent and that the other two tip images are in the open square. By a target square symmetry, and by naming the source vertices in a suitable order, fix the material at that corner as the identity and use
\[
 Q=[0,1]^2,\quad A=(0,0),\ B=(1,0),\ C=(1,1),\ D=(0,1);
 \qquad S=\operatorname{conv}\{A,V=(L,0),W=(L/2,h)\}.
\]
Write \(A_0,A_1,A_2\) for the cores at \(A,V,W\), and \(1,g_1,g_2\) for their motions. Thus \(A_0\subset S\cap Q\) is the *same closed set on both tags*. The source constants are fixed: \(\sqrt3\) is the slope of the nonhorizontal sides, and the sum of \(y\) and \(\sqrt3 x\) on \(VW\) is \(2h\).

Suppose for contradiction that \(A_0\) reaches the opposite true side \(VW\). By the [one-opposite-contact split](single_remote_bad_continuum_and_corner_transfer.md), \(A_1\cap A_2\subset A_0\) in the source. This is an *actual* contact condition, not a condition on enclosing copies. The two nonempty open caps in \(\operatorname{int}S\setminus Q\) are \(C_1=\operatorname{int}S\cap\{x>1\}\) and \(C_2=\operatorname{int}S\cap\{y>1\}\). Their closures contain \(V,W\) respectively. In a connected open set disjoint from \(A_0\) all the points belong to a single nonstationary material: the two closed traces cover and are disjoint, and the set is open. By the exclusive tips \(C_i\subset\operatorname{int}A_i\).

Some foreign material must hold \(A\): the stationary source sector is only \(60^\circ\). Some nonstationary material must hold \(C\) since \(C\notin S\). The two are distinct because from an interior square point the diagonal \(AC\) subtends at least \(90^\circ\), larger than a triangle tip sector. Also \(D\notin S\) and either nonstationary label must cover it. Choosing one actual holder at each of \(A,C,D\) leaves exactly four ordered possibilities, allowing double holdings at \(D\). For any such chosen corner \(q\) with label \(i>0\),
\[
                      g_i^{-1}q\in A_0\subset S\cap Q.                 \tag{1}
\]
Indeed otherwise it belongs to \(A_i\) but neither competitor, by the split, so \(A_i\) fills a relative source neighborhood of this point. A plane sector of \(180^\circ\) or a full disk cannot fit in a square quadrant. The preimage would have to be a true source vertex, necessarily the vertex of \(A_i\) by exclusivity, contrary to the other tip images being in the open square.

There is also a fixed stationary open patch near \(A\): every point of \(\operatorname{int}S\) at distance \(<1/10\) from \(A\) cannot be moved into \(Q\) by the other labels, since it is farther than \(L-1/10>\sqrt2\) from *both* of their source tips. More generally, any open source point sent outside \(Q\) by both competitors is owned by \(A_0\).

## 2. How the open-cap test works

For each \(C_i\), its open first image \(J_{i,0}=g_i C_i\) must lie in \(Q\), must avoid \(A_0\), and must be disjoint from the other first image. If \(P_{i,1}=J_{i,0}\cap\operatorname{int}S\) is nonempty, it is open convex and still misses the stationary \(A_0\). The source split makes all of \(P_{i,1}\) a **single new actual color**. On the next visit the same construction applies, choosing a color common to that whole returned packet. Every resulting target image is disjoint from *both initial images*. More generally all stage images are pairwise disjoint: intersection implies the same incoming material because both images lie in genuine target interiors; pull back until a source cap outside \(Q\) would meet an earlier target image inside \(Q\), or two distinct open roots would meet.

This is the [monochromatic cap return lemma](monochrome_cap_returns_and_area_budget.md). The finite calculation below uses only this open-set version, not the eventual area estimate or any measure claim about a core boundary. At each current box choose a finite list of points within a cap, pass those certified to reenter the source, then test the same trial color on *all* of the retained points. Discard a trial if one image is outside \(Q\), in a known stationary patch, or strictly in either initial image. If both trial colors fail, the box cannot contain a realization. When this is insufficient, first, second or third returns are checked depending on the uncertainty. This is not the invalid inference that different initial points were allowed to choose unrelated next labels.

Independently, the square itself must be contained in \(S\cup g_1S\cup g_2S\). A true square sample missing all three enclosing triangles, or a violation of (1) at a chosen corner, is also a rejection. The preimage in (1) cannot lie in either open first image, since both avoid the stationary set.

## 3. Integer bounds and certificate

Permanently pinned [C++17 source](https://github.com/tara-sooo/math/blob/069f9a15eef5026b3c4b9ecb8ee91acf29ddb60f/research/regular-polygon-dissection-wild-boundary/round-37/check_single_remote_true_corner_cap_returns.cpp) and [256 raw rows](https://github.com/tara-sooo/math/blob/cf9e5000e0d189e565370ea710902f1e8d974bcf/research/regular-polygon-dissection-wild-boundary/round-37/single_remote_true_corner_cap_returns_rows.txt). The source requires only a standard library. Let \(D_0=10^6\) be the coordinate scale; all errors below are in integer grid units. The true heights, coordinates and unit normals are estimated using
\[
 1.316073<h<1.316075,\quad
 0.759835<L/2<0.759837,\quad 1.519670<L<1.519672,\quad
 1.732050<\sqrt3<1.732052 .
\]
These bounds follow by squaring/fourth powers (the interval for \(L\) can be checked with \(L^4=16/3\)). Each root cap has a positively inset integer triangle of sample points. For \(C_1\) the vertices, in grid units, are \((1000010,10),(1519640,10),(1000010,900040)\); for \(C_2\) they are \((577400,1000010),(759835,1316040),(942290,1000010)\). Substitution in \(y>0,\ y<\sqrt3 x,\ y+\sqrt3x<2h\) and \(x>D_0\) or \(y>D_0\) shows that the margins survive the coordinate rounding of any sampled convex combination (less than one unit per coordinate). These are sample triangles only, not a replacement of the full caps in the exclusion test.

Write \(g_i z=Y_i+U_i(z-v_i)\). The two independent \(Y_i\) range over the **whole** closed unit square. A determinant and a quadrant for \(U_i\), followed by \(t\in[0,1]\), parameterize the full orthogonal group with
\[
 c=(1-t^2)/(1+t^2),\qquad s=2t/(1+t^2).
\]
The two nominal first-quadrant entries are truncated toward zero and then permuted/signed. The nominal matrix is a scalar contraction times an orthogonal matrix, so its operator norm is at most one. On an angular window with integer half-width \(w\) the true operator differs from its nominal by at most \((2w+8)/D_0\): the angle derivative of \(2\arctan t\) is at most 2 and the entry errors are less than one grid unit each. Denote the integer bound by \(\eta\). The positional error for a true forward source point or inverse square point is bounded in Euclidean norm by the sum of the two center-coordinate half-widths plus \(2\eta+60\), called \(e\). Indeed every such point has distance \(<2\) from the corresponding source/target anchor; the integer anchor rounding and matrix-vector truncations cost fewer than ten grid units. An input position already carrying an error \(a\) adds at most \(a\) to the bound, by the nominal contraction. The code adds further strictly positive allowances of 65–150 units. When testing a proposed color its asserted legal image is in the square; it is permissible to use the inverse-square error bound under that same assertion.

The initial tightening intersects the translation box with two types of affine inequalities: (i) a cap vertex sent into the closed square and (ii) \(g_i^{-1}q\in S\cap Q\) at a selected foreign corner. For any true unit host normal \(n\cdot z\le b\), the latter reads
\[
          -(U_i n)\cdot Y_i\ \le\ b-n\cdot v_i-(U_i n)\cdot q.
\]
In evaluating this inequality at the true \(Y_i\), the orientation error multiplies \(|q-Y_i|\le\sqrt2\), not a sum of two unbounded locations. The outward allowance \(2\eta+100\) covers it, rounded normals, anchor/height errors and dot products. The coordinate interval contraction uses the *minimum* of the other coordinate contribution; integer division widens by two more units. No endpoints are discarded as impossible merely because they are on a cut.

The three source half-plane **inward** signed slacks at \(z=(x,y)\) are \(y,\ (\sqrt3x-y)/2,\ h-(\sqrt3x+y)/2\). They, and the analogous four true square slacks, are 1-Lipschitz. To certify membership in a full compulsory source cap, test the minimum of those three and \(x-1\) or \(y-1\) after an inverse motion. At the bounded tested coordinates coefficient/truncation errors are much less than the additional allowances in the source, square, initial-image and stationary-patch tests. More explicitly, the recursive test is called only when \(e <D_0/3\), carries at most three new forward steps, and continues only from centers certified in \(S\). A new nominal center has norm \(<5D_0\) and its additional inverse test has norm \(<9D_0\), so the coefficient error \(<2\) grid units per unit coordinate and the final divisions are covered even by the smallest 70-unit guard. The arithmetical intermediate products fit signed 64-bit integers (the largest are the rotation numerators at most \(2D_0^3\)). The fail-closed cutoff exits nonzero if any leaf remains; it is not invoked in the final replay.

Four corner assignments and eight quadrant/determinant choices for each of the two motions give \(4\cdot8^2=256\) continuous boxes, each with six real variables. Compile with a C++17 compiler and execute the binary for all integer argument triples \(0\le a<4,\ 0\le b,c<8\). In lexicographic order its ten integer columns are \(a,b,c\), visited nodes, closed by translation bounds, first cap, returned cap, other geometry/marks, unresolved, maximum depth. Full replay gave
\[
\begin{array}{c|r}
\text{nodes}&44\,935\,796\\
\text{translation bounds}&2\,472\,242\\
\text{first cap}&9\,924\,384\\
\text{returned cap}&6\,172\,341\\
\text{other geometry/marks}&3\,899\,059\\
\text{unresolved}&0\\
\text{maximum depth}&39 .
\end{array}
\]
The four terminal counts sum to \(22\,468\,026=(44\,935\,796+256)/2\), a separate binary-tree check. The final source was run for all 256 boxes, not just substituted in the few that remained open in an earlier test. Impossible intersection of the two strata follows. Compactness then turns avoidance of the closed opposite side into positive distance for that core in any fixed realization. No uniform distance over all potential poses is asserted.