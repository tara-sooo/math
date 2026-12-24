# A finite boundary-chain decomposition on the three original motions

In the [finite saturated skeleton theorem](finite_saturated_seam_skeleton_contains_all_infinite_components.md) let \(\Gamma_H\) be the actual saturation of the two true rims and triples, in the tag \(H\in\{S,T\}\). On **each of the three original material motions** there exists a finite signed boundary chain:
\[
 J_i^H\in C^{\rm arc}_1(\Gamma_H;\tfrac12\mathbb Z),\qquad
 \sum_{i=1}^3 J_i^H=[\partial H]_{\rm ccw},\qquad
 J_i^T=\det(Q_i)\,(f_i)_\#J_i^S,\quad i=1,2,3.                    \tag{1}
\]
Here \(f_i\) is the original source-to-target Euclidean isometry and \(Q_i\) its linear part. The arcs supporting \(J_i^H\) lie in the **actual closed material** \(A_i^H\). An arc chain is formal addition of finitely many oriented embedded compact arcs, modulo orientation reversal and finite subdivision; no integration or arclength along an arc is meant. The result applies even when the true triple arcs are not rectifiable. If \(\Gamma\) is polygonal the chains can all be taken on finitely many straight segments. The individual \(J_i\) are not asserted to be cycles. We do not infer an allocation by regions by artificially closing them.

The triangle–square hypotheses supplying the finite skeleton are: neither threefold closed-bad set \(Z_H\) contains a nondegenerate continuum, and every singleton true triple \(K_H\), if present, has finite full actual component. In particular both nonsingleton triples, and separately the pure tripod with finite \(Z_H\), are covered. The construction really uses only a finite embedded graph in the true seams, containing the true rims and saturated for the three actual labels, with the regular-bank property checked below. It does not require a finite-index angular group, finite full components on the graph, boundary regularity of the cores, or null boundaries.

## 1. Finite bank lists and the weight assigned to a launch

Take the finite graph in each host, including all its vertices and the true host vertices in the subdivision. For each compact arc edge (subdivide a loop edge if needed), slit along the whole arc. The [R16 finite slit trace theorem, §§2–3](../round-16/slit_contact_dynamics.md) says that the contacting sets on either bank, for each open material and for the exterior, consist of finitely many closed intervals and points. Add their finitely many ends and isolated contacts. At ordinary points of the resulting edges the list on each topological bank is constant: a listed open approaches the point from within that side in every sufficiently small slit chart. R16 uses connected open colours and the true planar domains, not Jordan boundaries for the closed materials. The assertion also applies to edges that came from intermediate prefixes of closed physical words and to auxiliary branch marks. Discarding finitely many points in a chain construction does not discard any nonzero arc: the chain uses the closures of the resulting open arcs.

Every ordinary bank has at most **two material** contacts. At an open-host site with at most two closed owners this is automatic. If it has three, it lies on \(K_H\), and, after including the true-triple ends as vertices, is an ordinary point of its arc with the unique good third occupying an entire open bank. The other two materials can approach only on the opposite bank. The whole local triple arc is a germ of \(\Gamma_H\); away from the vertices there is no crossing branch of the skeleton at that site. On the true rims \(K_H\) is absent and the outer bank is exterior only. An ordinary bank inside a host has at least one material by density of the three open colours. More explicitly, a contact of a unique material \(i\) on such a bank implies that \(U_i\) fills a small open half-neighborhood there: all other finitely many opens are absent near the point on that side, and regular closedness and density imply the assertion. Conversely a bank filled by \(U_i\) has no other material contact.

Assign a weight \(p_i\) on each of these ordinary banks: zero if \(U_i\) does not approach, one if \(U_i\) fills that bank near the point, and \(1/2\) if \(U_i\) approaches but does not fill it. The last case is exactly two material contacts and is assigned to both. On the exterior all three values are zero. Thus \(\sum_i p_i=1\) on every bank inside the host and \(0\) on the exterior. These formal fractions are **not densities of the original materials**. Their utility is that each of the conditions defining \(p_i\) uses only \(U_i\) and that single indicated local arc bank (absence, fullness, or approach without fullness).

## 2. The three equalities and their finite subdivisions

Orient an edge \(e\) arbitrarily; let \(e_L,e_R\) be its planar left and right banks respectively. Put
\[
        J_i^H=\sum_e\big(p_i(e_L)-p_i(e_R)\big)[e].
\]
Reversing the arbitrary orientation also reverses the coefficient. Every interior edge cancels when summing over \(i\), whereas the true rim contributes one on its counterclockwise orientation, including across genuine rim switches by concatenating the subdivisions. This gives the first equality in (1).

For the second equality note the *exact* named-material correspondence
\[
                 f_i\big(A_i^S\cap\Gamma_S\big)=A_i^T\cap\Gamma_T.
\]
This is the two-sided physical saturation and the bijection on the original material, not the assertion that \(f_i\) maps the graph of an entire tag onto the opposite graph. Each of these named subsets is itself a finite subgraph plus possible isolated points, since on each of the finitely many graph edges its trace is the union of finitely many bank contacts and their endpoints. A point touching only through an arc tip or branch can be included as a vertex. Every nonzero arc of \(J_i\) is in this subset. Compare subdivisions **for this one material alone**, by taking the common refinement at the images/preimages of the finitely many vertex or bank marks relevant to it. On each resulting ordinary \(i\)-edge the image arc and the counterpart arc have the same germ at every ordinary point. If necessary use one more subdivision to distinguish the tips of arcs; a common subarc of two refinements in the same embedded graph causes no new infinite intersections. Isometry maps absence, fullness and approach without fullness of \(U_i\) on one bank to the identical property on the transported bank. Therefore the coefficients of these oriented arc chains agree on image-oriented edges for a direct isometry and are opposite for an orientation-reversing isometry. The inverse argument treats all target edges, and proves (1).

The refinements just described are a one-step comparison for each equality in (1); they need **not** form a subdivision invariant under the group, nor under all first-return words. In particular no assertion about the termination of repeated interval-exchange subdivision entered the argument. Isolated points make no 1-chain contribution, but the genuine endpoints of intervals are retained for any endpoint valuation.

## 3. The finite endpoint defect on actual labels

Writing \(c_i^H=\partial J_i^H\) gives finitely supported half-integer weights at true seam sites:
\[
 \sum_i c_i^H=0,\qquad c_i^T=\det(Q_i)\,(f_i)_\#c_i^S,\qquad
       \sum_xc_i^H(x)=0.                                           \tag{2}
\]
The signs in (1)–(2) are part of the assertion for mirrors and glides. By subdivision invariance and linearity any oriented-arc valuation defined on these finite chains may be applied to (1), even if it uses endpoint data; no prior vanishing of \(c_i\) is needed. For straight arcs this includes the single-segment endpoint differences used in the [R34 endpoint-flag theorem](../round-34/endpoint_flag_moment_and_infinite_corners.md). In particular the finite-\(Z\) negative-embedding angular exclusion is **already a consequence of [R35](../round-35/finite_boundary_matching.md)**, even without requiring polygonal triples; it is not claimed as a new numerical exclusion here.

For a precise finite network interpretation, double every tagged physical site in the finite support of the nonzero \(c_i\) with a plane-orientation sign \(s\in\{\pm1\}\). For each nonzero \(c_i^S(x)\) join \((S,x,s)\) to \((T,f_ix,s\det Q_i)\), giving this source-to-target directed edge the signed integer coefficient \(2s\,c_i^S(x)\). The incident sum of *oriented* coefficients at every vertex is zero by (2). The result is a finite integral circulation on **actual** edges, hence a finite sum of closed directed cycles after reversing negative edges and expanding multiplicities. Such cycles may coexist with other actual edges of zero charge, so a participating centre need not have finite full physical component. The possibility that individual \(c_i\) are nonzero is genuine as a logical distinction: (1) is presently a decomposition by finite signed boundary chains, not a proof that each chain bounds a region belonging to that motion.

The improvement over a multiword rim pairing is the decomposition on the **three given motion maps separately**, with support inside their real closed labels, local half-weights on the real banks, and the signed finite support in (2). The construction is entirely on the finite physical skeleton and leaves possible wild fronts in its complement untouched.
