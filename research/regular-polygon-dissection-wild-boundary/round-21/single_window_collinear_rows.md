# A single-window collinear exchange cannot support a positive-area infinity locus

**Classical same-host restriction, at any host width.** Use the exact same-rectangle, fixed plus two opposite horizontal translations of [the narrow-width note](narrow_collinear_same_host.md); let \(L=a+b\) and \(C=A_2\cup A_3\) be the common moved union. Suppose that all nonempty horizontal sections \(C_y\) are intervals \([p(y),q(y)]\), and that \(q(y)-p(y)=L\) at every height interior to the active projection where both endpoint functions are continuous. Then every physical orbit at an interior active height is finite. All infinite physical (hence bad-only) orbit points lie on at most two horizontal lines. This is a single-window hypothesis, not a result for all wide same hosts.

## 1. Recover the boundary-height rows from generic canonical rows

The vertical projections of the two moved closed cores coincide: at any fixed height, if just one is nonempty, the exact equality of the moved union before and after motion would identify a nonempty bounded compact subset of that row with its translate by \(a\) or \(-b\), impossible. Their common projection \(Y\) is a closed interval because each core is connected. Regular closure and continuity of projection show each nonempty open core has vertical projection \(\operatorname{int}Y\): the projection of the open connected set is an open interval, and its closure is the vertical projection of its compact closure.

By compactness of \(C\), its left endpoint function \(p\) on \(\operatorname{int}Y\) is lower semicontinuous and its right endpoint \(q\) is upper semicontinuous. They are bounded Baire-one functions, so their common continuity set \(D\) is dense there. At a \(D\)-height the width is exactly \(L\), and between the end coordinates each residue modulo \(L\) has one available physical lift in this moved interval. A point in the left open portion of width \(b\) has only the \(+a\) moved output within the common interval; a point in the right open portion of width \(a\) has only the \(-b\) moved output. The two source moved traces therefore include the canonical intervals \([p,p+b]\) and \([p+b,p+L]\). Their target order is reversed, with traces \([p+a,p+L]\) and \([p,p+a]\), respectively. Endpoint clearance and continuity give no additional moved positions: for instance if label 2 at the right endpoint could occur, its prescribed translated output would be outside the moved interval. The fixed trace is contained in \([0,p]\cup[p+L,W]\) by continuity of the interval endpoints there, because the open interior of \(C\) cannot contain a point of \(A_1\). This use of closed traces does not give the fixed owner any spurious mass inside a window.

At a height \(y\) interior to \(Y\), let \(P_y\) be the compact cluster set of \(p(y')\) along \(D\)-heights \(y'\to y\), and \(u=\min P_y,\ v=\max P_y\). Every point of every closed owner at height \(y\) is a limit of points in that owner's open interior with heights in \(D\): approximate by its ambient interior and use small open rectangles and density of \(D\). Conversely limits of any of its actual canonical row points belong to the correct closed owner. Thus the moved owners' closed traces on \(y\) are exactly the unions of the corresponding canonical intervals for \(p\in P_y\), and the fixed owner on that row is contained in \([0,v]\cup[u+L,W]\). The same containment holds in the target. This argument works when the endpoint functions are highly discontinuous on a fat Cantor set.

## 2. Two open corridors force subcritical sweep and finite paths

At every \(y\in\operatorname{int}Y\), choose an open interior point of each of the two moved owners. Each has a small open rectangle about it in the designated core. The same nondegenerate horizontal subinterval of that rectangle must therefore belong to its respective canonical moved interval for all nearby \(D\)-heights. Passing to all \(p\in P_y\) gives
\[
                    v-u<b\quad\text{and}\quad v-u<a.
\]
The inequalities are strict because the rectangle's horizontal width is positive. In particular the unions of the moved intervals overlap along their ranges, and the only positions with two possible labels in the row are three disjoint sweep intervals. In the source they are
\[
        I_0=[u,v]\ (12), \qquad I_b=[u+b,v+b]\ (23),\qquad
        I_L=[u+L,v+L]\ (13).
\]
In the target they are \(I_0\ (13), I_a=[u+a,v+a]\ (23), I_L\ (12)\). Here parentheses give the full allowed pairs, some fixed-label incidences possibly being absent at extreme host endpoints. Outside all these intervals a point has a unique allowed owner. The six allowed edges around each common parameter \(r\in[0,v-u]\) are
\[
 (S,u+r)\xrightarrow{2}(T,u+a+r)
 \xrightarrow{3^{-1}}(S,u+L+r)
 \xrightarrow{1}(T,u+L+r)
 \xrightarrow{2^{-1}}(S,u+b+r)
 \xrightarrow{3}(T,u+r)
 \xrightarrow{1^{-1}}(S,u+r).
\]
All positions in an allowed pair are already accounted for by these exact cycles. Because the actual owner graph only removes allowed edges rather than adds others, it has finite components there; points with a unique owner away from the cycles have finite two-vertex components. This also covers zero sweep width. Outside \(Y\) only the fixed label is available. Thus the two endpoint heights of \(Y\) are the only possible exceptional rows. At an endpoint one or both open vertical corridors can fail, consistent with the [Round 17 single bad-row example](../round-17/sliding_exchange_bad_orbits.md).

In a possible wide-host countermodel with positive-area infinite physical orbits, some genuine multiple active lifts or disconnected moved-union sections at generic heights are necessary. Oscillating a single interval, however irregular its Cantor transitions, does not suffice under the stated single-window premise.
