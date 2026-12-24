# Every genuine bad terminal has an actual bad-only route close to an opposite terminal

**Uniform localization, for a fixed witness.** In the unrestricted three-wild-core setting write \(B_{i,H}\) for the true closed bad set of material \(i\), \(B_H=\bigcup_i B_{i,H}\), \(Z_H=\bigcap_i B_{i,H}\), \(K_H=\bigcap_i A_{i,H}\). Define the opposite terminal set
\[
 E_T=B_T\cap(K_T\cup\partial T).
\]
A rim point of \(E_T\) has at least two bad owners, so an exclusive rim point is not included. For **each** \(x\in E_S=B_S\cap(K_S\cup\partial S)\), its single actual bad-only component has opposite-tag closure meeting \(E_T\). If that component is finite, the intersection is reached by a genuine finite **bad-only** word. If the component is physically infinite, the intersected target terminal itself has an infinite **physical bad-only** component. It is a limit, not necessarily a member, of the starting component. Interchange the two hosts throughout.

More strongly, for each \(\epsilon>0\), the number of bad moves needed to enter the \(\epsilon\)-neighborhood of \(E_T\) has a finite upper bound common to **all** \(x\in Z_S\). We give an explicit formula in terms of genuine separation distances of this particular witness. It is not a universal Hall-depth bound or a search on unguarded isometry words. \(E_T=\varnothing\) is impossible for a regular counterexample, as is a countable \(E_T\) whose every terminal has finite bad-only component. No restriction on the sizes of the source bad sets, angles or group ranks is used.

## 1. A nonnegative identity on every finite *physical* bad component

Let \(O=(O_S,O_T)\) be a nonempty finite actual bad component. Its vertices have bad degree two or three; parallel labelled edges count separately. Set \(z_v=\deg_b(v)-2={\bf1}_{Z}(v)\). At a degree-two site any additional full incidence is necessarily the third owner, good at the site; thus it is an actual full triple if present. An interior of a material cannot itself be a bad site.

Use the original supported fractional allocation of [R8](../ROUND-08.md), not the unsupported supposition that the original seam has area zero. Its densities \(p_{i,S}\) have sum \({\bf1}_S\) almost everywhere, are supported on the true \(A_{i,S}\), and their pushes \(p_{i,T}=p_{i,S}\circ f_i^{-1}\) have sum \({\bf1}_T\). Integrate on open balls of one common radius \(r\) at the finitely many sites. Choose it small enough that every closed guard absent at a site misses its ball and the polygon near a rim site is its actual sector. Write
\[
 D_v=1-\frac{|B(v,r)\cap H|}{\pi r^2},\qquad
 g_v(r)=\text{the normalized ball integral of the additional good density, or }0.
\]
\(D_v\) is zero at interior sites, one half at ordinary true sides and the actual exterior area fraction at true polygon corners. It does not depend on sufficiently small \(r\). Every original density on a bad edge has the same ball integral at its two endpoints because its actual isometry pairs the two balls. No chart expansion is necessary, even at a finite physical component with infinite realized marking holonomy. Summing the density equations and cancelling those bad edges gives
\[
 |O_S|-|O_T|-\sum_S D+\sum_T D=\sum_Sg-\sum_Tg .
\]
The equality of bad degree sums reads \(2|O_S|+\sum_Sz=2|O_T|+\sum_Tz\). Therefore
\[
 \boxed{\displaystyle\sum_{v\in O_S}\left(\frac{z_v}{2}+g_v(r)+D_v\right)
 =\sum_{v\in O_T}\left(\frac{z_v}{2}+g_v(r)+D_v\right).}       \tag{1}
\]
Each summand is nonnegative. One starting \(Z_S\) site gives at least \(1/2\). A two-bad triple with a green third gives strictly positive \(g_v(r)\): the open good material meets the ball in a nonempty open set on which only its own actual density is available. A bad rim site has \(D_v>0\). Thus any starting \(E_S\) site has positive charge, hence some actual target site is a three-bad point, a triple with an additional good owner, or a bad rim point. These are all in \(E_T\). Notice the **target** tag: a source green or source rim cannot absorb the starting positive charge. Counting a different frame at the same physical site as an extra vertex in (1) would be incorrect.

There is also a simple independent parity test: every finite bad component containing a three-bad site contains a *different physical* three-bad site (odd-valence handshaking). This second site is genuinely bad, but need not be in the other tag. Thus for a finite-bad arc a common word on a positive subarc can carry it to a different genuine three-bad occurrence: use the countable closed tests for word legality and triple-bad arrival, separating the two same-tag evaluations by at least \(1/j\), and Baire. The two terminal conclusions serve different purposes.

## 2. Quantitative tube expansion: no finiteness, holonomy or coherent arc required

If \(E_T\) is nonempty, fix \(\epsilon>0\). The compact bad sites at distance at least \(\epsilon\) from \(E_T\) fall into at most three compact pair strata
\[
 P_{ij}=\{y\in B_{i,T}\cap B_{j,T}:d(y,E_T)\ge\epsilon\}.
\]
Each is strictly inside the actual host and misses the *closed full core* \(A_{k,T}\) of the remaining name: a hit would be a full triple. Distinct nonempty pair strata are disjoint and positively separated. If \(E_T\) is empty use all bad sites and omit the distance test. If all strata are empty every first bad arrival already works. Otherwise choose \(0<\delta\le1\) smaller than one fifth of every relevant nonempty stratum's distance to the true rim and to its missing closed core, and of every distance between different nonempty strata. Terms with no instance are simply omitted.

From a specific \(x\in Z_S\) let \(S_k\) be the finite set of source sites reached in at most \(2k\) actual bad moves, and \(T_k\) the target sites reached in at most \(2k+1\). Write \(S_{k,i}=S_k\cap B_{i,S}\) and \(T_{k,i}=T_k\cap B_{i,T}\). For any set \(P\), \(P^\delta\) means its open Euclidean \(\delta\)-neighborhood, not a subset of a hypothetical labeled chart. On the original motions
\[
 f_i S_{k,i}\ \subset T_{k,i}, \qquad
 f_i^{-1} T_{k,i}\ \subset S_{k+1,i}.
\]
Suppose \(T_k\) still avoids the open \(\epsilon\)-neighborhood of \(E_T\), or the terminal is empty. Every point of \(S_k^\delta\) belongs to at least two of the three colored tubes, by choosing a nearby actual bad site. Every point of \(B(x,\delta)\) belongs to all three. At target each point of \(T_k^\delta\) lies in exactly two of the three tubes: all its nearby sites are in *one* pair stratum, with both named incidences. It is inside the host and the third *full* material is absent. Thus
\[
 2|S_k^\delta|+\pi\delta^2\ \le\ \sum_i|S_{k,i}^\delta|
 \ \le\ \sum_i|T_{k,i}^\delta|\ =\ 2|T_k^\delta|.              \tag{2}
\]
In addition, at each generic allocation point of \(T_k^\delta\) all possible density is on those two named edges. Either inverse image belongs to \(S_{k+1}^\delta\), since it is within \(\delta\) of the inverse of a corresponding actual \(T_k\) site. Integrating the two fractions, then changing variables on each true label and summing their source densities, gives
\[
                         |T_k^\delta|\ \le\ |S_{k+1}^\delta| .   \tag{3}
\]
The exceptional null set here is from the fractional allocation, not all frontiers. No tube is counted as being inside *source* by assumption; its available source mass is at most its Euclidean area, which suffices.

Equations (2)–(3) force \(|S_{k+1}^\delta|\ge |S_k^\delta|+\pi\delta^2/2\) for each successive avoidance layer. All these sets are contained in \(S^\delta\), of finite area. In particular
\[
                   2\left\lceil\frac{2|S^\delta|}{\pi\delta^2}\right\rceil+1
\]
bad moves suffice to get some **actual** opposite site in \(E_T^\epsilon\) from every \(x\in Z_S\), if \(E_T\ne\varnothing\). If \(E_T=\varnothing\) this unbounded growth contradiction rules out even one \(x\in Z_S\). The separation and bound are witness- and proximity-dependent. Shrinking \(\epsilon\) need not leave any fixed word, or any actual arrival *at* a terminal in an infinite component.

**The same conclusion for a two-bad green or rim root.** If \(x\in E_S\) has only two bad labels, (2) still gives \(|T_k^\delta|\ge |S_k^\delta|\), without its extra disk. At a green triple let \(h\) be the good third. Shrink \(\delta\) also to be less than one third of \(d(x,B_{h,S})\) if that bad guard is nonempty. The fixed set \(B(x,\delta)\cap U_{h,S}\) has positive area \(c_x\) because \(x\) is in the closure of that genuine open material. No source mass there can be used in (3): if the used name is not \(h\), it has density zero on \(U_h\); if the name is \(h\), its inverse resources are confined to \(S_{k+1,h}^\delta\), which misses that ball by the additional clearance. Thus \(|T_k^\delta|\le|S_{k+1}^\delta|-c_x\). At a bad rim site use the same inequality with \(c_x=|B(x,\delta)\setminus S|>0\): the deleted resource is outside the true host. For a convex polygon \(c_x\ge\pi\delta^2/2\) on its rim by any supporting half-plane. The growth and finite-time contradiction follow, replacing \(\pi\delta^2/2\) by \(c_x\) where appropriate. This enhancement is due to the independent auditor.

For green roots the bound is uniform on any compact set of genuine green sites of a fixed third name \(h\): positive distance from \(B_{h,S}\) and continuity of the area of a translated fixed-radius ball intersected with \(U_{h,S}\) give a common positive minimum there. No uniform lower green density is asserted as a good root tends to a three-bad point. The original uniform bound for all three-bad roots, and the rim bound, require no green clearance.

By compactness, one and the same rooted physical component has some point \(p\in E_T\) in its opposite closure. In the infinite case \(p\) cannot be in a finite bad-only component: at the finitely many sites of a finite component, take equal disjoint small balls missing every absent **closed bad** guard. The simultaneous collection is bad-saturated wherever an actual bad edge is available, since the isometry sends a ball to the paired ball. These neighborhoods can be arbitrarily small. Another fixed component meeting one collection must be entirely in it. If the given infinite component accumulated on \(p\), it would be in all such collections and hence in the finite set of centres, impossible. This is the [R17 barrier](../round-17/whole_carrier_mismatch.md) with the closed bad guards, not a claim about all components near a finite point uniformly.

## 3. Consequences for genuine green exits and actual bad infinity

* If \(E_T=\varnothing\), then \(Z_T=\varnothing\) too and §2 forces \(Z_S=\varnothing\). More generally suppose \(E_T\) is countable and every one of its sites has finite actual bad component. The infinite alternative of §2 is impossible, and §1 places each \(x\in Z_S\) in a component containing an actual member of \(E_T\). A countable union of finite components is countable. Also \(Z_T\subset E_T\) is countable. The [all-counts unavoidable continuum theorem](all_regular_pairs_require_a_nondegenerate_triple_bad_continuum.md) contradicts this result. Thus this entire configuration is excluded, for all side counts and all three motions.
* Even if many opposite terminals have infinite bad components, every finite-bad source threefold root is in the countable union of **actual bad-word preimages of \(E_T\)**, not of unspecified source good walls. Suppose \(E_T\) lies in finitely or countably many closed straight segments and points, e.g. \(K_T\) finite or a finite polygonal tree (the true rim already is polygonal). On any compact arc \(J\subset Z_S\) containing no positive straight subarc the finite physical bad roots are meagre: each actual word with one of these particular targets has closed domain and its preimage is in a straight line or is a point. Consequently \(J\) lies in the closed bad-framed infinite locus. Exceptional sites with infinite framed but finite physical bad component are relatively discrete there (the two-centre argument of [49677c70](arc_free_badness_in_finite_frame_windows_and_actual_quotient_surgery.md)); shorten to a nondegenerate subarc avoiding their closure. This gives an entire original arc of physically infinite **bad-only** points, with no condition on good exits on the source side. If \(E_T\) itself is countable, the same result holds for *every* source \(Z\)-arc, including straight ones.
* For a supplied compact arc all of whose bad components are finite, the closed word paths to \(E_T\) cover it. Baire gives one genuine bad-only word taking an entire positive subarc into \(E_T\). If a nondegenerate arc-free compact \(C\subset Z_S\) is used instead, \(C\cap L^b\) is zero-dimensional by [49677c70](arc_free_badness_in_finite_frame_windows_and_actual_quotient_surgery.md), since \(L^b\subset L\). On any nonempty relatively open portion one can thus start in a bounded-bad window and apply Baire and boundary bumping. A nondegenerate arc-free subcontinuum cannot be sent rigidly into a polygon side or into a local Jordan wall. Split the arrival tests into true rim sides, \(Z_T\), and compact subcharts of the good part of \(K_T\), a countable cover (each good frontier is locally a Jordan line). Only \(Z_T\) can receive a relatively open subcontinuum. Thus the [arc-free transfer](segment_free_word_guards_are_helly_and_arc_free_triples_have_a_null_transport_cover.md) has a **bad-only** transfer on such a subbody when the root is genuinely three-bad. No single word for the entire original continuum is asserted.

The result does not bound the number of visits to \(Z_S\), make every opposite terminal simultaneously three-bad, or exclude unrestricted opposite-terminal recurrence. The completely solved triangle-versus-\(m\ge5\) subcase is not reopened here.