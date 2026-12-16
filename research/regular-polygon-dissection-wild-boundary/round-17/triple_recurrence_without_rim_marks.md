# Infinite physical orbits accumulate on an infinite-orbit triple contact

**Strengthening of [triple contact recurrence](triple_contact_recurrence.md).** The finitely many true-rim vertices and signature breakpoints can be omitted from the exceptional carrier. An infinite simple physical closed-owner path visits every fixed neighborhood of the **full closed triple contact alone** with uniformly bounded gaps. The same holds for arclength-generic D3 escaping paths. In particular an infinite physical closed-owner orbit has an actual closed triple point of infinite physical orbit in its topological closure. If there is no such triple point, all physical closed-owner orbits are finite, whether or not the bad sets are locally connected.

Write \(K_P=\bigcap_i A_{P,i}\), including any true-rim triple contacts. A nonterminal state in a nonbacktracking simple physical path has two distinct incident owner labels (a label followed back immediately would give a repeated point). A nonterminal D3 escaping state has two distinct active probe edges and therefore two closed owners. Off the full triple set these are exactly its two closed owners, including if it lies on a true rim. This formulation is why no local guard for an **arbitrary perturbation** toward an exclusive rim is required.

## Compact safe words and recurrence

Fix \(\epsilon>0\). Use tagged physical states \((P,x,i)\) indicating the entering label \(i\), where \(x\) has exactly two closed owners and distance at least \(\epsilon\) from \(K_P\). This is compact: for each pair take the compact intersection of those closed cores outside the open \(\epsilon\)-neighborhood of \(K_P\), and take their tagged union. An entering label selects a unique other label, so there is a unique next actual motion as long as the path continues at a two-owner state. The same holds for the reverse direction. On the tagged pair compacts the absent third owner has uniform positive clearance. Thus two sufficiently close **nonterminal** states with the same tag and entering label at points in this safety region have the same outgoing label. The matching actual isometry preserves their distance.

As in the preceding recurrence argument, centers of longer and longer two-sided safe blocks form nested compact sets, by closedness and the uniform absent-third clearance. Their intersection is the set \(Y\) of bi-infinite safe states. The uniform guard gives finitely many complete symbolic itineraries on \(Y\) by compactness. The invertible shift permutes them, so each is periodic (tag included). If \(Y\) is empty, there is already a uniform upper bound on lengths of safe blocks.

Otherwise fix a \(Y\)-state and its actual period map \(H\). Its orbit is bounded. Nonzero translations and glide reflections are impossible. Finite-order \(H\) repeats the actual affine frame. Irrational rotation \(H\) is possible for the **reference** point only if it is exactly its center: otherwise iterates of the reference point place a full circle in its closed carrying frontier, impossible for a non-Jordan two-domain core.

A sufficiently small tube in the incoming frontier about any \(Y\)-state is forbidden to **infinite continuing simple physical paths** and to generic escaping paths. To check this, compare an entering state of the path with the reference state. Their distance remains the same under all subsequent matching moves. Choose the tube smaller than half of \(\epsilon\) and the uniform clearance, so the nearby paths stay away from triple contact. They already have at least two owners by continuing infinitely; therefore there is no difficulty if their radius crosses a local rim signature change. At each step they have the same pair and follow the same label as the reference. If \(H\) has finite order, iterations repeat the frame or physical point. If \(H\) is irrational and the entered point is off its center, the resulting full circle in the carrying closed frontier is again impossible. If it is at the center, the physical point repeats forever. This is impossible for a simple physical path. It is also impossible for an escaping path with generic true-side root: as in R16 the actual stabilizer is finite at arclength-almost every such root (only a reflection in the side line can fix every point of that side). Repeated physical points at a fixed tag then cannot have infinitely many distinct actual frames.

The forbidden neighborhoods of \(Y\) and the nested compact-block argument imply a uniform \(L_\epsilon\): an infinite path of either stated kind cannot have \(L_\epsilon\) consecutive internal vertices outside the closed \(\epsilon\)-neighborhood of \(K_S\sqcup K_T\). Because the actual physical graph is locally finite, every infinite physical closed-owner orbit has a simple infinite ray; taking accumulating near-triple points gives a point of \(K_P\) in its closure. By the saturated finite-orbit disk lemma of R16, a distinct orbit cannot accumulate on a finite physical orbit. The resulting triple point therefore has infinite physical orbit.

## A corresponding capacity bound

For the D3 line law the arclength-generic root exclusion discards zero endpoint mass. The disjoint ray-layer argument applies unchanged using \(K_P\) rather than the previous carrier \(K_P\cup R_P\). With
\[
 Z_{\epsilon,P}=\left(\bigcup_iF_{P,i}\right)
                    \cap\{x:\operatorname{dist}(x,K_P)\le\epsilon\},
\]
one obtains
\[
 \liminf_N\frac{B_N(Z_\epsilon)}N
       \ge\frac{m_++m_-}{L_\epsilon}\ge\frac{|\Delta(\mathcal O)|}{L_\epsilon}.
\]
The same projected-rank and finite-complementary-pair consequences in the preceding note therefore hold with the smaller triple carrier. It remains an open issue how the return-gap factor depends on \(\epsilon\); a finite or plane-null triple set alone gives no rate bound from this argument.

The analogous bad-only statement has triple **bad** contact as carrier, with closed bad tags in the compact pairs. In particular the all-wild singleton-triple obstruction must put its infinite physical orbits into the closure of the orbit of a singleton full triple point, as verified by the explicit exchange; its lack of triple-bad contact on the periodic slit patches is not a contradiction, because the closed-owner graph there uses good leakage elsewhere.
