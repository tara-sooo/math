# Infinite closed-owner dynamics recur near triple contacts

**Paper theorem.** For each placement \(P\), let
\[
 T_P=A_{P,1}\cap A_{P,2}\cap A_{P,3},\qquad
 R_P=\{\text{true-rim signature breakpoints and host vertices}\},\qquad
 E_P=T_P\cup R_P.
\]
Here \(T_P\) is the **full closed triple contact**, not merely the triple bad set. The exact finite rim signature of closed owners is from R14/R15. Each \(E_P\) is compact, with at most four triple-contact components and finitely many added rim points.

In the three-non-Jordan regime, every infinite simple physical closed-owner path, and every D3 escaping germ path, visits any fixed neighborhood of \(E_S\sqcup E_T\) with uniformly bounded gaps. The constant depends on the instance and the neighborhood. In particular if all points of \(E_P\) have finite physical closed-owner orbit, then **every** physical closed-owner orbit is finite. No assumption that the triple-contact-free seams are locally connected is used. This strengthens the [R15 localization](../round-15/localized_escape.md), which used all closed bad sets in its exceptional carrier.

## 1. A two-owner guard without local connectivity

Work in either of the two tagged planes. At an interior frontier point \(x\notin T_P\), exactly two closed cores are present: if there were just one, the other two closed cores would have clearance, and the exact cover of a whole disk about \(x\) by the single core would make it an interior point of that core. If the two labels are \(i,j\), choose a small ball missing the third closed core and lying in the host interior. At **every point of the entering frontier \(F_{P,i}\)** in that ball, \(j\) is also present by the same clearing argument. This supplies a fixed partner and no ordinary-collar assumption is needed. At a point of an open straight shared-rim interval off \(R_P\) and \(T_P\), the two labels both contact the whole rim interval, and the third has clearance near the point. Inward points of the entering frontier again have the other owner by exact cover. At an exclusive rim point off the marks, the single core fills the inward half-neighborhood and no two-owner contact approaches it. These guards only claim behavior on the actual entering frontier, not any regularity of that frontier.

Fix \(\epsilon>0\). Let \(X_\epsilon\) be the true two-owner seam states at distance at least \(\epsilon\) from their \(E_P\), tagged by placement and entering label. This is compact: closedness preserves both incidences, and their limit cannot be a triple, a signature breakpoint, or an exclusive rim point. There is a uniform positive spatial guard for the same owner pair on nearby points of the entering frontier, by the finitely many tags and compactness. The guards extend to such nearby points even when they miss the specific distance cutoff. Taking the other owner and its actual placement isometry (or inverse) gives the unique physical successor within a two-owner state. The reversed traversal has the analogous unique predecessor, when defined. An actual two-probe directional path that has entered such a state must use that same continuation: the other owner carries the opposite sign of the probe difference, since a continuing internal directed state has no exterior charge.

## 2. Long safe blocks are periodic in their actual frames

Let \(K_n\subset X_\epsilon\) consist of central states of two-sided blocks of length \(2n+1\) staying in \(X_\epsilon\). This is a nested sequence of compact sets (the successor graph restricted to the compact safe sets is closed). Put \(K=\bigcap_n K_n\); the unique continuations make its points exactly the bi-infinite safe itineraries. Whenever two \(K\) states have the same tag and entering label and are closer than the uniform guard, their complete symbolic itineraries agree, because every matching move preserves distance. A finite cover of \(K\) shows that only finitely many such itineraries occur. The invertible shift permutes them, so each is periodic (including the placement tag).

Let \(H\) be the affine isometry of one period of a reference state. It has a bounded forward and backward orbit at that state. It cannot be a nonzero translation or glide reflection. If it is an irrational rotation and the reference point is not its center, iterating places a full circle in the closed entering frontier. If the reference point is its center, perturb it to a different nearby point of that same entering frontier. Such points exist since the frontier of the regular closed two-domain core is a nondegenerate continuum. The uniform guard and distance preservation keep the perturbed point on the same two-sided itinerary: it need not meet the prescribed distance cutoff itself. Its rotation orbit now again puts a full circle in the entering frontier. This is impossible: a Jordan circle in a two-domain frontier forces that core to be the corresponding closed Jordan disk, since its connected unbounded complement is outside the circle and its connected interior is inside. Thus every period is finite order and some number of repeated periods is the **identity actual affine map**.

A small neighborhood of each \(K\) state within its entering frontier follows that periodic word in both directions by the same guard. A simple physical path or an escaping framed germ path cannot enter such a neighborhood: repeating the word would repeat the physical state and actual frame, respectively. Compactness of the nested \(K_n\) implies that for some \(n\) every central state of a length-\(2n+1\) safe block belongs to one of these forbidden neighborhoods. If \(K\) is empty the \(K_n\) themselves eventually are empty. Consequently there is a uniform integer \(L_\epsilon\) such that every block of \(L_\epsilon\) internal vertices of either type of infinite path has a physical point within distance \(\epsilon\) of \(E_P\). Endpoints of a ray can be left out of this count.

At most three actual edge labels meet a point, so any infinite connected physical orbit has an infinite simple path (König's lemma applied to arbitrary long simple paths). A subsequence of visits to successively smaller neighborhoods has a limit in the compact \(E_S\sqcup E_T\). The [finite physical orbit disk lemma](../round-16/charged_orbit_infinite_bad.md) says no limit point of that infinite physical orbit can have a finite physical orbit of its own. Thus an infinite orbit forces an infinite-orbit point of \(E_P\). This proves the stated reduction. It does not resolve cases where some actual triple-contact or rim mark itself has an infinite orbit.

## 3. Affine line-capacity localization to the triple carrier

For a charged actual oriented affine-line orbit \(\mathcal O\), retain any D3 stationary germ law and its escaping endpoint masses \(m_\pm\). Let
\[
 C_{\epsilon,P}=\Bigl(\bigcup_iF_{P,i}\Bigr)
      \cap\{x:\operatorname{dist}(x,E_P)\le\epsilon\}.
\]
In the first \(N\) internal layers of each escaping ray at least \(\lfloor N/L_\epsilon\rfloor\) states lie in the corresponding carrier. The D3 layers of positive and negative escaping germs are pairwise disjoint in tagged base-configuration space and have the unchanged endpoint masses. Their marginals on the line orbit are dominated by arclength on the actual oriented line occurrences. It follows that
\[
   \liminf_N N^{-1}B_N(C_\epsilon)
       \ \ge\ (m_++m_-)/L_\epsilon
       \ \ge\ |\Delta(\mathcal O)|/L_\epsilon.
\]
In projected rank at most two this combines with the R11 upper bound to give
\[
 m_++m_-\le C_{\mathcal O} L_\epsilon
              \sum_P\operatorname{area}(C_{\epsilon,P}).
\]
Thus it suffices for balance that one such compact localized carrier be plane null or that the infimum of the product be zero. Positive seam area far from the **triple** carrier does not enter this sufficient condition. If the two complementary motions to label \(i\) have finite relative order \(q\), mark an \(i\)-edge within the next \(2q+1\) steps after each selected near-\(E\) visit and use a carrier enlarged by the corresponding finitely many actual transported copies of \(E\), with \(L_\epsilon+2q+1\) in place of \(L_\epsilon\). See the precise disjoint-block argument in R15. Neither version bounds \(L_\epsilon\) as \(\epsilon\downarrow0\).

## 4. Bad-only variant

For the graph using only actual bad-tag edges, replace the exceptional carrier by the **triple bad set**, without adding rim marks. Off it, every bad point has exactly two bad owners by R2. On a small neighborhood in the entering bad tag away from the triple set, its unique partner is constant: the third bad tag, a closed set, has clearance. At compact positive distance this is again a uniform guard; a perturbation off an irrational center is available within the entering bad set by its perfectness. The same finite-itinerary and full-circle argument proves bounded gaps near the triple bad set for every infinite simple bad-only path; it also forces an infinite bad-only orbit at one of its triple-bad limit points (the saturated disk argument works with closed bad tags in place of closed owners). This localizes the hypothesis of D7 NO-TRIPLE-ITINERARIES to the relevant persistent walks, rather than assuming no triples anywhere. Good-owner leakage prevents replacing the full closed triple carrier by the triple bad set in the closed-owner theorem.
