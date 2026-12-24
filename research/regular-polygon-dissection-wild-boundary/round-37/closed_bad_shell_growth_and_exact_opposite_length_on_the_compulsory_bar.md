# A sharp closed-bad shell budget, with an opposite-length test on the obligatory rim-to-triple bar

This note counts **physically distinct sites reached using only the closed bad edges**, not full owners, limiting motions or frame multiplicities. It complements [the full-owner gauge-shell theorem](full_triple_charge_on_arbitrary_gauge_shells_and_measured_signature_matching.md) and [the opposite-terminal return for each bad component](all_bad_terminals_reach_the_opposite_true_terminal_neighborhood.md). The second theorem includes finite actual routes into each specified neighborhood even when the exact target belongs only to a closure. Here the question is different: how much *exactly visited opposite terminal length* can be missing, and what price does that exact deficit impose at every finite bad depth?

The general result is for any of the regular hosts in the three-core reduction. For triangle–square the [exclusive-rim to good-triple interval theorem](an_exclusive_rim_interval_reaches_a_good_straight_triple_in_every_triangle_square_witness.md) supplies a positive straight seed in the **original witness**, for every pose. Write \(S\) for the tag of this seed when applying the estimates, whether it is the triangle or the square. The exclusive true-rim journey supplying it is a full, good journey; the continuation in this note uses only bad names, not a reversal down that initial good edge. Nothing asserts that every such continuation eventually closes on a terminal.

## 1. Edge weights and exact physical domains

Use the three genuine material isometries \(f_i\), all signs allowed. Let \(B_{i,H}\) be the closed bad set of the named material, \(B_H=\bigcup_i B_{i,H}\), \(Z_H=\bigcap_i B_{i,H}\), \(K_H\) its full triple, and \(E_H=B_H\cap(K_H\cup\partial H)\) its bad terminals. Every \(x\in B_H\) has bad degree \(d_H(x)=2\) or \(3\), with \(d_H-2=1_{Z_H}\). The original [supported fractional measures](../ROUND-08.md) \(\mu_i^H\), summing to host area and paired by the actual \(f_i\), are used even when a wild wall has positive area. Put
\[
 p_{i,r}^H(x)=\mu_i^H(B_r(x))/(\pi r^2),\qquad
        a_{i,r}^H(x)=\tfrac12-p_{i,r}^H(x)
        \quad\text{on the genuine bad guard }B_{i,H}.
\]
At each positive radius these weights match exactly across the corresponding bad edge. Set \(D_H=0\) in the true host interior and \(D_H=1-\alpha_H(x)/(2\pi)\) on the rim, with \(\alpha=\pi\) on ordinary sides. For \(x\in B_H\) define
\[
 G_{H,r}(x)=\sum_{i:x\notin B_{i,H}} p_{i,r}^H(x).
\]
There is at most one term; if its closed core is absent at \(x\), it vanishes at all sufficiently small radii. For definiteness take \(r=2^{-n}\downarrow0\) and write
\[
 q_H^-=\tfrac12 1_{Z_H}+D_H+\liminf_n G_{H,2^{-n}},
 \qquad
 q_H^+=\tfrac12 1_{Z_H}+D_H+\limsup_n G_{H,2^{-n}} .
\]
These nonnegative bounded Borel functions on the bad sites vanish away from \(E_H\). Exactly, \(\sum_{i:x\in B_i}a_{i,r}=d_H/2-\sum_i p_{i,r}+G_{H,r}\); for small radii at a fixed site \(\sum_i p_{i,r}=1-D_H(x)\). Thus \(q_H^\pm\) are the lower and upper limits of the sum over its bad incidences. A simple geometric upper budget on \(B_H\) is \(D_H+\tfrac12 1_{Z_H}+1_{K_H\setminus Z_H}\). No convergence assumption on a third green density is needed. The pointwise *finite-component* identity at small \(r\), and the actual positivity of a green exit even if its asymptotic density is zero, are proved in [the opposite-terminal theorem, §1](all_bad_terminals_reach_the_opposite_true_terminal_neighborhood.md).

Crucially, a subset \(J\) of the bad incidences at a single site has
\[
                       \sum_{i\in J} a_{i,r}\ge -\tfrac12.
\]
For \(J\ne\varnothing\), use \(|J|/2-\sum_{i\in J}p_{i,r}\ge |J|/2-1\). The empty sum is zero. At a true rim site all negative parts of such sums tend to zero because the total host fraction is at most \(1/2\) (convex hosts). The capacity \(1/2\) cannot be lowered as a pointwise partial-sum bound just from the density and support constraints.

## 2. The genuine bad-only shell theorem

Let \(\nu=\mathcal H^h\) be any isometry-invariant Hausdorff gauge, treating tags separately. It is enough that the Borel measure in question respects these actual named movements on the measured eligible sets. Start at a Borel seed \(J\subset B_S\) of finite measure, and let \(W_N\) be the sites physically reachable from \(J\) with at most \(N\) genuine bad edges, including the empty word. Let \(W=\bigcup_N W_N\). Each \(W_N\) is a finite-measure Borel set, since each of finitely many words takes an eligible Borel part of \(J\) by an isometry. Compact seeds give compact finite-depth sets. The reachable family is sigma-finite even for a gauge not sigma-finite on the whole plane.

For every \(N\ge0\) one has the **finite-depth** bound
\[
\begin{split}
 \tfrac12\,\nu\big((W_{N+1}\setminus W_N)\cap
                 \{\text{true interior bad sites}\}\big)
 \ \ge\ 
 \int_{W_N\cap S}q_S^-\,d\nu-\int_{W_{N+1}\cap T}q_T^+\,d\nu .
                                                        \tag{1}
\end{split}
\]
In particular if \(\delta=\int_J q_S^-\,d\nu-\int_{W\cap T}q_T^+\,d\nu>0\), each new shell contains at least \(2\delta\) in this gauge of genuinely new true-interior sites on **physically infinite bad-only components**.

Proof: integrate all bad incidence weights on \(W_N\), with source sign \(+\) and target sign \(-\). Internal labelled edges cancel, including parallel physical incidences when names differ. Now subtract all the target incidence weights on the new shell. What remains on the new shell is (i) at a new target, minus the sum of the incidences not coming back to the old source; (ii) at a new source, minus the sum coming back to the old target. Neither type can contribute more than \(1/2\); the positive parts tend to zero on the rim. At old source sites the liminf of the summed weights is \(q_S^-\), and at all subtracted target sites the limsup is \(q_T^+\). All sets at this depth have finite measure and all weights are uniformly bounded. Fatou's inequalities on these finite sets yield (1); it is not necessary to find an individual density limit on an uncountable singular set.

For removal of finite components restrict the saturation first to components with exactly \(j\) physical sites. This is a Borel invariant restriction of \(W\), is contained in \(W_{j-1}\), and has finite gauge measure. Cancellation of all edges there shows \(\int q_S^-\le\int q_T^+\) on that entire restricted saturation, hence also with the smaller positive source integral on \(J\) in place of the whole source integral. Sum over \(j\). The seed restricted to infinite physical bad-only components still has deficit at least \(\delta\) against its *own* target saturation. Apply (1) there. These restricted shells are precisely the corresponding part of the old shells, by invariance of a component. No assertion about all individual shell sites being infinite is required. Finitely many sites with many different marking frames have not been counted as infinitely many sites.

## 3. In triangle–square the genuine length of the opposite terminals is the exact currency

Let \(J\) be a closed nondegenerate subsegment in the relative interior of the compulsory good full-triple straight interval, of length \(L\). It is reached in its entirety by a single true full word from an exclusive true-rim interval. On \(J\) there are exactly two bad labels and the good third occupies a genuine halfdisk. Therefore \(q_S^-=q_S^+=1/2\) on \(J\). The two available initial bad edges are the *other* names. We allow all bad continuations, not an arbitrary preselected one of the two.

Each \(W_N\) is now a finite union of closed straight segments and points. Indeed on any genuine compact passing seam arc \(I\), the bad trace \(I\cap B_i\) has at most twelve connected components, and the full-core and true-rim traces also have finitely many. These are the [slit-guard bounds, R16 §§2–3](../round-16/slit_contact_dynamics.md); see also [their exact finite-word use](arc_saturated_good_sheaf_and_physical_bad_matching.md). Induct along each guarded word and then use rigid motion. The same finite trace test applies to the terminal predicate \(E_H\).

For \(\mathcal H^1\)-almost every visited point, in either tag,
\[
                q_H^-=q_H^+=\tfrac12\,1_{E_H}.                       \tag{2}
\]
To verify this on a nondegenerate visited segment, split by the three full owner and three closed-bad predicates, true rim contacts and polygon corners. This is a finite arc subdivision. Its finite endpoints can be discarded for length. A visited interior three-bad point contributes \(1/2\) exactly. At an internal full triple subinterval with two bad and one good, the **actual** good wall contains that straight subinterval. In a Jordan chart about any interior point of it the whole good frontier germ is that straight line. Its open material fills one halfdisk; the supported green fractional density is one on that open half and zero in the other open half, so its local average equals \(1/2\). At an ordinary bad rim site there is *no* triple in either tag of triangle–square; it has two bad owners and a missing third, so \(D_H=1/2\) is its sole charge. An interior bad pair with no third has charge zero. Countably many finite words suffice for (2) on \(W\) simultaneously. The half coefficient at a good terminal is not a convention for counting its incidence; it comes from a real Euclidean halfdisk.

Writing \(\ell\) for physical arclength and listing each site only once, (1) gives, at every depth,
\[
 \ell\big((W_{N+1}\setminus W_N)\cap\{\mathrm{int.\ bad}\}\big)
  \ \ge\  \ell(W_N\cap E_S)-\ell(W_{N+1}\cap E_T).                   \tag{3}
\]
In particular let \(M_T=\ell(W\cap E_T)\), which may be infinite. If \(M_T<L\), put \(\Delta=L-M_T>0\). **Each shell of each parity, separately, has at least \(\Delta\) fresh interior length on physically infinite bad-only components.** Starting in \(S\), the shells of odd distance belong entirely to \(T\), those of even distance entirely to \(S\). Through depth \(2k\) each tag has at least \(k\Delta\) newly visited bad length, including neither multiplicities nor repeated lines counted by words. A true line has at most \(\operatorname{diam}(H)\) length inside \(H\); thus at least \(k\Delta/\operatorname{diam}(H)\) different tagged supporting lines are needed in **each** host through depth \(2k\). Formally the physically finite subset removed need not itself be an arc; it lies in the finitely many literal closed segment guards at that depth, so the same supporting-line count applies.

Thus if the bad continuation from this bar in even **one** of the tags has finite total length, or is carried by finitely many lines, the opposite genuinely *visited* terminal length is at least \(L\). For every \(\eta>0\) some finite depth already visits more than \(L-\eta\) of it (when \(\eta<L\)). Each visited interval lies in the opposite full triple or in the opposite genuinely bad shared rim. Positive total length entails at least one **nontrivial subsegment carried into that opposite terminal by a single actual bad-only word**. The opposite length may be distributed among several physical intervals and words. We do not assert that a single word carries length \(L\), nor that the initial good and final bad words comprise an indefinitely extendible common itinerary.

If **no** bad-only word takes a nondegenerate subsegment of \(J\) exactly into the opposite \(E_T\), then \(W\cap E_T\) is at most countable by the finite trace subdivision at each fixed word. Hence \(M_T=0\), and the new length at each step is at least the entire initial \(L\). In fact all but countably many roots of \(J\) have physically infinite bad components: every finite physical bad component of such a root actually hits \(E_T\), by [the per-component positive charge](all_bad_terminals_reach_the_opposite_true_terminal_neighborhood.md#1-a-nonnegative-identity-on-every-finite-physical-bad-component). Each of countably many actual words with one of those countably many target points has at most one preimage. The linear number-of-lines obstruction just obtained is not a prohibition of an infinite family of parallel supporting lines, nor of arbitrarily short pieces on each new line.

There is an exact matching assertion on the finite component part. For length-almost every root in \(W\), all sites of its component avoid the exceptional points in (2): remove the countable exceptional set on all word images and its countable bad-word saturation. On every remaining *finite* component the small-ball identity gives
\[
           \#(O\cap E_S)=\#(O\cap E_T).
\]
In particular if almost every root of \(J\) is on a finite bad component there is a length-preserving injection, off a null set, from \(J\) into the genuinely visited opposite \(E_T\) by countably many bad-only rigid word pieces. Order the finitely many charged sites in a component in each tag by their physical coordinates and pair by equal index. These finite lists, the resulting matching, and the shortest then lexicographically first words realizing each pair are Borel on the cardinality strata (one may equivalently enumerate the countable word images and use finite comparisons). Split by the chosen word. On each part the map is an actual isometry, and the paired physical targets are distinct. Neither the degree nor possible holonomy of the full-owner component is relevant.

## 4. Exact length and approximate opposite visits are distinct

There is no escape from the *neighborhood* of the opposite terminals even if their exactly visited length vanishes. For every \(\epsilon>0\) the [quantitative opposite-terminal theorem, §2](all_bad_terminals_reach_the_opposite_true_terminal_neighborhood.md) gives a uniform finite depth for the present compact inner good bar: the green name is fixed, is at positive distance from its bad set, and occupies an actual halfdisk locally along the bar. This assertion is about the same bad-only continuation, not the already known good route back to the exclusive rim. A useful strengthened formulation for a straight seed is finite packetwise coverage: for each \(\epsilon\), apart from finitely many cuts the *entire* bar splits into finitely many subintervals, each sent by one named true bad word into the \(\epsilon\)-neighborhood of \(E_T\).

Indeed use the bound for \(\epsilon/2\), take all words up to that length, and split at the finitely many endpoints of their actual eligible subdomains on \(J\). Add a finite ordinary metric partition of mesh less than \(\epsilon/2\). At one point of each open cell some word attains the \(\epsilon/2\)-neighborhood. The entire cell is eligible for that word. Rigid motion and the 1-Lipschitz distance function give the claimed \(\epsilon\)-neighborhood for its whole image. Individual cut points also admit a word, possibly a different one. This does not show a common bounded depth as \(\epsilon\downarrow0\). If no positive *exact* opposite interval is hit by any word, then at each fixed depth only finitely many roots can reach the exact opposite set. On a compact part of the seed avoiding these roots, the finitely many compact eligible word images are at positive distance from that set. Hence visits arbitrarily close there genuinely require increasing depths, while (3) simultaneously forces new honest bad length. No part of this alternative establishes the unrestricted lower bound by itself.

## 5. The rectifiable formula for every pair of polygons; a genuine gauge dichotomy without rectifiability

Neither the straightness of the initial bar nor the absence of rim triples is necessary for the exact arclength weights, provided double rim/triple incidences are counted twice. For any of the regular polygon pairs under study take a compact **rectifiable** genuine bad seam arc as seed (or a finite union of such arcs). On its entire bad-word saturation one has
\[
                2q_H^-=2q_H^+
                    =1_{K_H}+1_{\partial H}\qquad
                       \mathcal H^1\text{-almost everywhere}.           \tag{4}
\]
All sites under discussion are actual bad sites, so an exclusive rim interval does not erroneously contribute. To prove (4), apply the finite trace subdivision separately on each of countably many arriving arcs. At an interior full triple with a green third on a subarc, the green wall locally is this very rectifiable arc at its relative interior. Arclength parametrization has a nonzero tangent almost everywhere there. The good green interior has area density \(1/2\): the two local arms lie in arbitrarily narrow opposite tangent cones, the remaining two transverse sectors lie on opposite Jordan banks, and the local rectifiable wall is planar-null. This argument, including why a straight line is unnecessary, is detailed in [the bilateral finite-length transfer, §2](bilateral_true_triple_length_transfer.md). It requires finite length only of the passing subarc, not of the material frontier or the whole triple. A full triple on a *positive ordinary rim subarc* cannot be locally Jordan for any owner at an interior point: its Jordan wall would there equal the straight true rim and its open material would fill the interior halfdisk, leaving no approach for either other closed core. Thus an ordinary bad rim double contributes just \(D=1/2\), and a rim triple along such a subarc contributes both \(D=1/2\) and the three-bad half. Isolated endpoints and true polygon vertices are null in this argument. This proves (4). It gives (3) and the finite-component countable word matching with \(1_{E_H}\) replaced by the stated *two* incidence tokens. In the matching one includes separate labelled tokens for the true rim and triple when both occur, without imposing type preservation on a paired token. In the general rectifiable assertion no count of distinct **lines** is intended for a nonlinear carrier.

There is also an all-side-counts application when no rectifiable true triple is known. Let \(C\subset Z_S\) be any nondegenerate continuum; at least one of the two tags has one by [the all-pairs genuine bad continuum theorem](all_regular_pairs_require_a_nondegenerate_triple_bad_continuum.md). Either a single genuine bad-only word carries a nondegenerate **subcontinuum of \(C\)** into the opposite terminal \(E_T\), or the alternative below holds in **every** nonempty relatively open subset \(O\subset C\). In the first option one may shrink the subcontinuum so that its image lies in the full triple or in the true rim separately, by the finite closed cover and boundary bumping. This is not a demand to transport the whole original \(C\).

In the other option there are a compact Cantor seed \(P\subset O\) and an isometry-invariant Hausdorff gauge \(h\) such that
\[
 0<\mathcal H^h(P)<\infty,\qquad
 W_b(P)\cap E_T=\varnothing,\qquad
 \mathcal H^h\big((W_{N+1}(P)\setminus W_N(P))\cap
          \{\text{true interior, physically bad-infinite sites}\}\big)
           \ \ge\ \mathcal H^h(P)\quad\hbox{for all }N .                \tag{5}
\]
Here \(W_b(P)\) is the full **bad-word** saturation (not the full-owner saturation). All points of \(P\) individually still admit genuine bad words into every specified neighborhood of \(E_T\) by the opposite-terminal theorem. The gauge and seed in (5) may depend on \(C,O\); no fixed power gauge, density of \(P\) in \(C\), or universal positive length is asserted.

For the proof, \(C_w=C\cap\operatorname{dom}_{b}(w)\cap w^{-1}(E_T)\) is compact for each finite source-to-target word. If its relative interior in \(C\) is nonempty, that interior contains a positive-diameter compact subcontinuum: take a sufficiently small closed ball around a relative interior point and use boundary bumping in \(C\), or use \(C\) itself if it already fits. Thus in the absence of the first option these countably many sets are closed nowhere dense. Construct the binary Cantor seed by taking two disjoint small relatively open patches with closures inside each parent patch and outside \(C_{w_1},\ldots,C_{w_n}\) at stage \(n\). This is possible because a nondegenerate continuum has no relatively isolated points. Choose the centers at each finite level before shrinking the patches. One can arrange positive scales
\[
                     s_n>d_n>s_{n+1}>d_{n+1}>0,\qquad s_n\downarrow0
\]
such that distinct level-\(n\) closures have mutual distance at least \(s_n\) and every such closure has diameter at most \(d_n\). Take \(d_n<s_n/10\), say, by shrinking after choosing the centers. The nested binary limit \(P\) is inside \(O\), compact, and avoids every \(C_w\).

For completeness choose a continuous nondecreasing gauge with \(h(d_n)=h(s_n)=2^{-n}\), interpolating in the gaps, tending to zero at zero. The level-\(n\) covers give \(\mathcal H^h(P)\le1\) with the diameter convention. For the lower bound the fair binary probability on \(P\) gives each level-\(n\) patch mass \(2^{-n}\). When \(s_{n+1}\le d<s_n\), a set of diameter \(d\) meets at most one level-\(n\) patch and its mass is at most \(2^{-n}\le2h(d)\). The pointwise mass bound, or simply summing it over each cover, yields \(\mathcal H^h(P)\ge1/2\). A harmless alteration of constants gives a strictly increasing gauge if that convention is used. At each point of \(P\subset Z_S\), \(q_S^-\ge1/2\); no opposite terminal is ever actually hit. Consequently the opposite budget vanishes, (1) gives (5), and a finite physical bad component would contradict the opposite-terminal theorem. This establishes a real, measured growth alternative on the original compact bodies, but not a contradiction from infinitely many new sites in a bounded planar region. In particular it does not replace the stronger known [bilateral subbody transfer in arc-free cases](arc_free_triples_transport_bilateral_kleinen_failures.md) or turn a limit contact into an exact one.