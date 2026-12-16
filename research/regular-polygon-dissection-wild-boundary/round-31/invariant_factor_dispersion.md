# Exact conditional bad-degree balance and host-sensitive dispersion

**Classical theorem.** Work in the exact three-core regular-closed dissection, with both placements tagged, normalized \(f_1=\mathrm{id}\), and with the original isometries \(f_i\). Assume distinct equal-area regular hosts for the quantitative R16 displacement bound, and use the all-three-non-Jordan regime when invoking the no-loop property of each core frontier. The exact balance below applies more generally to any regularized model that has the generic full closed-owner matching property. Remove the countable group-saturation of true host rims and of fixed points of nonidentity affine elements (planar null). A set is *saturated* here under all actual closed-owner edges, not all abstract group moves.

Let \(E\) be any Borel saturated locus of the resulting full physical graph. Each graph component admits a perfect matching by the R27 generic-probe argument: nearby points off all word-pullbacks of frontiers give exact matchings (unique open owners); finite frame membership in the host is stable off pulled-back rims; a diagonal limit yields a full closed-owner matching. Use R30 measured Hall to obtain a measurable fractional perfect matching on this finite-area saturated graphing. Consequently the only assumptions on \(E\) in what follows are Borel saturation and the additional degree conditions expressly stated. R27's D3 arclength law is not used.

## 1. Exact source/target measures on every invariant factor

Write \(E_P\) for the tagged placement part and \(E_{P,i}=E_P\cap A_{P,i}\) for the closed label-\(i\) incidence, with \(P=S,T\). If \(\Phi:E\to Y\) is any invariant Borel function to a standard Borel space, then
\[
 \Phi_*(\mathbf1_{E_S}\,dx)=\Phi_*(\mathbf1_{E_T}\,dx),\qquad
 \Phi_*(\mathbf1_{E_{S,i}}\,dx)=\Phi_*(\mathbf1_{E_{T,i}}\,dx)\quad(i=1,2,3).
\]
For the first identity, transport the matching weights along the actual edges, so that every fiber condition \(\Phi\in D\) is preserved and the two marginals both equal area. For the second, each \(f_i\) is by construction an exact bijection of the label-\(i\) incidence, preserves \(\Phi\), and is an isometry. In particular this is equality on **every** saturated Borel subset; it is not a claim that an abstract orbit quotient is standard Borel.

Assume now that every point of \(E\) has at least two closed labels, and write \(J_P=E_{P,1}\cap E_{P,2}\cap E_{P,3}\). Let \(\lambda\) be the common factor measure of \(E_S,E_T\). For \(\lambda\)-almost every factor value, write \(u_i\in[0,1]\) for the common conditional label-\(i\) mass, \(p_i=1-u_i\) for its missing-label (specific pair-only) mass, and \(j=\sum_i u_i-2=1-\sum_i p_i\) for the triple mass. These are the Radon–Nikodym densities of the respective pushes with respect to \(\lambda\). Indeed exactly one of the \(p_i\) events occurs at each degree-two vertex and none at a triple vertex. Thus the conditional masses of every exact pair-only pattern and the full triple pattern agree between the two placements. This is stronger than equality of transported single-label incident areas and does not presume that each exact pattern itself is transported by any original move.

Examples: \(\Phi\) may be the focal radius \(\rho=1/|q|\) on the saturated straight-through infinite \(q\ne0\) locus \(\mathcal L^*\), or be constant. One can first restrict \(E\) to the saturation of the triple vertices within the infinite locus, which is Borel by enumerating finite actual words. On \(\mathcal L^*\) the full closed-owner graph is the bad graph and all of its vertices have degree two or three, so the theorem applies directly, including a positive-area full triple locus. On an unsynchronized bad-edge graph with good closed-owner leakage, this argument does not establish a perfect matching for that subgraph.

## 2. Quantitative dispersion in both tags, at almost every eligible factor value

Let \(d_P=\operatorname{diam}(P)\). For a.e. factor value consider the conditional area probabilities in \(E_P\) and their centroids \(c_P\in P\); similarly let \(c_{P,i}\) be the conditional centroid of the incidence when \(u_i>0\). These can be defined directly by taking vector coordinate Radon–Nikodym derivatives; equivalently disintegrate over the standard Borel factor. Invariance of \(\Phi\) and exact label transport give \(f_i c_{S,i}=c_{T,i}\). Splitting the conditional area probability into its incidence and missing parts gives
\[
 |c_P-c_{P,i}|\le d_P p_i,\qquad
 |f_i(c_S)-c_T|\le(d_S+d_T) p_i .
\]
If \(u_i=0\), the latter inequality also holds with \(p_i=1\) using \(|f_i(c_S)-c_T|\le d_S+d_T\): choose any physical point in the nonempty actual \(A_{S,i}\) and its matched point in \(T\). (For the R16 lower bound one may instead treat this case separately since \(\sum p_i=1\).)

Define for these fixed motions
\[
 \Delta_*=\min_{x\in S,\ y\in T}\sum_{i=1}^3|f_i(x)-y|.
\]
The R16 away-from-common-center estimate for distinct equal-area regular hosts gives \(\Delta_*\ge\varepsilon_*>0\), since the sum dominates \(|f_i(x)-x|\) for every \(i\ne1\) by the triangle inequality and \(f_1=\mathrm{id}\). Summing the displayed centroid bounds proves
\[
                  1-j=\sum_i p_i\ \ge\ \frac{\Delta_*}{d_S+d_T}
                            \ \ge\ \frac{\varepsilon_*}{d_S+d_T}.
\]
This holds in **both placements** at almost every occupied invariant-factor value, not just in at least one placement after integrating all bad area. More exactly, each pair of labels satisfies
\[
                |f_i(c_S)-f_j(c_S)|\le(d_S+d_T)(p_i+p_j).
\]
The difference from the original R16 estimate is the extra matching balance of total areas and thus of all degree patterns on saturated factor slices.

## 3. A pair of infinite-order relative moves cannot be jointly universal

If \(g=f_j^{-1}f_i\) has infinite order, then \(p_i+p_j>0\) at \(\lambda\)-almost every occupied factor value (under the no-loop assumption for the core frontiers). Otherwise restrict to the inverse image of a positive-\(\lambda\) set where both densities vanish. The remaining points missing either label have zero area; remove their actual saturation. Now both labels are present at every vertex of that restricted locus. From any source point, all powers of \(g\) are legal by alternating these two labels, remain in the compact \(F_{S,i}\), and remain in the same saturated locus. A nonzero translation or glide reflection has no bounded physical orbit. An irrational rotation off its center has a full circle in its orbit closure, impossible inside the closed no-Jordan-loop frontier \(F_{S,i}\). The unique rotation center has zero area. These are all infinite-order Euclidean possibilities. If all three relative pairs have infinite order, at least two different pair-only types therefore have positive conditional mass at a.e. eligible factor value.

For a nonzero translation/glide relative motion, there is also a finite uniform first-exit bound: choose a fixed number of powers (even powers of a glide) large enough to leave the bounded host from every possible source. A source point cannot follow the resulting prescribed alternating word throughout. Sending each source point to the first place its required label is missing maps each failure-time stratum injectively and isometrically into the appropriate pair-only pattern. Since their factor pushes agree by §1, summing gives \(1\le N_i p_i+N_j p_j\), where \(N_i,N_j\) count attempts of the two labels in the chosen fixed word. The same argument works for an irrational rotation whose center lies outside the interior of the convex source: all noncentral host points lie in a supporting half-plane from the center, and a uniform finite number of irrational iterates leaves its closed semicircle of directions (compactness/minimality of circle rotation); the center is null. This quantitative step is not claimed for an interior rotation center with arbitrary wild frontiers.

## 4. Relation to angular two-ended occupancy

In the rank-one angular regime restrict, if desired, to the \(q\ne0\) infinite \(\mathcal L^*\) components with some triple vertex. Its invariant radius \(\rho\) is a permissible factor and its typical components have two ends. Let \(c_3(r)\) count those components over the entire generic projective angular orbit at radius \(r\), as in the rank-one component-count theorem; this is finite a.e. If \(b_{\rm sgn}=1\) for direct maps and \(2\) when reflections occur, \(h\) is angular torsion order, and \(M\ge1\) is the maximum absolute step exponent, the two placements together have area at least \(\pi/(b_{\rm sgn}hM)\int r c_3(r)\,dr\) on that locus. Therefore **each placement** has pair-only area *inside the same triple-bearing family* at least
\[
 \frac{\varepsilon_*\pi}{2(d_S+d_T)b_{\rm sgn}hM}
                       \int_0^\infty r\,c_3(r)\,dr .
\]
In addition every fixed pair-only pattern that occurs in a typical such component recurs in both ends by the R30 finite-marker argument. There is no conclusion that conditional positivity at a radius forces a particular pattern in each individual component at that radius, that the triple set is planar null, or that the problem for distinct regular hosts is solved.

### Crossing-edge refinement: only angularly active labels pay

Under the rank-one assumptions of §4 (for this same locus or any chosen saturated infinite subset), let \(c(r)\) be its generic angular-orbit component count and \(c_{\rm bl}(r)\) the subcount of bridgeless components. The latter is Borel and invariant in angle: bridge absence is the absence of any edge without an alternate finite path, tested over enumerated legal words. The finiteness/band argument from R29 applies to this subcount.

At almost every fixed \((\theta,r)\), use the external signed height \(s_\theta\) on the entire projective angular orbit, excluding projective reflection fixed directions as in R29. Each infinite component is unbounded on both sides, so it has an actual edge across the cut \(s_\theta<0\) versus \(s_\theta\ge0\). A bridgeless component has at least two such edges; otherwise the unique crossing edge would be a bridge. For label \(i\) viewed from its source, in one fixed angular orientation sign \(\varepsilon\) its height jump is \(d_{i,\varepsilon}=\varepsilon\sigma_i n_i\), with \(|d_{i,\varepsilon}|=|n_i|\). Exactly \(|n_i|\) integer initial heights \(s\) can cross: \(-d_{i,\varepsilon},\ldots,-1\) if \(d_{i,\varepsilon}>0\), and \(0,\ldots,-d_{i,\varepsilon}-1\) if negative. Each choice of sign, torsion element, and one of those integers is an angle isometry on the external base, so angular integration of all crossing occurrences for that label is \(b_{\rm sgn}h |n_i|\int N_{E_{S,i}}(\vartheta,r)\,d\vartheta\). Counting over labels and integrating the component lower bound gives
\[
 \pi\big(c(r)+c_{\rm bl}(r)\big)
         \ \le\ b_{\rm sgn}h\sum_i |n_i|\int N_{E_{S,i}}(\vartheta,r)\,d\vartheta .
\]
The same bound holds in the target tag. After integration against \(r\,dr\), the right side is \(b_{\rm sgn}h\sum_i|n_i|\cdot |E_{S,i}|\). For a.e. occupied radius its conditional form is \(b_{\rm sgn}h B_S(r)(\sum_i|n_i|-\sum_i |n_i|p_i(r))\), where \(B_S(r)=\int N_{E_S}(\vartheta,r)\,d\vartheta\) and \(p_i(r)\) is as in §1 for the radius factor. Thus only angularly active labels pay for the crossing, and a quantitative first-exit deficit from §3 for two such labels can reduce their available combined budget. One cannot infer an angularly weighted deficit just from §2 if all missing mass could occur at an exponent-zero label. No choice of measurable matching for the individual crossings is needed.
