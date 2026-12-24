# Exact global synchronization of a continuous collapse, and a one-tag degree test for Jordan replacement

The point of these two reductions is to separate a *linear continuous-extension problem* from the genuinely nonlinear part of replacing three wild materials. The first is solved exactly below, even for partial contacts and infinite physical orbits. The second need only produce three individual Jordan carriers with positive local degrees, not disjoint new trees or an ambient homeomorphism on two separate drawings. Neither reduction asserts that such carriers, or even a feasible collapse point for a specified body, always exist.

Let the two hosts \(H_S,H_T\) be compact convex polygonal disks with nonempty interior. In a putative dissection \(A_i^t=\overline{U_i^t}\), \(U_i^t=\operatorname{int}A_i^t\) are disjoint, nonempty and connected for the three regularized cores. Write \(F_i^t=\partial A_i^t\), \(\Lambda_t=\bigcup_i F_i^t\). The assigned isometries \(f_i(x)=Q_i x+b_i\) take each entire named material and its frontier to the counterpart. Both signs of \(\det Q_i\) are allowed. Outside all old frontier sets the colour is unique. The selection part needs only a finite closed cover and matching isometries; the degree test uses the three actual interiors.

## 1. Which simultaneous constant assignments admit any continuous deformation?

A synchronized deformation here means a pair of **continuous maps** \(P_t:H_t\to H_t\), fixing each true rim pointwise and satisfying
\[
                 P_T(f_i x)=f_i P_S(x)\qquad (x\in A_i^S).
\]
It need not be one-to-one and need not have connected point inverses. For a fixed finite list of nonempty compact old sets \(D_j\subset H_{t(j)}\), we ask for \(P_{t(j)}|_{D_j}=p_j\). They need not be full material copies, disjoint, homogeneous or in one tag. Arbitrary compact pointwise protected sets may be adjoined to the rims. The following criterion describes exactly the feasible vector of centres \(p=(p_1,\ldots,p_k)\), and gives a smallest uniform displacement for any feasible vector.

Use the *linear-frame* bundle \(Y=\bigsqcup_t H_t\times O(2)\), a compact metrizable space. Take the smallest closed equivalence relation on \(Y\) containing, for every actual name \(i\),
\[
              (S,x,R)\sim (T,f_i x,Q_iR),\qquad x\in A_i^S,\ R\in O(2).
\]
It exists by intersecting closed equivalence relations and is invariant under the right \(O(2)\) action. Write \(X=Y/{\sim}\), with quotient notation \([t,x,R]\). This is compact Hausdorff and metrizable (a Hausdorff continuous image of a compact metric space has a countable network and is metrizable). The right action is continuous on \(X\). Do not replace this relation by a single closure of pairs joined by a finite word: transitivity of that single closure is not assumed. There is no claim that membership in \(\sim\) is effectively decidable.

At each representative of a prescribed old point \(y\) give its class the tentative value
\[
       k([t(j),y,R])=R^{-1}(p_j-y)\quad(y\in D_j);
       \qquad k([t,y,R])=0\quad(y\text{ protected}).
\]
All representatives of all old true rims are protected. Impose the following two tests:
1. Any two prescriptions in one class give exactly the same vector.
2. For every prescribed class \(z\), its value \(v\), and **each** representative \((t,x,R)\) of \(z\), one has \(x+Rv\in H_t\).

Then \(p\) is feasible if and only if it passes both tests. Each test is a closed affine equality or a finite collection of closed affine half-plane inequalities in the \(2k\) real coordinates of \(p\). Thus feasibility is the intersection of explicit convex conditions *relative to the closed real-motion relation*. If empty, at most \(2k+1\) of the elementary constraints are incompatible. Indeed \(p_j\in H_{t(j)}\) is already among the finitely many polygon facet constraints supplied by one initial point of each \(D_j\); compactness gives a finite inconsistent subsystem and ordinary finite-dimensional Helly reduces its size. This counts conditions on the closed classes, not necessarily individual real finite words. One body has bound three.

There are particularly simple obstructions using actual finite words alone. Each \(w\) legitimate at just one \(y\in D\) requires \(wp\) in the final host. If legitimate \(w,v\) from possibly different points of the same \(D\) reach the same physical site, then \(wp=vp\). A path from \(y\in D\) to the actual true rim requires **\(p=y\)**, even if that word is not legitimate on the rest of \(D\). Two different such starting points already prevent any simultaneous pointwise-rim-fixed collapse of \(D\) with these motions. Likewise a partial return between two points of \(D\) by a nonzero translation forbids it. All are obstructions to this normalization, not to the original dissection.

### Proof: invariant displacements, convex choice, and orientation averaging

If \(P\) exists, its displacement \(V_t(x)=P_t(x)-x\) obeys \(V_T(f_i x)=Q_iV_S(x)\) on every actual named set. The function \((t,x,R)\mapsto R^{-1}V_t(x)\) is continuous; equality of its values is a closed equivalence relation containing all the stipulated pairs. It factors through \(X\) and satisfies \(k(zU)=U^{-1}k(z)\). This proves necessity, including limit classes.

Conversely assume the tests. The set \(M\) of all prescribed classes is compact and invariant. The tentative function on \(M\) is well-defined, continuous and right-covariant: the prequotient prescriptions are continuous on a finite disjoint union of compact parameter sets mapping onto \(M\); consistency descends the values. Consider the allowed convex vectors
\[
       C_z=\bigcap_{[t,x,R]=z}R^{-1}(H_t-x).
\]
They are compact, convex, and contain zero. At a class meeting a protected point replace the set by \(\{0\}\). Before imposing the other seed values this is a **lower semicontinuous** set-valued map. Away from the compact set of protected classes the representatives of \(z\) form a compact subset disjoint from all true rims, so some ball about zero lies in every individual constraint with a common positive radius. For any \(v\in C_z\) and any \(0<\epsilon<1\), the point \((1-\epsilon)v\) then has a common strictly positive facet margin. It remains feasible for all nearby classes: a counterexample sequence of representatives has a convergent subsequence over \(z\), contradicting that margin. At a protected class the common vector zero alone proves lower semicontinuity. Finally prescribe the singleton \(\{k(z)\}\) on the closed \(M\); outside \(M\) leave the previous values unchanged. This remains lower semicontinuous by continuity on \(M\) and the preceding lower semicontinuity at its points. All these convex constraints transform by \(C_{zU}=U^{-1}C_z\).

For completeness, the required continuous choice has an elementary proof. For any tolerance \(\epsilon\), choose a vector in each allowed set; near the chosen base point its distance to the neighbouring allowed sets is below \(\epsilon\). A finite subordinate partition of unity gives a continuous uniform \(\epsilon\)-approximate choice by convexity. Given such a choice \(v_n\) with error \(2^{-n}\), choose at each base point an allowed vector within \(2\cdot2^{-n}\) of it. On a smaller neighbourhood the vector remains within \(3\cdot2^{-n}\) of \(v_n\) and is an approximate choice to error \(2^{-n-1}\). Patch as before. The choices converge uniformly to a continuous choice \(v\), exact by closedness. All sets here are nonempty; no selection from a nonconvex wall is used.

Average with Haar probability on the compact group \(O(2)\):
\[
                     k_*(z)=\int_{O(2)} U\,v(zU)\,dU .
\]
The integrand lies in the same closed convex allowed set at \(z\). The average is continuous and \(k_*(zU)=U^{-1}k_*(z)\); the prescribed singleton values are unchanged. Set \(P_t(x)=x+k_*([t,x,I])\). For the generating edge \([S,x,I]=[T,f_i x,Q_i]\), covariance gives the required equality of displacement. The allowed vectors guarantee the true host inclusion. The maps fix the rims and are surjective: the straight interpolation to the identity stays in the convex host and fixes the rim, giving degree one about every interior point. The map at time one may fold; this argument proves surjectivity, **not** a preservation of disjoint interiors.

For any feasible \(p\), the best possible maximum displacement is exactly
\[
                       B(p)=\max_{j,y\in D_j}|p_j-y|.
\]
The lower bound is forced by the seeds. In the construction intersect every convex allowed set with the ball of radius \(B(p)\). For positive radius the same inward contraction makes the ball inequality strict when necessary; for zero radius the identity suffices. Thus the lower bound is attained. In particular for a single body the optimal feasible centre is unique if nonempty: \(B(p)^2=|p|^2+\max_{y\in D}(|y|^2-2p\cdot y)\) is strictly convex on the compact convex feasible set.

The construction also detects points that are **immovable under every synchronized continuous deformation**, before trying any topological surgery. For \(z=[t,x,I]\) let \(L_z=\{U\in O(2):zU=z\}\). If its class meets a protected point, displacement is zero. Otherwise, a vector assigned at \(x\) must lie in \(\operatorname{Fix}(L_z)\). Every sufficiently small vector in that linear subspace is possible: prescribe it and its right translates on the single compact group orbit of \(z\); the class has a positive margin to both true rims and the prescription is consistent exactly on that fixed subspace. Use the selection just proved. Thus, with no marks but the rims, a point not in the closed rim classes is forced stationary precisely when its stabilizer has no common fixed direction. In particular one reflection leaves its axis direction available, whereas a nonidentity rotation leaves none. This is a continuous-deformation stabilizer in the closed quotient, not automatically the actual physical orbit stabilizer.

## 2. The nonlinear target can be reduced to three individual boundary carriers in one tag

Here is an alternative sufficient test for contradiction. It does not ask that a continuous deformation itself be a quotient, or that it preserve any of the old open sets. It also does not require checking that the new graphs of different materials only meet at the old intersections. What is needed instead is the following exact boundary data.

Give a continuous map \(b_S:\Lambda_S\to\mathbb R^2\) equal to the identity on the source true rim. On each target frontier \(f_i F_i^S\) prescribe \(b_T=f_i b_S f_i^{-1}\). Require these prescriptions to agree on overlaps and to fix the target true rim. Thus \(b_T\) is continuous by finite compact pasting. Suppose **for each name separately** that \(b_S(F_i^S)\) is contained in a Jordan curve \(J_i\) in the plane. The three chosen curves are not assumed mutually disjoint, embedded as a joint graph, contained in the source, or even to cover it. Their target counterparts are just \(f_iJ_i\).

Extend \(b_S|_{F_i^S}\) continuously to \(A_i^S\) as a map into the plane (coordinatewise continuous real extensions exist on a compact metric space). Define the target extension on \(A_i^T\) by isometric conjugation and paste on each host. Call them \(P_S,P_T\). This time it is **not necessary** to require that these arbitrary extensions take the hosts into themselves. The degree argument uses the fixed true rims. Equivalently a pair of already synchronized maps as in §1 can be restricted to the seam. This boundary-only test does not require proving a rigidity property on all outside collars.

For \(z\notin J_i\), the local degree \(\deg(P_S,U_i^S,z)\) is well defined because \(z\notin P_S(\partial U_i^S)\). It is zero in the unbounded component and is one integer \(d_i\) throughout the bounded Jordan domain \(B_i=\operatorname{in}J_i\). It depends only on the boundary data: any two plane extensions of the same boundary values are linearly homotopic with boundary fixed. The conjugate target degree is \(d_i\) throughout \(f_iB_i\) and zero outside its closure, since changing both domain and range by the same isometry cancels the two orientation signs. Thus **one** set of degree calibrations works in both tags.

At every \(z\) outside the true rim and the respective three test curves, all preimages in the host avoid its old seam. By additivity and excision of topological degree on disjoint open \(U_i^t\), and the fixed-rim homotopy of the entire host to the identity,
\[
            \sum_i d_i\,1_{B_i}(z)=1_{H_S^\circ}(z),\qquad
            \sum_i d_i\,1_{f_iB_i}(z)=1_{H_T^\circ}(z).
\]
Compactness keeps each preimage inside a compact subset of its open domain, as required by degree. No integral over a potentially positive-area Jordan curve has been discarded.

It suffices that all \(d_i\) be positive. Then no bounded Jordan side can extend outside its host: such an open part contains a point off all three curves and the rim. Nor can any two bounded sides overlap in one tag. Every nonempty bounded side contains a point off the other curves and the rim, hence its positive coefficient must be one. Closedness and density give a covering by the three Jordan disks in both tags. They are individually congruent under the original motions. This would contradict the project's [arbitrary-Jordan, equal-area distinct regular polygons theorem](https://github.com/tara-sooo/math/blob/1e353e975ed663bbdc90268e503db0359080e9ed/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md). Thus **no such positively calibrated carrier map** exists for an actual putative three-wild-core witness.

Two ways to calibrate the signs on the source alone are useful.
* For each \(i\), if a point of \(H_S^\circ\) off all curves is inside just \(J_i\)'s bounded side and outside the other two bounded sides, the source identity gives \(d_i=1\). It is not necessary to establish even one such private point on the target.
* Choose any \(s_i\in U_i^S\), with \(d=\min_i\operatorname{dist}(s_i,F_i^S)>0\). If \(|b_S(x)-x|<d\) everywhere on the source seam, the straight boundary homotopy from the identity avoids a small ball around \(s_i\) on \(F_i^S\). The original degree about that ball in \(U_i^S\) is one. Pick a point in the ball off \(J_i\), using that a Jordan curve has empty interior; hence \(d_i=1\). One can just as well specify for each boundary a homotopy avoiding its own open seed. No similar smallness is needed on the other tag.

In particular it is enough to construct **a single sufficiently close synchronized source seam map into three per-label Jordan carriers**. Positivity then forces two honest, nonoverlapping Jordan tilings without assuming the images of the original \(A_i\) under the extensions are themselves Jordan disks. This differs from the finite graph/macro-tree argument in [the all-pairs finite-bad reduction](all_regular_pairs_require_a_nondegenerate_triple_bad_continuum.md): that construction need not make its two *maps* equivariant, because its sets are congruent and it calibrates both tags separately. Our one-tag shortcut pays for the single calibration with exact matching of frontier values; it is not an unqualified weakening of that argument.

### A less demanding finite straight-graph variant

If each \(b_S(F_i^S)\) lies in its own finite **straight** planar graph \(G_i\) (not necessarily of Betti number one), take instead all bounded faces and their integer local degrees. The target graph is \(f_i G_i\) and has corresponding degrees. The same additivity gives, off the finite graphs and rims, a signed finite polygonal indicator decomposition of \(1_{H_S^\circ},1_{H_T^\circ}\) by the same three rigid maps. Different faces can be triangulated as necessary; no positivity and no disjointness of different graphs are required. It is a finite *signed* polygonal identity, not a tiling by three connected pieces. Any additive test known to obstruct such a signed identity in the specific pose may now be applied without already knowing a finite saturated physical graph. Poses in which the additive test vanishes are not excluded by this argument.

The real remaining work is not to extend a continuous vector field from compatible marks, nor to assume every contracted point yields a valid dissection. It is to obtain individual Jordan (or otherwise sufficient) carriers with the exact boundary compatibilities, or a separate contradiction when the convex/closed-motion conditions prohibit even a proposed continuous collapse. No such universal construction or exclusion, and no unrestricted Lean proof, is claimed here.