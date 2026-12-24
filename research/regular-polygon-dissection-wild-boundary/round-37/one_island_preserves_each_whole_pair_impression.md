# A single indecomposable triple island preserves each named pair impression, even with marking symmetry

**Result.** Suppose that the whole true triple in one tag is a nondegenerate indecomposable continuum \(D=K_S\). The [whole-body multiplicity and local equality theorem](indecomposable_shape_multiplicities_and_three_return_germs.md) gives a unique opposite congruent copy \(D'\subset K_T\), and three actual odd whole-body paths from \(D\) to \(D'\). Their initial and terminal material names define a permutation \(\sigma\). We use the [pair bridges](irreducible_pair_bridges_and_three_sided_access.md) in physical tags where all colours have exclusive rim marks and \(K\) is interior, so \(E_{ab}^H=K_H\cap\overline{(A_a^H\cap A_b^H)\setminus K_H}\) is a compact connected pair impression. This applies in both triangle--square tags.

Then, for each of the three unordered pairs \(a,b\), one has the **exact equivalence**
\[
             D\subset E_{ab}^{S}
                 \quad\Longleftrightarrow\quad
             D'\subset E_{\sigma(a)\sigma(b)}^{T}.                         \tag{1}
\]
No triviality of the rigid symmetry group of the template is assumed. In the triangle--square case there must be **exactly one or exactly two** source pair impressions equal to \(D\): the cases of zero and of three such full impressions are impossible, for arbitrary placements, rotations and individual reflections. The one-versus-two alternative is decided by whether \(D'\) is contained in one of the two terminal impressions of the sole possibly good target material. If it is not contained in an end, it need not miss that end pointwise.

This is a named *private-wall* assertion at the two true copies. It is not obtained by merely counting all trivalent and bivalent copies together, or by matching the three closed point lists on the body (there every list is the full set of three names). Dormant additional bivalent copies are **not counted** in the key identity.

## 1. Compare the physical neighborhoods of just the trivalent vertices

Let \(G=\operatorname{Stab}_{E(2)}(D)\). It is finite by the [indecomposable placement theorem](indecomposable_bodies_have_only_finitely_many_actual_seam_placements.md). Choose a fixed isometry \(w_0:D\longrightarrow D'\) induced by an ambient rigid map. The three whole-path isometries have the form \(w_a=w_0s_a,\ s_a\in G\). Outside a finite union \(E_*\) of proper subcontinua of \(D\), [the three odd paths and the local triple equality, §§2,4](indecomposable_shape_multiplicities_and_three_return_germs.md) give
\[
 (w_a F_a^S)_{w_a x}=(F_{\sigma(a)}^T)_{w_a x},
 \qquad (K_T)_{w_0x}=(D')_{w_0x}.                                      \tag{2}
\]
These are equalities of actual local sets, not equal tangent rays. We may avoid all the finitely many \(G\)-translates of the exceptional family. If \(E_{ab}^T\cap D'\ne\varnothing\), its intersection is connected: two subcontinua of \(K_T\) meeting one another have connected intersection, since their union lies in the nonseparating proper compact \(K_T\) of a two-domain material frontier, and compact Mayer--Vietoris applies to that union. Likewise in the source, where \(D=K_S\). Add to the exclusions all proper such intersections in either tag, pulling back the target by \(w_0\), and all their markings. Every excluded proper subcontinuum of the indecomposable \(D\) is nowhere dense in it. Fix a point \(x\) outside this finite union. For all equations (2) in every marking, a single small open disk \(V\) about \(x\) suffices, keeps the marked sites inside the true hosts, and in the target avoids the other points of \(K_T\) outside \(D'\) as in (2).

For every \(y\in V\setminus D\), form the two lists of **trivalent-chart sites only**:
\[
                      sy\quad\text{and}\quad w_0sy,\qquad s\in G .
\]
Rows are indexed by the group even if some special marking positions coincide. Let \(m_a^S(y)\) count the source rows on \(F_a^S\), and \(m_{\sigma(a)}^T(y)\) the target rows on the corresponding frontier. They agree: the row with marking \(s\) is paired by \(w_a\) with the row \(s_as\) by (2), which permutes the finite list for each fixed name separately. No simultaneous pairing of every name by one marking is yet justified or required.

At these source positions \(K_S=D\) is absent since \(y\notin D\); at the target positions \(K_T\) is absent by the local equality in (2). In the interior of a true host a point is either in one open material and in **no** material frontier, or in at least two closed materials and in the frontiers of exactly its incident names. Thus the frontier signature at every listed position here is either empty or a pair, with no singleton or triple. If \(n_{ab}^H(y)\) counts the exact pair rows then
\[
                        2n_{ab}^H=m_a^H+m_b^H-m_c^H,
                     \qquad \{a,b,c\}=\{1,2,3\}.
\]
It follows that \(n_{ab}^S(y)=n_{\sigma(a)\sigma(b)}^T(y)\). This equality is **everywhere** in \(V\setminus D\), without any measure-zero exemption. In particular the local \(G\)-saturations of the actual private pair walls agree after \(w_0\) and the permutation, on every such marked neighborhood.

If \(D\subset E_{ab}^S\), take \(y_n\to x\) in the actual private \(ab\) wall outside \(D\). The source count is positive; a subsequence of the target counts witnesses one fixed marking \(s\). Therefore \(w_0s x\in E_{\sigma(a)\sigma(b)}^T\cap D'\). A proper such intersection was excluded in all markings in the choice of \(x\). The intersection must be all of \(D'\). Conversely, if \(D'\subset E_{\sigma(a)\sigma(b)}^T\), take a sequence in the corresponding private target wall tending to \(w_0x\), pull it back by \(w_0\), and use the exact counts in reverse. This proves (1).

Independently, any rigid symmetry of the nondegenerate indecomposable \(D\) is orientation preserving. In a finite group a reversing element would be an actual reflection. Fold the invariant connected \(D\) onto either closed half-plane bounded by its axis: the two intersections are connected as continuous images. The body is not contained in the axis (then it would be an interval), so both are proper and cover \(D\), contrary to indecomposability. Thus \(G\) is a finite cyclic rotation group about one center or is trivial. In particular the three path isometries always have the same determinant. If the **direct** angular subgroup of the actual movers is torsion free, with mixed reversing motions also allowed, their pairwise differences within \(G\) are identities. In that case (2) identifies the individual coloured germs by one actual isometry without the averaging used above. This symmetry simplification is not required for (1).

## 2. What follows for the triangle and square

All three triangle-tip first-hit words end at good true-triple positions by [the tip theorem](triangle_tip_first_triples_and_corner_scattering.md). None can end in the indecomposable \(D\): every point fails connectedness im kleinen in every incident frontier, as in [the whole-triple failure theorem](two_named_frontiers_fail_small_connectedness_on_the_entire_actual_triple.md). This reasoning holds whether \(S\) is the triangular or square tag. Hence all three ends lie at distinct physical points in \(K_T\), which contains \(D'\) and is nondegenerate. There is a unique possible good material \(h\) in \(K_T\). Its opposite pair \(j,k\) has \(E_{jk}^T=K_T\), whereas \(E_{hj}^T,E_{hk}^T\) are disjoint nonempty end continua. At least one of the three arrivals is between these ends, a cut point carrying both nonparallel wedge wings in \(K_T\). In particular \(D'\) cannot even meet both end impressions, by the same theorem and its middle-coverage test (1).

Consequently precisely one or two of the three target pair impressions contain \(D'\): \(jk\) always, together with at most one of \(hj,hk\). Equation (1) gives precisely that many **source** pair impressions equal to \(D\). In the one-full-pair case its two proper source impressions are contained in distinct composants of \(D\). Indeed they cannot meet or they would union-cover the indecomposable \(D\). Any proper subcontinuum joining them would have to contain the complement of their union in \(D\) by the second bridge test; a finite union of proper subcontinua cannot cover an indecomposable continuum. The source improper pair is exactly \(\sigma^{-1}(jk)\). In the two-full-pair case the additional whole pair is determined by the target terminal impression containing \(D'\); the third pair on the source has a proper impression. A middle cut with a genuine geometric bend lies outside \(D'\) in either case.

In particular the source model in which all three private bridges reach only proper, distinct-composant impressions, and also the model in which **every** private pair accumulates on **every** point of the source island, have both been excluded for an indecomposable \(K_S\). We do not infer that the other two attachment profiles cannot occur, that the three paths' isometries are equal when angular torsion is present, that a partial owner contact on another whole-body copy is harmless, or that the full dissection theorem has been proved.
