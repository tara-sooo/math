# References and relationship to prior work

Verified 2026-12-12 (JST). This file accompanies [PROOF.md](PROOF.md). The theorem there is a self-contained paper proof, not an invocation of an external theorem on the existence of a specially generic non-uniquely ergodic interval exchange. Literature priority is a separate question from correctness of that proof.

## 1. Dynamical background and exact dependency

**[K]** Michael Keane, "Non-ergodic interval exchange transformations," Israel Journal of Mathematics **26** (1977), 188–196. DOI: [10.1007/BF03007668](https://doi.org/10.1007/BF03007668). [Publisher record](https://link.springer.com/article/10.1007/BF03007668).

The publisher abstract directly confirms that Keane constructs four-interval exchanges satisfying a strong irrationality condition and having exactly two ergodic invariant probability measures. The full original article was subscription restricted in the available retrieval. We do not attribute any assertion of the rational determinant avoidance of PROOF.md, Lemma 1(3), to Keane, nor infer it from the abstract. No theorem from the inaccessible full text is a premise of our proof.

**[C]** Jon Chaika, "Hausdorff dimension for ergodic measures of interval exchange transformations," Journal of Modern Dynamics **2** (2008), 457–464. DOI: [10.3934/jmd.2008.2.457](https://doi.org/10.3934/jmd.2008.2.457). [Author preprint, arXiv:0807.2231v1](https://arxiv.org/abs/0807.2231v1); [PDF](https://arxiv.org/pdf/0807.2231v1), Section 2, printed p. 2 (page image inspected).

Section 2 gives the four-by-four landing matrix used in the construction and describes iteration by induction on the fourth interval, with reverse relabeling after each induction. Theorem 1 there records the Keane growth conditions, in the notation of PROOF.md:
 
$$
 3(n_k+1)\le m_k\le (n_{k+1}+1)/2,\qquad n_1\ge10.
$$

For a sequence chosen under these conditions it asserts that the interval exchange with length vector equal to the limit of the projectively normalized products applied to the third unit vector is not uniquely ergodic. The discussion immediately preceding the theorem identifies the second normalized column limit with the weights of the other invariant measure. This is the precise scope of the cited result; it does not assert the extra arithmetic avoidance.

The conventions in our manuscript are fixed by the explicit left-to-right **target label order** 4,2,1,3, not by an ambiguous permutation-string convention. Section 2.1 of PROOF.md derives the branch itineraries and returned coordinates directly for every positive terminal length vector and all integer parameters at least two. Section 2.2 constructs the two limits under, in fact, the stronger inequalities $n_{k+1}\ge2m_k$, $m_k\ge3(n_k+1)$, $n_k\ge10$, while imposing every necessary avoidance condition. Section 2.3 independently proves the compatible refinement and increasing conjugacy; no non-unique-ergodicity or minimality theorem is needed. In particular, the full-text access limitation for [K] does not leave a missing hypothesis in the proof.

The elementary integer certificates in PROOF.md were re-evaluated using exact symbolic/integer arithmetic: determinants of the skew form and landing matrix equal 1; the alternating-form identity is $A^{\mathsf T}\Omega A=-\Omega$; the two column-span determinants are -2 and 3; the wedge-span minor is -6. These are finite checks, not numerical substitutes for the infinite avoidance or tower proof.

## 2. Prior curved-cut constructions and the unrestricted minimum problem

**[ST]** N. J. A. Sloane and Gavin A. Theobald, "On Dissecting Polygons into Rectangles," [arXiv:2309.14866](https://arxiv.org/abs/2309.14866), 2023. [Author-hosted draft, dated September 24, 2023](https://neilsloane.com/doc/Rectangle4.pdf), Section 13, printed pp. 29–31, especially p. 30 (PDF text and page image inspected).

The introduction allows pieces to be turned over and cuts along simple curves. Section 13 explicitly raises the issue of sufficiency of polygonal cuts and records several pertinent constructions:

- Fig. 56, attributed to Richard C. Schroeppel and Andy Latto, uses a circular cut and a polygonal parent with three holes. This is outside our simply connected parent and Jordan-disk piece model; it is described as an apparently necessary circular cut, rather than accompanied by a proof of an unrestricted polygonal lower bound.
- Fig. 57, attributed to David desJardins, is a three-piece dissection between simply connected polygonal regions that the authors say appears to require a curved piece. This is a particularly close precedent for the question, but the authors do not prove that every polygonal witness with three or fewer pieces is impossible. It does not establish the strict inequality proved here.
- Figs. 58–60 discuss curvature versus turning pieces over, including a conjecture about the six-piece hexagon–hexagram dissection *without* reflections. With reflections allowed the cited six-piece polygonal construction is already available. This is not a certified strict gap of unrestricted minima.

Thus the question and candidate examples predate our work. Our result is not a claim to have originated the question, nor to have solved the Fig. 57 case.

**[F]** Greg N. Frederickson, "Hugo Hadwiger's influence on geometric dissections with special properties," Elemente der Mathematik **65** (2010), 154–164. DOI: [10.4171/EM/155](https://doi.org/10.4171/EM/155). [Journal PDF](https://ems.press/content/serial-article-files/45412), pp. 155–156, Fig. 3 and the paragraph on further simple properties (both page images inspected).

The article describes Theobald's curved modification of a six-piece hexagram–hexagon construction, replacing reflected triangles with symmetric curved pieces so that no turnover is needed. It explicitly presents the polygonal version with turnovers as well. This establishes a meaningful role for curved cuts in a particular motion-restricted construction, not a proof of a strict difference of the unrestricted minima.

**[T]** Gavin A. Theobald, Geometric Dissections, [Hexagon catalogue](https://www.gavin-theobald.uk/HTML/Hexagon.html), entries "Hexagon — Dodecagon (6 pieces)" and "Hexagon — Hexagram (6 pieces)" (webpage inspected).

The catalogue's statement that curved pieces are essential for an optimum solution appears in the latter entry, immediately after explaining that the polygonal six-piece solution uses two turnovers while the curved modification avoids them. Read together with [F] and [ST], this concerns the no-turnover version or a particular solution, not an unrestricted lower bound with reflections allowed. It supplies no proof excluding every polygonal witness at the curved count.

**[DKU]** Erik D. Demaine, Tonan Kamata and Ryuhei Uehara, "Dudeney's Dissection Is Optimal," 17th Innovations in Theoretical Computer Science Conference (ITCS 2026), LIPIcs **362**, article 47 (2026). DOI: [10.4230/LIPIcs.ITCS.2026.47](https://doi.org/10.4230/LIPIcs.ITCS.2026.47). [Proceedings HTML](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.47/LIPIcs.ITCS.2026.47.html), Introduction, Theorem 1, Section 6 (inspected).

The paper proves a polygonal lower bound of four pieces for the equilateral triangle and square, under orientation-preserving motions. It separately asks whether a three-piece dissection can exist with turnovers or with nonpolygonal pieces. Its proof does not decide whether unrestricted Jordan and polygonal minima coincide for all simple polygons, and the present orthogonal nonconvex counterexample does not decide the triangle–square case. No part of its matching-diagram machinery is a premise here.

**[BDDL+ ]** Jeffrey Bosboom, Erik D. Demaine, Martin L. Demaine, Jayson Lynch, Pasin Manurangsi, Mikhail Rudoy and Anak Yodpinyanee, "Dissection with the Fewest Pieces is Hard, Even to Approximate," Revised Papers from JCDCGG 2015, LNCS **9943**, 37–48 (2016). DOI: [10.1007/978-3-319-48532-4_4](https://doi.org/10.1007/978-3-319-48532-4_4). [arXiv:1512.06706v1](https://arxiv.org/abs/1512.06706v1); [author bibliographic page](https://erikdemaine.org/papers/Dissection_JCDCGG2015full/) (abstract and bibliographic data inspected).

The authors establish hardness for dissection between simple orthogonal polygons, including hardness of approximation. This is relevant to the general minimum-piece problem, but the inspected abstract does not give a Jordan-versus-polygonal minimum separation. We do not use its complexity theorem or extrapolate it to arbitrary Jordan boundaries.

The classical Wallace–Bolyai–Gerwien theorem guarantees some finite polygonal dissection of equal-area polygons, not preservation of the minimal number of pieces. It is unnecessary for our numerical upper bound, which is established by the explicit rectangle construction and appendage pieces in PROOF.md, Section 6.

## 3. Provenance of the construction and independence of the proof

The following fixed repository inputs were read as mathematical leads, not accepted as lemmas:

- [Round 04: IET-REALIZATION](https://github.com/tara-sooo/math/blob/9d270cfc3f8321799c6e8c54b9d2ae79b5a7d592/research/curved-polygonal-dissection-equivalence/ROUND-04.md), Section 5.
- [Round 05: IET-GROUP-OBSTRUCTION](https://github.com/tara-sooo/math/blob/bb0237cf90f0851e7f57819173e2981d4b353743/research/curved-polygonal-dissection-equivalence/ROUND-05.md), Sections 6–7 and the tensor synchronization argument.
- [Round 06: TAG-FORCE and main theorem](https://github.com/tara-sooo/math/blob/38f93b2540ac334384f882e7e9c942b98c1ce25c/research/curved-polygonal-dissection-equivalence/ROUND-06.md), Sections 1–4.

The construction is the same basic IET-and-tags mechanism, not a claim that it was newly invented independently of the fixed inputs. Independence here is logical: PROOF.md contains every special mathematical premise and proves each of them within the manuscript.

In particular the reconstruction explicitly separates open first-return branches from endpoint conventions under coordinate reversal; proves positivity of every inverse-image length vector, tower coverage, refinement, ordering and uniform convergence of the conjugacy; preserves countably many nonvanishing constraints by quantitative tail bounds; marks every bounded oblique segment by finitely many full seed cosets of the actual integer translation group; and derives exact motion forcing from whole closed-square ownership and two-sided containment rather than from approximate area matching. No general finite-residual or polygonalization result is invoked.

## 4. Novelty and validation boundary

Targeted searches for curved versus polygonal minimum dissections, essential curved cuts, and exact optimality of polygon dissections, followed by inspection of the primary sources above, identified close candidate examples and motion-restricted constructions but no verified prior proof of a strict gap of unrestricted minima for two simple orthogonal polygonal Jordan disks in the exact model used here.

This is a limited literature finding, not an exhaustive priority claim. A prior result could exist outside the sources retrieved, including in older recreational geometry literature, unpublished communications, or work indexed under different terminology. The 2023 three-piece candidate is specifically left unresolved here. Mathematical validity of the self-contained theorem does not depend on establishing novelty.

The manuscript supplies a paper proof with exact finite algebra checks. It has not been formally verified in a proof assistant or independently peer reviewed. The first-stage IET proof leaves the exact orthogonal polygonal minimum within 6–27 and the existence of a convex-parent example undetermined. The least possible Jordan count of a strict gap is settled by the subsequent three-piece and two-piece results in Section 5 below.

## 5. The three-piece result and the two-piece threshold

The subsequent paper proves a stronger unrestricted gap, $(d_J,d_{\rm poly})=(3,4)$, and proves the universal equality at $d_J\le2$ even for nonrectifiable Jordan boundaries. The IET argument above remains an independent proof for orthogonal parents, including a translation-only gap.

**[Moise]** Edwin E. Moise, *Geometric Topology in Dimensions 2 and 3*, Graduate Texts in Mathematics 47, Springer, 1977, [DOI 10.1007/978-1-4612-9906-6](https://doi.org/10.1007/978-1-4612-9906-6). Chapters 5 ("The Jordan curve theorem", pp. 31–41) and 10 ("The Schönflies theorem", pp. 65–70); the publisher's table of contents was inspected. The relevant classical theorem is the planar ambient Jordan–Schoenflies theorem: a Jordan curve in the plane is carried to a round circle by a plane homeomorphism, with its two complementary regions carried to the corresponding complementary regions. The equivalent spherical disk statement follows by compactification. This is the only substantive external topological theorem used for the two-piece proof. In particular it does not assume that the curve is rectifiable or polygonal. The finite star incidence argument, selection of straight carriers, stabilization of matched arcs and simultaneous replacement are proved in the manuscript.

For a directly accessible statement of the same ambient theorem see Michał Lasoń, Piotr Micek, Arkadiusz Pawlik and Bartosz Walczak, "Coloring Intersection Graphs of Arc-Connected Sets in the Plane", *Discrete & Computational Geometry* **52** (2014), 399–415, [DOI 10.1007/s00454-014-9614-5](https://doi.org/10.1007/s00454-014-9614-5), Section 2 (publisher HTML; the paragraph introducing the Jordan–Schönflies theorem). This is a reference for the standard statement, not an imported theorem about dissections.

The elementary planar counting fact used in the two-piece proof is nonplanarity of $K_{3,3}$ (equivalently Euler's bound on simple bipartite planar graphs). The winding number used there is the degree of a loop in the complement of a point, defined for continuous loops; for a positively oriented Jordan curve it is one inside and zero outside, and it is additive under oriented path concatenation and invariant under homotopy avoiding that point. No line-integral formula or measure of a Jordan boundary is required.

**Three-piece precedent rechecked.** [ST], Section 13, printed p. 30 (PDF page index 30), both text and figure inspected on 2026-12-12, is especially close to the new result: the figure attributed to David desJardins has three pieces and uses a circular boundary. The authors explicitly present necessity of the curved piece as apparent, not as a lower-bound theorem. Their earlier Fig. 56 contains three holes and is outside the simple-parent model. Their subsequent no-turnover conjecture does not concern unrestricted reflections. The new theorem proves a strict gap in the same general simply connected setting as Fig. 57 but for a different explicitly constructed family, and proves that the least possible Jordan count for such a gap is three. It does not prove the minimality of the particular desJardins example.

[DKU], proceedings HTML, Section 6, was also rechecked: the polygonal optimality result leaves the curved-piece and turnover questions for the equilateral triangle and square as separate questions. Our nonconvex counterexamples do not answer them. Targeted searches for three-piece common dissections, necessary curved cuts and polygonal lower bounds did not identify an earlier proof of an unrestricted $(3,4)$ gap or of the universal two-piece equality in the exact arbitrary-Jordan model. This is a limited finding, not a claim of exhaustive priority.

**Fixed source provenance (not mathematical dependencies).** The sector exchange, folding and markers were reconstructed from [Round 07](https://github.com/tara-sooo/math/blob/32cf976a02aac9365e2e7fd4a04abc3ff759144e/research/curved-polygonal-dissection-equivalence/ROUND-07.md). The two-piece result was reconstructed from [Round 01, finite synchronization and two pieces](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), restricting the proof to the three-disk spherical partition and avoiding any invocation of a general finite-residual theorem. All special lemmas used in the new result are proved in THREE-GAP.md and the integrated PAPER.md. PROOF.md retains the prior self-contained IET proof; its conclusions imply the same count bounds when only translations are allowed, because both constructive upper bounds use translations and the lower bounds hold without any restriction.

**Scope of amplification.** For the prescribed set of three rotations the polygonal count is exactly $M+2$, while the Jordan count is three. For the very same parents, allowing a fourth rotation gives four polygonal pieces for every $M$. The restricted unbounded ratio and difference are not evidence of unbounded unrestricted counts. No claim about convex or regular polygon parents, exact orthogonal minimum beyond 6–27, or unrestricted unboundedness is made. The proofs are paper proofs, not formally verified or independently refereed.
