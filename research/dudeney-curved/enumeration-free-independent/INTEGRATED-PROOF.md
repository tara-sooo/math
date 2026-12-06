# Enumeration-free curved Dudeney lower bound — integrated paper route

2026-12-06 JST. Round 02 integration. This document assembles the lower-bound proof from the pinned previously proved geometric and topological lemmas and the new exterior exclusion. It is not an independent reproof of every inherited lemma and has not been checked by Lean. In particular, the Jordan-topological extraction and finite-residual saturation remain substantial inherited proofs.

## Statement

An equilateral triangle cannot be dissected into a square by three or fewer closed Jordan disks and individual plane isometries, allowing orientation reversal. Both placements have exact closed covers and pairwise disjoint interiors. Neither rectifiability nor zero boundary area nor equal total area is assumed. Four suffice by the existing explicit witness, independently of this lower bound.

Pinned sources:
- Statement: [Statement.lean](https://github.com/tara-sooo/math/blob/a9e560aeba72893dd021eaf1afd3978f69ba3ec5/research/dudeney-curved/statement-audit/Statement.lean).
- Compression R2, R4, R5: [pinned compression directory](https://github.com/tara-sooo/math/tree/7c6333b9a859903d23d6d8aa7310a9a4ff391139/research/dudeney-curved/proof-compression).
- Independent audit and follow-ups: [pinned audit directory](https://github.com/tara-sooo/math/tree/ee2d73d24411b318b507774f99209a5437d0f015/research/dudeney-curved/independent-audit-2026-12-05).
- [Round 01](https://github.com/tara-sooo/math/blob/d4f97d2f21b3fea579ac28b3c80bb006104c811a/research/dudeney-curved/enumeration-free-independent/ROUND-01.md).
- [Round 02](ROUND-02.md).

Below, a named earlier lemma is invoked with its actual hypotheses; references are not appeals to an enumerative conclusion. This is a modular paper proof.

## A. Geometric reduction and finite synchronization

Normalize the triangle T to side 2 by a common similarity. Invoke R2's two-crosscut extraction for three Jordan disks, with arbitrary Jordan–Schoenflies; it yields actual finite seam topology with the port equation j_X+q_X+d_X=4 (j_X counts exterior junctions including split tips, q_X interior triples, d_X double exterior ports). Use the weighted-area argument: a point off the outer boundary and the finitely many triple sites belongs either to one interior or two boundaries. Thus the sum of the piece weights 1_int(P)+1/2 1_boundary(P) is the target indicator almost everywhere. Isometry invariance and integration give equal area, hence S has side a=3^(1/4). This argument explicitly allows boundaries of positive Lebesgue measure.

Since the diameter sqrt(2)a of S is strictly less than 2, any piece contains at most one T tip; at least three pieces are needed. For three pieces the T tips have distinct sole owners and each T side has a true junction. Invoke the R2 opposite-S-tip exclusion; no owner contains opposite S tips. Consequently j_T>=3, j_S>=2, at most two S tips are split, and j_S=2 means two opposite open-side junctions with no split tips.

Use the R2 selected-maximal-straight skeleton and the genuine-pass score in R3 (the analytic score lemma, not its finite model checker). The selected skeleton is finite by the compact-circle packing argument, not by a bound on all straight segments. There are at most two genuine passes. The analytic exterior Connected lemma (FOLLOWUP-02-CONNECTED-AND-FIELD §§1–3) and FOLLOWUP-03-STRAIGHT-RETURN supply finite positive-length exterior interval pairing, actual relative isometry words and positive T-to-S cross length. There are k<=f<=2 added exterior cuts, where f is the genuine-pass count. Align S to T by a relative word of a cross pair, so every exterior direction is a multiple of pi/6.

Invoke R4's finite-residual saturation theorem, then R5's actual retained arcs, true first-exit angles and pointwise matching, not a hypothetical polygonal replacement. Use the full analytic Connected theorem (FOLLOWUP-02-CONNECTED-AND-FIELD §4). FOLLOWUP-04-SYNCHRONIZED §§1–3 supplies synchronized subdivision of all pass chains. All retained atoms now have whole intrinsic matches between placements and whole shared twins on internal seams. The finite actual corner graph D' retains every physical corner occurrence, including angle-pi through occurrences and new flat cuts. Its degree-one sites are unsplit tips and added cuts; the degree-three sites are triples and double ports. Every added exterior cut is in the component of its genuine pass.

The exact budgets are
```
D_X = 4-j_X, D=8-j_T-j_S<=3,
L_T=3+j_T+k_T, L_S=4+j_S-s+k_S,
2m=L_T+L_S, k=k_T+k_S<=f<=D,
L_T<=8, L_S>=5, 6<=m<=7.
```
The score rules also give k=2 => (D,j_T,j_S,s)=(3,3,2,0). Here m counts actual positive-length pairs, not candidate models. Each exterior interval lies on one target side. The original piece boundaries are still arbitrary Jordan arcs.

## B. Surface, mixed-infinite exclusion and exterior sign

Use the capped boundary-annulus surface of FOLLOWUP-04-ENDPOINT-SURFACE §§3–4. It has Euler characteristic -2 and Euler genus 4. It is orientable for uniform original determinant signs, nonorientable for mixed signs. Write M for the surface, N for the regular neighborhood of the actual exterior return bands and two caps. It is connected by positive cross transfer. If c is its number of boundary circuits (exactly exterior endpoint classes), then chi(N)=2-m and Euler genus e(N)=m-c.

The map q from M to the theta graph (one edge per owner) is onto on fundamental groups, as in FOLLOWUP-05-MIXED-INFINITE §3.1. Let F be the rank-two free group pi_1(theta). The linear holonomy representation factors through F; let Hlin be its image. The orientation character on M is the determinant character (FOLLOWUP-06-PLANAR §2). For closures C_i of complementary components,
```
4-e(N)=sum_i (2(b_i-1)+e_i),
```
where b_i>=1 and e_i>=0 are their boundary counts and Euler genera.

### B1. New compression of the mixed-infinite genus estimate

Invoke FOLLOWUP-05-MIXED-INFINITE §§1–2: in the mixed-sign infinite-order rotation regime, Hlin is infinite dihedral with rotation generator lambda and a reflection R, and exterior linear transports after alignment have only values I,R. Thus the nonzero character lambda -> 1, R -> 0 in Z/2, pulled back through the free group F, vanishes on pi_1(N).

If e(N)=4, all complementary components are disks. Attaching disks gives a surjection pi_1(N) -> pi_1(M), contradicting nonzero character. If e(N)=3, the complement consists of a single Möbius band and disks. Cap the disk boundaries of N. The remaining compact N0 has Euler genus 3 and one boundary, hence is nonorientable of genus 3. Its group has crosscap generators x1,x2,x3 and boundary word x1^2 x2^2 x3^2 (up to inversion). Gluing the Möbius band adds one generator t and the relation x1^2 x2^2 x3^2 t^(±2)=1, with possible choice of orientations. Map to F and abelianize in Z^2:
```
2(X1+X2+X3 ± T)=0.
```
Torsion freeness implies T=±(X1+X2+X3). The character, being a homomorphism from F to Z/2, factors through Z^2 and vanishes on all Xi, hence on T, hence on every generator of pi_1(M). Contradiction. This replaces the relative Poincaré-duality and cup-square calculation in §3.2 of that follow-up; no use of duality is needed.

Therefore e(N)<=2. Apply FOLLOWUP-05-MIXED-INFINITE §§4–5, which uses the exact endpoint angle counts and the small number of exterior intervals to exclude the mixed-infinite regime. Its remaining proof does not use the former duality argument.

### B2. All exterior transports preserve orientation

Invoke FOLLOWUP-05-SPLICE §1, with synchronized atoms from A. In the remaining mixed case the relative rotation has finite order. If any exterior transport reverses orientation, its multiplier in the aligned frame is a root of unity, and the relative reflection multiplier is therefore a root of unity too. All linear matrices then have entries in a finite real cyclotomic field K0. The same field condition holds if uniform signs have finite-order relative linear group.

For completeness, the projection obstruction used here is elementary linear algebra. a is not totally real algebraic by the irreducibility of X^4-3 (Eisenstein); a real cyclotomic subfield is totally real. Choose K0-linear ell:R->K0 with ell(1)=1 and ell(a)=0. Apply it coordinatewise. For each directed atom p->q use det(P(p),P(q)). On each closed owner boundary the translation terms telescope; the determinant of the linear isometry is canceled by reversing positive traversal in the orientation-reversing case. Internal whole twins cancel. Exterior straight subdivisions telescope because their directions belong to K0. The projected T boundary has double area 2sqrt(3); the projected S boundary collapses to a point, giving zero. Contradiction.

Thus every exterior transport preserves orientation and, if signs are uniform, Hlin is infinite. Use positive order on T and negative order on S. All matches reverse these global orders. No use of the old Half/Anchor/Connected model enumeration has occurred.

## C. Genus and exceptional classes

### C1. Genus bound without cohomology

N is orientable since all exterior transports preserve orientation. Therefore e(N) is even. If e(N)=4, all complementary components are disks and pi_1(N) surjects onto pi_1(M). But every loop in N has linear holonomy in the finite group of twelfth roots of unity U12, because its band transports have that property after alignment. Surjectivity would imply Hlin is a subgroup of U12. This contradicts mixed signs, or infinitude in the uniform-sign case. Hence e(N)<=2. This argument replaces the uniform-sign character argument and the mixed-sign higher-genus arguments wherever only this bound is needed.

Invoke FOLLOWUP-05-RANK-AND-PLANAR §§1–3: all corner components are trees or unicyclic; the component Y of the three T tips is a tree. In the planar case the exterior transports localize to one T side for cross pairs, with the other two fully self-paired. Invoke the complete planar exclusion FOLLOWUP-06-PLANAR §§3–6 (with its ribbon/holonomy lemma §2). Therefore e(N)=2, c=m-2.

### C2. Exactly two nontrivial endpoint holonomies

Use FOLLOWUP-06-GENUS-ONE §§1–2 only. The rank/leaf budget permits at most one unicyclic component to contain two exterior circuits. All nontrivial rotational endpoint holonomies belong to such a component by the ribbon lemma. If all endpoint holonomies were trivial, the glued two-face torus would support a rotation local system without punctures. The projected exterior edge vectors from B2 are a closed cocycle. Its holonomy is nontrivial because some T-T pair exists (6>4a), and no two positive T side directions are antipodal. Integrating on the universal cover gives an affine action of Z^2; commuting plane isometries with at least one nonidentity rotation share its fixed point. After shifting the potential to that fixed point the edge cocycle is exact in the local system. The two face determinant sums cancel along paired edges, but their projected areas are unequal. Contradiction. This is the direct potential proof of that follow-up, not an additional topological cohomology theorem.

Thus there are exactly two exceptional exterior classes, H1,H2, in one annular corner component H, with inverse rotational holonomies up to conjugation. The angle congruence gives their possible orders 2 or 4, as neither contains a T tip.

### C3. Annulus and half-turns: exact rotation order is unnecessary

Invoke only FOLLOWUP-07-ANNULUS-COHOMOLOGY §2 for the actual complementary annulus. The Euler deficit is 2. A nontrivial boundary circuit cannot bound a disk; in the mixed case it cannot bound a Möbius band either (a one-sided core has reversing linear part, whose square is identity). Since there are two distinct nontrivial circuits, the complement is a single annulus joining them plus disks.

Cap the disk boundaries of N. Its remaining orientable genus-one surface has two boundaries, with fundamental group presentation using handle generators x,y and boundary c (the other boundary is determined). Joining by an annulus introduces t, with relation
```
[x,y] c t c^eps t^(-1)=1,
```
where eps=-1 in the orientable case and eps=+1 in the nonorientable case. The linear values of x,y,c are in U12. They together with t generate Hlin, since q_* is onto. The holonomy of c is nonidentity.

For uniform signs Hlin is abelian and infinite. It is a finitely generated abelian group of rotations, hence admits a nonzero homomorphism to Z killing finite-order elements. Compose with F -> Hlin. In the free abelianization Z^2 let X,Y,C,T be the images of x,y,c,t. X,Y,C lie in the kernel line of a nonzero integer linear form; T does not, since the four words generate the image and the character is nonzero. Map F to the integral Heisenberg group by sending its two free generators to the standard two generators. The central coordinate of a commutator of words with abelianizations A,B is det(A,B), up to the consistent sign convention. The orientable relation yields det(X,Y)+det(C,T)=0 (changing the convention for the annular commutator changes only the second sign). Consequently C=0. The abelian representation Hlin then maps c to identity, contradiction. This is the Round 01 §2 uniform-sign proof.

For mixed signs t is reversing and its linear action is a reflection. It conjugates any rotation to its inverse. The subgroup generated by the linear values of x,y,c,t therefore has its rotation subgroup contained in U12. Write n for the order of this subgroup; n divides 12. We do NOT need n=12 or any lower divisibility bound. Abelianize the nonorientable relation in Z^2 via F: 2C=0, hence C=0. If c had order 4, n would be 4 or 12 and the rotation-exponent parity character of the dihedral group of order 2n would take c to 1 (n/4 is odd). But every character from F to Z/2 vanishes on a word with abelianization zero. Contradiction. The only remaining nontrivial holonomy is order 2, so both exceptional classes have half-turn holonomy.

In particular we can omit the split-field theorem, finite-rotation divisibility, all refinements of the reversing multiplier and exact-order-12 proof. The endgame below uses only half-turns, not the order of Hlin.

## D. Endpoint rigidity and final contradiction

Use FOLLOWUP-08-NO-CLOSED-ARCS §§1–2 only. The degree formula summed over components gives exactly m-4 trees:
```
L=7-s+k, D=8-j_T-j_S,
2(number of trees)=L-D=2m-8.
```
Every tree has an exterior leaf and exactly one exterior class. H has the two remaining classes; any other unicyclic component is invisible. No assertion of actual polygonality or of absence of invisible internal components is required.

Use FOLLOWUP-07-ENDPOINTS §§1–4: the half-turn angle congruence, flag-cycle rules and charge/leaf budget imply at least one singleton flat, and forbid both exceptional singleton flats from being added cuts. Both original singleton flats on the same polygon are forbidden by charge. The union of Y and H cannot contain all four S tips. The precise residual contract is in ROUND-02 §1 (except that the m=7 clause follows in D2 below).

### D1. Six pairs

The exterior side degree baseline is (2,2,2;1,1,1,1). With 12 intervals and L_S>=5, either every degree is at most two, or the only profiles with a degree-three side, up to ordering, are (2,2,2;3,1,1,1) and (3,2,2;2,1,1,1).

For maximum degree two, invoke ROUND-01 §5 with only the elementary multigraph lemma: degree at most two gives paths and cycles (including loops/double cycles); summing length demands across a bipartite component and irrationality of a implies equal T counts and equal S counts in its two parts. The pure-S-path/mixed-triangle alternative is replaced by ROUND-02 §8, not the mixed-area argument. An opposite full S pair and a self-paired split side close two S tips into their own class. When that class is a tree with at most two leaves, it has no branch and no T charge, contrary to its positive S charge. This excludes the remaining alternative. For the two branching profiles invoke ROUND-01 §§10,12: their proof uses only full-side lengths, class matching, leaf/charge and positivity. Hence m=6 is impossible.

### D2. Seven pairs

ROUND-01 §14 supplies the exact endpoint inventory, using the degree and half-turn angle congruences alone: all four S tips unsplit, k=D-1, five classes Y,U,V,H1,H2 (three T tips in Y, two S tips each in U,V, no tips in H1,H2). The seven exterior flats are distributed (3,1,1,1,1), one three-flat class and four single-flat classes.

Apply ROUND-02 §§2–6. Its component charge equations combine both placements' branch counts and added cuts into z=b_T-K_T:
```
Y: F_S-F_T=1+2z
U,V: F_T-F_S=1-2z
H: F_T-F_S=-2z.
```
Since b_T(all)<=1, a single-flat tip class lying wholly on S consumes the only T branch and its flat must be added. A single-flat S-tip class with its flat on T instead forces two cross intervals to two different S tips. A singleton exceptional flat self-pairs its adjacent intervals.

Full S sides are nonadjacent because all S tips are unsplit and no owner contains opposite tips. A full S side can pair only to another full S side or to an inner T interval (neither endpoint a T tip). Count the full S sides:
- Two full sides crossing would use two separate inner T intervals, by 2a>2, and force two distinct T flats in each of U,V, contrary to the unique triple class.
- Two opposite full sides paired to one another consume one flag of every S tip and identify each remaining side's tips. The single-flat tip-class rule fixes the outer partner intervals. Section 4 eliminates a single-S class by positivity/adjacency, then the two single-T case and the one triple-tip-class case by side lengths or duplicate singleton/flat counts.
- Exactly one full S side forces p=4 T flats, degrees (3,2,2;1,2,2,2). The single full side crosses to the inner T interval. If both tip classes are single-flat, §5.1 forces either excess length or an unpairable Y-Y side. If one is triple, §5.2 reduces the cross count to one or three. The unique-cross loop is excluded by the charge inventory, and the three-cross case either violates tip identifications or forces y=a+x>a for a proper S interval.
- No full S side forces all seven sides to be degree two. Section 6 uses 3a<4 if Y is the triple class. Otherwise there are exactly two crosses incident to the single Y flat on S; the exceptional remaining case would give three endpoint classes for a six-interval reversed matching, impossible by permutation sign c' congruent to r+1 mod 2 with r=3.

These four structural alternatives are exhaustive by full-side count and the actual choice of cross versus internal full-side match; no pairing list is generated or checked. Thus m=7 is impossible.

By A, m is either 6 or 7. Contradiction. This proves the asserted three-piece lower bound by composing the pinned earlier lemmas with the new terminal proof.

## E. Dependency and audit summary

Required earlier pieces: R2 geometry/area/skeleton; R3 analytic pass-score only; R4 finite saturation; R5 true retained arcs/angles; FOLLOWUP-02 §§1–4; FOLLOWUP-03-STRAIGHT-RETURN; FOLLOWUP-04-ENDPOINT-SURFACE; FOLLOWUP-04-SYNCHRONIZED §§1–3; FOLLOWUP-05-MIXED-INFINITE §§1–2,4–5 and theta-map construction; FOLLOWUP-05-SPLICE §1; FOLLOWUP-05-RANK-AND-PLANAR §§1–3; FOLLOWUP-06-PLANAR; FOLLOWUP-06-GENUS-ONE §§1–2; FOLLOWUP-07-ANNULUS-COHOMOLOGY §2; FOLLOWUP-07-ENDPOINTS; FOLLOWUP-08 §§1–2. Earlier proof-compression files are at the fixed compression commit; all follow-up filenames are in the fixed audit directory.

Removed from this route:
- finite cover/pairing generator, Hall or LP certificates, model-checker Half/Anchor/Connected event, and external polygonal lower-bound theorem;
- FOLLOWUP-04-SYNCHRONIZED §4 mixed-area identity Q-ref; Round 01 rational norm and cycle-wedge calculations;
- split-field and finite rotation divisibility theorems, precise affine multiplier and glide restrictions, exact order 12;
- relative duality, twisted-coefficient cohomology, isotropic intersection forms and their cup-square arguments at the surface genus and annulus stages;
- FOLLOWUP-08 §§3–4 actual polygonality / unique non-grid-angle cycle and all downstream arguments requiring actual polygonal pieces.

Remaining substantial dependencies: arbitrary-Jordan two-crosscut extraction, finite residual saturation, finite synchronization, compact-surface classification and van Kampen presentations, real cyclotomic projection (two uses), and the pinned analytic geometric arguments. The torus local-system step is proved via an explicit equivariant potential, not an assumed vanishing theorem. The proof is enumeration-free, not case-free or purely elementary Euclidean.

Audit status: the terminal 6- and 7-pair proof and the presentation-based substitutions were checked against their explicit input contracts. This integration traces the mathematical dependency chain and excludes the computational branches. It does not constitute a fresh complete line-by-line audit of all pinned geometric proofs, independent expert refereeing, or a Lean build. If any inherited lemma is later corrected, the corresponding interface must be rechecked. The theorem statement, earlier branches and existing Lean files were not changed.
