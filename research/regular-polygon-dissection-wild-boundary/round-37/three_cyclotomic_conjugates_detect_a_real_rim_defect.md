# Three relative conjugates can force an ordinary signed affine rim defect for one whole host

**One-host theorem.** Use the actual normalized group \(G\) of the three motions, allowing reflection. Suppose, after choosing coordinates, every affine offset lies in \(M=\beta K_0\), \(\beta>0\), where \(K_0\) is a conjugation-stable, countable subfield of \(\mathbb C\), and every actual linear part preserves \(M\). One can use the small, finitely generated actual coefficient field of the [three-motion normal forms](../round-34/endpoint_flag_moment_and_infinite_corners.md#3-arithmetic-contradiction-and-motion-regimes), **not** a field containing all roots of unity. In the all-direct case one may use \(\mathbb Q(u,v)\); in the mixed rotation/reversing normal form one may use \(\mathbb Q(u,r)\), including the normalized reversing phase (a general glide bearing is not free to be omitted). For the elementary degree bounds below \(K_0\) itself need not have finite degree over \(\mathbb Q\).

Take two distinct equal-area regular polygons, with any centers and true rim orientations. For either host with \(k\) sides, put
\[
 E_k=K_0(\zeta_k),\qquad
 A_k=\{a\bmod k:\zeta_k\mapsto\zeta_k^a\text{ is a }K_0\text{-automorphism of }E_k\}.
\]
If all **ordinary** signed affine rim coordinates vanish, then
\[
             [E_k:K_0]\le4\quad(k\ {\rm even}),\qquad
             [E_k:K_0]\le8\quad(k\ {\rm odd}).                       \tag{1}
\]
The criteria in §3 are stronger at small degrees. For even \(k\) with at least three distinct conjugates, \(A_k\) must be contained in one additive coset of a three-element or a four-element subgroup of \(\mathbb Z/k\mathbb Z\). For odd \(k\), a single triple failing the explicit eight-value test already excludes zero defect. The conclusion is about a real ordinary length imbalance on an **actual affine-line orbit**, not just about infinite vertex components or a nonequivalence of abstract stars. It does not require a large number of exclusive vertices, a true side shared with the other host, an assumption on triple badness, a finite angular group, or a prescribed origin for either polygon.

In particular after fixing such a finitely generated motion coefficient field, every sufficiently large \(k\), **uniformly in the other unequal side count and in both host placements**, forces a nonzero ordinary signed affine defect. In a hypothetical three-core witness the [physical localization](../round-36/physical_localization.md) then requires approach from positive true rim arclength, in the very same full component closure, to a genuine simultaneous triple-bad site in a physically infinite bad-only component. This already rules out all-finite bad-only behavior including at nondegenerate true triples, not the remaining infinite case. The second host is used for the irrational ratio of the two side lengths; the geometric/algebraic obstruction after that separation is entirely from the one tested host.

If the actual angular group is finite and the true sliding directions of the *tested host* all have offset projection rank at most two, then failure of the test in (1) or §3 forces a nonzero **finite-stabilizer localized signed interval count** as well. A genuine arbitrary-core witness with its supported bounded area allocation therefore needs a nondegenerate straight triple-bad segment, all points of infinite full physical component, even for one of the standard second-flag arithmetic exceptions if the single-host test succeeds. The conclusion is likewise an actual rank-two fractional **impossibility** if all the tested host's true directions (not just its sliding ones) have rank at most two. The latter sufficient condition should not be confused with the more broadly applicable sliding-only condition.

## 1. All support numbers, including a single center correction for odd stars

Write \(H\le O(2)\) for the actual angular image, possibly infinite. For a selected true outward unit normal \(w\) let \(D(w)=\{w\cdot z:z\in M\}\subset\mathbb R\); this is a countable \(\mathbb Q\)-vector space. For a true flag at location \(x\) with unit normal \(\nu\), and fixed \(a\in\mathbb R\), use
\[
 \Psi_{w,a}(x,\nu)=
 \sum_{\substack{Q\in H\\Qw=\pm\nu}}
        (\nu\cdot Qw)\,{\bf1}_{\,a+D(w)}\big((Qw)\cdot x\big).
\]
The sum has at most four terms *even for infinite \(H\)*, since the image of one unit vector with orientation sign and the determinant determines an orthogonal matrix. This is bounded, odd in \(\nu\), depends only on the oriented affine line, and is Borel by countability. It is actual-word invariant: under \(x\mapsto Q_0x+b\) reindex by \(Q\mapsto Q_0Q\); the extra projected offset belongs to \(D(w)\) since the linear parts preserve \(M\). With zero ordinary affine profile it has equal integrals on the two true rims. Consequently the sum of signed lengths over all \(Q,e\) whose matching true side has support height \((Qw)\cdot x_e\in a+D(w)\) agrees for the two hosts. Their true side-length ratio is irrational for distinct equal-area regular polygons (see [the scale proof cited in the fractional height theorem](fractional_resonant_rim_heights.md)). Hence at each coset the signed **integer counts** cancel separately on the two hosts. All incidence lists used for true sides are finite.

Now apply this for the same tested host at each successive outward normal \(w_j=w_0\zeta_k^j\). Summing its signed heights in \(\mathbb R/D(w_j)\) gives
\[
                   M_j r+V_j\cdot c\ \in\ D(w_j),
 \qquad V_j=\sum_{(Q,e)}\nu_e,\qquad M_j=\#\{(Q,e)\},
\]
where \(r,c\) are the true apothem and center. Each incidence contributes \(\nu_e\cdot x_e=r+\nu_e\cdot c\) regardless of sign. For even \(k\), the antipodal sides pair at every participating \(Q\); thus \(V_j=0\) and \(M_j>0\). Take \(c_*=0\).

For odd \(k\), the normal star \(N\) and \(-N\) are disjoint. An orthogonal map sending one element of \(N\) to a member of \(N\cup(-N)\) takes the *entire* star to \(N\) or \(-N\), by the regular spacing and the direct/reversing forms. The finite list \(U=\{Q\in H:QN=N\text{ or }-N\}\) is therefore the **same for every \(j\)**. Put \(\epsilon_Q=1\) or \(-1\) respectively. Each such \(Q\) contributes one side with outward normal \(\epsilon_QQw_j\), so \(M_j=|U|\) and one may take \(c_*=|U|^{-1}\sum_{Q\in U}\epsilon_Q Q^{-1}c\). This works even in a mixed group or when some true lines coincide after an actual word; no sign can be selected differently for different vertices. In both parities, division by \(M_j\) in the vector space \(D(w_j)\) gives
\[
                      r+w_j\cdot c_*\ \in\ D(w_j)
                      \qquad(0\le j<k).                              \tag{2}
\]
Geometrically all \(k\) actual normal tests for one copy with center correction \(c_*\) must be support projections of the same scalar field module, not \(k\) independently chosen real offsets.

## 2. Descending the affine equations to a cyclotomic extension

Write \(\zeta=\zeta_k,\ E=E_k\). From (2), express each support projection as \(\operatorname{Re}(\overline{w_j}\beta b_j)\) for \(b_j\in K_0\). Relabeling the indices \(j\mapsto-j\) and dividing by \(r>0\), one obtains
\[
       1+Z\zeta^j+\bar Z\zeta^{-j}
            =T b_j\zeta^j+\bar T\bar b_j\zeta^{-j},\qquad 0\le j<k. \tag{3}
\]
Initially \(T=\overline{w_0}\beta/(2r)\) and \(Z=\overline{w_0}c_* /(2r)\) are arbitrary complex numbers. For even \(k\), \(Z=0\).

There is a solution of (3) with \(T,Z\in E\), **without** requiring that the actual parameters be algebraic. Treat the barred variables as independent unknowns: the finite linear system has coefficients in \(E\) and is consistent, so row reduction gives a solution in \(E\). Conjugating and interchanging the paired variables gives another solution; average to make them genuine conjugates. In the even case omit the two \(Z\)-columns from the outset. Its \(T\) cannot vanish, since summing all \(j\) would give \(k=0\) when \(T=0\) (the two geometric sums of powers of \(\zeta\) vanish). Thus the conjugate coefficients \(T_i\) below are nonzero. This descent does not require any linear independence of the true polygon center and offset.

The cyclotomic extension \(E/K_0\) is finite Galois (the cyclotomic field is a splitting field in characteristic zero), with the faithful exponent subgroup \(A_k\). Its automorphisms commute with complex conjugation on \(E\), by checking \(K_0\) and \(\zeta\). For three distinct exponents \(a_i\in A_k\) put \(T_i=\sigma_iT,\ Z_i=\sigma_iZ\). For every \(j\) the determinant of the three rows
\[
 \left(T_i\zeta^{a_i j},\
       \bar T_i\zeta^{-a_i j},\
       1+Z_i\zeta^{a_i j}+\bar Z_i\zeta^{-a_i j}\right)
                                                                    \tag{4}
\]
vanishes: its third column is \(b_j\) times the first plus \(\bar b_j\) times the second, by (3). If the signed frequency \(a_i-a_l\) occurs just once among the six ordered differences and also does not occur among the additional frequencies of the \(Z\) terms, its nonzero coefficient \(\pm T_i\bar T_l\) makes this impossible. Indeed the \(k\) functions \(j\mapsto\zeta^{vj}\), \(v\in\mathbb Z/k\mathbb Z\), are linearly independent; sum against \(\zeta^{-vj}\) over the full cyclic list. This is a finite linear identity, not an asymptotic Fourier decay assumption on a piece boundary.

## 3. The small modular tests

For even \(k\) there are no \(Z\)-frequencies, so in every triple of exponents all six directed differences must have multiplicity at least two. Such three points are contained in a coset of an additive cyclic subgroup of order 3 or 4. In fact at most one unoriented pair can have involutive difference. Another directed difference without a singleton must repeat for a non-reversed pair, making the points a progression \(x,x+d,x+2d\). Its differences are \(d,-d\) twice each and \(2d,-2d\) once each, counted before possible coincidences. Thus either \(2d=\pm d\) or \(2d=-2d\); since the points are distinct, \(d\) has order 3 or 4. If \(A_k\) contains an order-three *difference*, every third point must be in its one three-element coset; a four-element subgroup cannot contain that difference. Otherwise any admissible triple supplies an order-four difference, which similarly pins every further exponent to its one four-element coset. This proves both the degree-four bound and the sharper coset test, with no restriction needed when there are only one or two exponents.

For odd \(k\), choose distinct \(a,b\in A_k\) and a third \(c\). The difference \(a-b\) is not its own negative. It is unique among the six ordered differences if \(c\ne 2a-b,\,2b-a\), besides \(a,b\). The extra frequencies in (4), if present, are among
\[
        \pm(a+b-c),\qquad\pm(a-b+c),\qquad\pm(-a+b+c).
\]
Coincidence with \(a-b\) would require \(c=0,\,2a,\,2b,\,2(a-b)\) or \(-2(a-b)\). The residue zero is not an exponent. Thus the existence of any
\[
     c\in A_k\setminus\{a,b,2a-b,2b-a,\,2(a-b),-2(a-b),\,2a,2b\}     \tag{5}
\]
contradicts (4). In particular any nine exponents suffice, proving (1). Also the even-case triple test works for any odd host with \(c_*=0\), e.g. when a nonidentity true normal-star rotation belongs to \(H\), by invariance of the averaged vector.

For a finitely generated field \(K_0\), its algebraic constants form a number field (finite degree over a rational function field after taking a transcendence basis bounds degrees of all algebraic subextensions). Its intersection with the cyclotomic field is finite. Therefore
\([K_0(\zeta_k):K_0]=[\mathbb Q(\zeta_k):\mathbb Q(\zeta_k)\cap K_0]\to\infty\) as \(k\to\infty\), since the cyclotomic degree tends to infinity. This gives the stated one-host uniform quantifier. It is not uniform over arbitrary varying normalized angle fields.

## 4. Fractional sharpening and a small exceptional pair

At finite \(H\) admit a genuine bounded fractional allocation, as required by the [actual arbitrary-core reduction](../ROUND-08.md). If each *tested* true \(w_j\) has projection rank at most two, the [rank-two section identity](rank_two_fractional_rim_discrepancy.md) supplies the coset-by-coset signed cancellation used in §1, even without a zero ordinary affine profile. Its finitely generated offset group is contained in \(D(w_j)\), so the coarser coset sums still vanish. Thus (1) is necessary for a fractional allocation under this all-directions rank condition.

For the sliding-only rank condition, assume for contradiction that every finite-stabilizer localized interval count vanishes. On each nonsliding true direction all actual affine line stabilizers are finite. The integral of its zero interval counts yields zero ordinary coordinates, including oriented classes with an actual normal reverser (already zero). This gives the §1 coset tests restricted to that direction orbit. On the sliding directions the bounded fractional height identity again gives the §1 tests. This supplies (2) for the whole star and contradicts the stated modular violations. R35 and R36 now apply on the nonzero finite-line interval as in the [hybrid endpoint proof](endpoint_flags_force_a_physical_signed_rim_defect.md). This did not discard an actual tangent-translation orbit just because an invariant there is hard to distinguish pointwise.

As an example take \(k=12,\ K_0=\mathbb Q(\zeta_5)=\mathbb Q(\zeta_{10})\), with the other host of **any** different regular side count. The exponent set on \(\zeta_{12}\) is all of \(\{1,5,7,11\}\) by the coprime cyclotomic conductors. Its subset \(\{1,5,7\}\) is in neither a three- nor a four-element additive coset (e.g. the difference \(7-5=2\) has order six). The ordinary affine rim profile therefore has nonzero defect at any two placements. For a finite cyclic angular group of order 5 or 10 with a single offset module, and the corresponding one-offset mixed class, the sliding-rank hypothesis follows from [the projection kernel computation](endpoint_flags_force_a_physical_signed_rim_defect.md#4-explicit-angular-family-and-limits). The square–dodecagon pair is included here although it was an exception to the usual negative-conjugate scale test. This is a specific necessity/exclusion of the zero-defect branch of that pair, **not** a solution for all its poses, still less for the full dissection conjecture.
