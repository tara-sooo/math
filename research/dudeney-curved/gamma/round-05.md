# γ round 05 — exclusion of mixed odd rotation orders coprime to three

2026-12-04 JST. Independent paper proofs, awaiting integrator audit; not Lean-checked. Main arbitrary-Jordan problem remains open.

Plan: https://github.com/tara-sooo/math/blob/5408a2dff39f9e58f0b56122d64db4ddb317492e/research/dudeney-curved/round-05-synthesis.md (§§1,4,7–9).
Prior own report: https://github.com/tara-sooo/math/blob/ce1f9410375040d2ddd32607c17d4d7785d8dcf0/research/dudeney-curved/gamma/round-04.md (blob d86dbdcea92f3825f8c302cc4a951edfae5bc678; branch read matches).
Only own branch research/dudeney-curved-gamma, own round-05.md.

## Results

G17 — COMPLETE exclusion of a previously remaining motion family. In a common three-piece Jordan dissection of the side-2 equilateral triangle and equal-area square, with mixed relative determinants, the nonidentity preserving relative rotation cannot have finite ODD order n coprime to 3. This includes n=5,7,11,13 and all composite odd n coprime to 3, even when the pure translation subgroup is dense in the plane and the offsets pass G13's enlarged quadratic field test. All square orientations and affine offsets are covered. No external polygonal impossibility theorem, finite synchronization or regularity of cuts is needed.

G18 — remaining odd orders divisible by 3 (including n=3). In triangle-side coordinates with a reflection-linear group element conjugation, put K=Q(ζ_n), B=K∩R, β=Im ζ_n. The actual rational translation span U has the form X+iβ X with X a B-vector space of dimension two containing 1. Every square direction aligned with a triangle direction, every square direction preserved by a linear reflection, and every pair of perpendicular square directions exchanged by a linear reflection is impossible. In fact for any survivor both square direction orbits are unmatched and contain no reflecting aligners. The actual translation group V (not just a field span) contains an actual square chord D of length a and a vector Z with Im(conj(D) Z)=h. Writing U=K+K x, the real parameter x has degree exactly four over B, and there are γ∈K nonzero, k∈B nonzero, and a real x' with U=K+K x' such that
    D=γ(x'+iβ k),       x'^2=h/|γ|²-β² k².
This gives an explicit quartic radical and exact integral-module anchor; no full exclusion for odd multiples of 3 is claimed.

G19 — actual line/flag strengthening used in G18: if the preserving linear subgroup has odd order, neither square direction shares a triangle direction or admits any reflecting aligner to either square direction, then A11/A12 force D∈V and Z∈V as above. In particular h is the determinant of two actual translations and also the squared norm of one actual translation. This goes beyond coarse field span / support moment conditions and gives exact arithmetic constraints for every such odd-order candidate. We prove this directly on actual affine orbits, not by treating a dense quotient as a torus.

G20 — application to the two residual mixed E7 analytic center-graph rows of δ20 (R4). Their cyclic actual translation module implies enlarged field rank one even after converting the similarity frame to physical side-2 triangle units. Consequently they satisfy the same sum-of-two-squares coefficient-field obstruction as the preserving E7 rows; their rotation parameter must be algebraic, with even relative Cayley degree and no real roots at negative-h embeddings. Their physical complex center-separation vector belongs to the enlarged linear field. This is an additional restriction, not a full E7 elimination.

## 1. Inputs and audit of G13

Model T equilateral side 2, S square side a=3^(1/4), h=√3=a². Three closed Jordan disks with exact covers and disjoint interiors in both placements; arbitrary plane isometries, including reflections. I1 half weights justify equal area even for positive-area Jordan boundaries; I2 every T vertex has its own owner and full wedge. Normalize h1=id, h2 preserving, h3 reversing for mixed signs. Use prior A6/J1 finite selected straight skeleton: all outer side intervals selected, actual positive-length matches selected, cancellation in both placements on finite subdivisions. We never integrate the wild residual arcs or require the straight skeleton of each piece to be closed.

Actual group G=<h2,h3>, linear image H, actual pure translation subgroup V. Center nonidentity h2 at origin and choose triangle-side axes. Write h2(z)=ζz, h3(z)=m conj(z)+b, |ζ|=|m|=1. b=0 excluded by I4. G6/G15 exact formula, R=Z[ζ,ζ^-1], M(z)=m conj(z):
    t0=(1-ζ^-1)b,
    V=R t0+R M(t0)+R(b+M(b)).                         (1.1)
The two generating commutator/square translations and H-conjugations give RHS⊂V. Modulo this invariant subgroup of translations the two affine generators satisfy the linear dihedral relations (and actual finite rotation order if present), hence kernel is exhausted. This formula retains integer-module constraints.

Review of G13 in prior report (actual pinned text read): L=Q(ξ24,√ζ,√m) stable under conjugation; W=Lb+L conj(b)=span_L V, dim_L W≤2. All triangle normals belong to L, and their support projections n·W coincide with W∩R. For any H-orbit O of oriented normals, selected straight signed support labels give 2 C_T(O)=a C_S(O), integer coefficients in free real vector space of support-offset cosets. Each count vanishes separately because a/2 irrational. First moment, INCLUDING negative labels at -c with coefficient -1, gives sum of offsets over O∪(-O) in n·W: if O=-O count doubles, divide by two. T total offsets h imply 1∈W. Square opposite pair offsets a imply a∈n·W for every square normal. If its unit tangent belongs to L then square chord in W. Otherwise reflection aligning any pair of square directions would give t²=ζ^k m i^j, hence t∈L by inclusion of square roots and ξ24, contradiction. No triangle match either. Signed endpoint extraction uses det(A) over at most four aligners, but only rotations align the eligible square directions; the factors for no half-turn, half-turn, and quarter-turn cases have positive centroid sum. The group ring of torsion-free C/W is a domain by finite supports. Thus some square chord D lies in W.

If F=L∩R has real embedding h↦-h, then D not in L since D conj(D)=h. 1,D span W; conjugation gives conj(D)=α+γD, γ≠0, so γD²+αD=h. This is exactly a quadratic field extension W=L(D), with E=W∩R quadratic over F and no real extension of any negative-h embedding. These checks confirm the G13 reflection dichotomy, sign, and field closure. In finite odd order J6/G12 supplies reflection axis parallel to a T side, m root of unity; L is cyclotomic, F totally real with such an embedding. Also a not in L: a is real, and h=a² would contradict that embedding. We will use only 1∈W, a∉L and the fact that W cannot equal L or be contained in aL. The new proof works in the smaller actual rational span, not replacing it by W.

## 2. Small-field normal form for odd orders

Assume ζ has finite odd order n≥3. The preserving linear subgroup is exactly <ζ>, since M²=I and M ζ M^-1=ζ^-1. No half-turn, by odd order. J6/G12 guarantees an actual linear reflection in H with axis parallel to a T side. Choose that side horizontal and the third vertex above it (rotate axes by π if needed); origin remains the h2 center. Thus conjugation C:z↦conj(z) belongs to H. In these axes the actual h3 multiplier is m=ζ^j for some j, because all reversing elements have linear parts ζ^k C. We do NOT replace the actual piece maps with group words. H consists of ζ^k and ζ^k C, k mod n. The change of axes is a common Euclidean coordinate change, not a similarity scaling; lengths remain 2,a.

Define
    K=Q(ζ), B=K∩R, β=Im ζ ≠0,
    U=span_Q V.
Since ζ algebraic, Q[ζ,ζ^-1]=K; (1.1) gives exactly
    U=K b+K conj(b)
(the nonzero factor 1-ζ^-1 is invertible in K, and m∈K).
Thus U is conjugation-stable K-vector space of dimension ≤2. Actual b belongs to U even when it does not belong to V. All actual affine words act linearly on C/U.

The decomposition of K into its real and imaginary parts is
    K=B+iβ B.                                          (2.1)
Indeed ζ−conj(ζ)=2iβ∈K, and dividing the imaginary part of any element (as a purely imaginary complex number) by iβ gives an element of B. β²∈B, since (iβ)²∈B. Let X=U∩R. Conjugation stability and K-linearity give
    U=X+iβ X, dim_B X=dim_K U≤2.                        (2.2)
For z∈U, its real part lies in X, and (z-conj z)/(2iβ) lies in X. Conversely every such sum belongs to U. A B-basis of X is K-linearly independent by separating real/imaginary coefficients. This is the key restriction lost in enlarged W, which contains i in its scalars. Here i∉K: Q(ζ) has odd conductor n, and adjoining i gives degree 2 by φ(4n)=2φ(n), so i not already in K. Consequently β∉B (otherwise i=(iβ)/β∈K). The real field B(β) is contained in the real subfield of Q(ζ,i).

For this coordinate system L of G13 can be taken as Q(ξ24,ζ) (unit square roots of roots of odd order belong to K up to sign). It contains B,β,h,i,ω=exp(2πi/3),√2; W=L U. L is cyclotomic, a∉L, 1∈W. Thus U cannot be contained in L (if so W=L and contradict D conj(D)=h, or G13 dim_L W=2), and U cannot be contained in aL (if so 1∈W⊂aL forces a∈L).

We will use for U the same finite selected orbit invariants as G13, without requiring i∈K. In particular for any unoriented direction orbit, sum of outward offsets of the eligible sides of either polygon belongs to n·U, where n is any unit normal in that orbit. Proof: oriented normal orbits O,-O have the same scalar space n·U, since U H-invariant; sum lengths times signed labels, compare irrational edge lengths to get separate vanishing, apply first moment as in §1. Every eligible side gives c or 2c, with common factor (depending on whether O=-O). For the square every direction orbit contains whole opposite pairs, so
    a∈n·U for EVERY square unit normal n.              (2.3)
For n=1 and n=i in complex notation the projection spaces are X and β X, respectively. For any unit r∈K they remain so after multiplication of both directions by r, since rU=U.

## 3. Square-direction lemmas valid for ALL odd orders

Directions below are unoriented real lines through zero; positive tangents refer to CCW polygon traversal. Square positive tangents are t,it,-t,-it for a unit t. The square normals have the same two unoriented directions. The triangle positive tangents may be taken as 1,ω,ω². H direction transport preserves the field K(ω), which is cyclotomic of odd conductor lcm(n,3). In particular i∉K(ω). This follows again by φ(4lcm(n,3))=2φ(lcm(n,3)).

### 3.1 Square direction in K or iK impossible

If t∈K or iK, change which square tangent is called t so it belongs to K. By (2.3), a∈X and a∈β X. Hence a,a/β∈X, independent over B since β∉B. They span X because dim_B X≤2, so X⊂a L and U=X+iβ X⊂aL. Contradiction to §2. This excludes every square direction preserved by a reflecting element in H: if ζ^k conj(t)=±t, then t²=±ζ^k; n odd ensures square roots of ζ^k in K, giving t∈K or iK. This also excludes all triangle-matched square directions if 3|n (ω∈K).

### 3.2 Signed endpoint extraction on an unmatched square orbit

Use finite selected endpoint invariant with labels [d,z+U] and determinant twist. For fixed reference d, map each label to
    sum_{A∈H : A d'=d} det(A) e(Az+U)
in Z[C/U], zero if no aligner. Precomposition by a group linear part multiplies the output by its determinant; affine shifts vanish modulo U. Consequently actual selected cancellation gives equality of triangle and square expressions. This is a finite sum per label, even if used with infinite H (at most four aligners); here H finite. We need no full material chain closure.

For square with centroid q, set u=(a/2)t, v=-iu. In reference direction Rt, the two opposite sides with tangents t,-t contribute under identity
    e(q)(e(u)-e(-u))(e(v)-e(-v)).                       (3.1)
All arguments mean cosets modulo U. To verify expand endpoints q+v±u for t side, q-v±u with reversed order for -t side. Since n odd, no nontrivial rotation aligns either perpendicular square direction to Rt, and only I aligns Rt to itself. Assume no reflecting element preserves either square direction, already necessary by §3.1.

If no reflection exchanges the two square directions, (3.1) is the entire contribution for that orbit. If some reflection exchanges them, precisely one such reflection A aligns Rit to Rt: two different choices would differ by a nonidentity rotation preserving an unoriented direction, impossible for odd order. For the perpendicular pair, half-edge u'=iu, offset v'=u. Write A u'=εu, ε∈{±1}; then A v'=−εv because A anti-commutes with the quarter-turn. Therefore the product of differences for the perpendicular pair changes sign under A. The determinant twist is -1, so the contribution is PLUS
    e(Aq)(e(u)-e(-u))(e(v)-e(-v)).
In this case the entire square expression is the common product times e(q)+e(Aq). Note the reinforcement, not cancellation, of the two opposite-side factors. This is a new use of the twisted signs beyond G13's generic-square case.

If reference orbit has no triangle side, the expression must vanish. In both cases the centroid factor is nonzero (positive integer coefficients). The group ring Z[C/U] is a domain because C/U is torsion-free (U rational vector space; finite supports generate a finitely generated torsion-free abelian subgroup with Laurent polynomial group ring). Thus e(u)=e(-u) or e(v)=e(-v), yielding an ACTUAL square edge vector D=2u or 2v in U. No reflection stabilizer has been suppressed: the aligner list just computed is complete.

### 3.3 Reflection exchanging square directions impossible

If ζ^k conj(t)=±it, then t²=±i ζ^k. Such square directions cannot share a triangle direction orbit: if one shares, its unit tangent is in K(ω) (up to sign), and t is in K(ω) or i K(ω). In either case t²∈K(ω), contradicting i∉K(ω). Hence the whole swapped orbit is unmatched. Apply §3.2 to obtain D∈U. Since n odd, t is exp(±iπ/4) times a unit multiplier in K, up to sign; multiply D by a suitable unit of K to remove that multiplier. The resulting vector in U is a times a unit at angle ±π/4 or its perpendicular. Its real and imaginary components are ±a/√2, hence a/√2 and a/(√2 β) lie in X. They are B-independent. X is their B-span, U⊂aL, contradiction. Thus no reflection exchanges square directions in any odd-order solution.

### 3.4 At least one unmatched square direction

With §3.1 and §3.3, there is no reflection between any two square directions, and no preserving linear part between the perpendicular ones. They give two distinct direction orbits. At most one can meet triangle directions: any tangent matched to T belongs to K(ω) up to sign, whereas its perpendicular cannot belong to K(ω) since i∉K(ω). Thus at least one unmatched square orbit exists, and §3.2 gives square chord D∈U. If 3|n neither orbit matched by §3.1.

## 4. G17 — all odd orders coprime to 3 excluded

Now assume gcd(n,3)=1. Besides β∉B, we have
    h∉B(β),   1,h,h/β are B-linearly independent.       (4.1)
Proof: B(β)⊂Q(ζ,i), whose conductor divides 4n coprime to 3. If h belonged to Q(ζ,i), so would ω=(-1+ih)/2. But Q(ζ_(4n),ω) has degree φ(4n)φ(3), by coprime conductors, so ω does not belong to Q(ζ_(4n)). Contradiction. A relation A+B' h+C h/β=0, with A,B',C∈B, would give h∈B(β) unless B'+C/β=0. In the latter case β∉B forces B'=C=0 and A=0. This proves (4.1).

### 4.1 No square direction can share a triangle direction orbit

Base direction orbit consists of H-rotates of the horizontal axis; if shared then one square tangent belongs to K, impossible by §3.1.

If a slant triangle direction is shared, an actual square tangent is a unit of form ±ζ^k ω^j, j=1 or 2 (or conjugate absorbed into j,k). By §3.4 at least one square direction is unmatched; the square chord D∈U obtained there has direction of one of the two square axes, so after multiplication by ζ^-k and possibly a sign it is of form a ω^j or a iω^j. In the first case its components in U=X+iβ X give a and h a/β in X, up to nonzero rational factors. These are independent over B by (4.1). In the second case they give h a and a/β in X, independent since hβ∉B (otherwise h∈B(β)). In either case X is spanned by two vectors in aL, so U⊂aL. Contradiction. This argument covers matching of either square direction and does not assume a matching of an actual material straight interval between targets.

Therefore both square direction orbits are unmatched, neither admits reflecting aligners.

### 4.2 Slant endpoint identity anchors 1 in the SMALL field span

Let the T vertices be A=(x-1)+iy, Bv=(x+1)+iy, C=x+i(y+h) (Bv is a point, distinct from the coefficient field B). CCW sides are A→Bv, Bv→C, C→A. Slant positive directions are ω and ω². Since n odd and 3∤n, no rotation carries one slant line to the other, and no reflection preserves either slant direction. Indeed an aligning rotation would require a nontrivial third or sixth root of unity; a preserving reflection of a slant line has multiplier ±ω² or ±ω, likewise impossible in <ζ>. Conjugation exchanges the slants; it is the unique reflecting aligner between them. Base direction cannot be transported to either slant, by the same order condition. Square directions do not match by §4.1.

Extract the endpoint invariant on the slant orbit as in §3.2, reference direction of Bv→C. Its T expression is
    e(C)-e(Bv) - e(conj A)+e(conj C)=0.                 (4.2)
The minus sign of the reflected C→A is the determinant twist. The S expression is zero. Thus the multiset {C+U, conj C+U} equals {Bv+U, conj A+U}. Conjugation preserves U. If C+U=Bv+U and conj C+U=conj A+U then also C+U=A+U. In the alternative C+U=conj A+U and conj C+U=Bv+U, conjugating the first gives conj C+U=A+U. In both cases Bv-A=2∈U. Therefore
    1∈X.                                               (4.3)
This step is why the enlarged previous anchor 1∈W was insufficient; we now have it in the rational span of actual translations, without adjoining i or h to the scalars.

### 4.3 Norm AND perpendicular support force the contradiction

By §3.2/§4.1 choose D∈U an actual square chord, D conj(D)=h. If dim_B X=1 then (4.3) gives X=B, U=K, hence h∈B by conjugation stability, contradicting (4.1).

Otherwise choose real x0∈X with X=B+B x0, so U=K+K x0. Let D=α+γ x0, α,γ∈K, and choose the unit square normal iD/a. Equation (2.3) supplies Z∈U with
    Re(conj(iD/a) Z)=a, i.e. Im(conj(D) Z)=h.            (4.4)
Writing Z=δ+ε x0, δ,ε∈K, the two equations imply
    h ∈ span_B{1,x0,x0²},
    h/β ∈ span_B{1,x0,x0²}.                             (4.5)
Indeed the norm polynomial of D has coefficients in B (conjugation fixes the real values); the imaginary part of the polynomial conj(D)Z has coefficients in β B by (2.1). Here it matters that D and Z live in the SMALL space U, not just W.

By (4.1), the three independent vectors 1,h,h/β already fill the at-most-three-dimensional B-span on the RHS. Hence
    span_B{1,x0,x0²}=span_B{1,h,h/β} ⊂ L,
so x0∈L. It follows U=K+Kx0⊂L, contradicting §2/G13 (which forces W=LU to have dimension two over L). This completes the exclusion for every odd n coprime to 3.

No exceptional case in this proof uses a dense subgroup as an actual orbit. Every passage to U is a legitimate coarsening of an exact selected straight identity. The contradiction applies regardless of translation closure, so in particular to all noncrystallographic odd dense-plane mixed classes with gcd(n,3)=1. No regularity, finite length, polygonalization, external polygon theorem, or forced nonlinear ray is used.

## 5. G19 — exact actual translation anchors (not just U)

We strengthen the unmatched, reflection-free square situation used above. Suppose n odd and both square direction orbits are unmatched and no reflection maps one square direction to either. This holds in all hypothetical surviving odd cases after §§3–4.

A11 actual oriented affine supporting-line orbit equality: consider outward normal n0 of a square side, offset c. Only one outward side has normal in its oriented H-orbit, since -n0 is not a preserving rotate and no reflecting aligners exist; the perpendicular directions are also outside this orbit. On the negative-label side of the signed count, the only eligible side is the opposite one with outward normal -n0. Thus equality of integer counts separately for S implies an actual G element carrying that oriented line to the negative orientation of the opposite line (so its normal again n0). Its linear part fixes n0 and is necessarily identity: a reflection fixing n0 would preserve the unoriented square direction, excluded. Therefore an actual pure translation sends the two parallel supporting lines to each other with normal displacement ±a. In particular
    a∈n0·V for EVERY square unit normal n0.             (5.1)
Not just a∈n0·U.

A12 exact determinant-twisted point-on-line flags: choose one square direction orbit, containing just the two opposite square sides and no triangle side. All actual flag transporters between those eligible directions are translations because the only preserving rotation stabilizing a square unoriented direction is identity, and no reflections align. No flag stabilizer can reverse orientation. Thus in that orbit sum the two positively oriented end flags and subtract the two start flags. The equality is an ordinary equality of two-element MULTISETS of actual flag orbits, with no sign ambiguity. Let square consecutive CCW vertices be P,Q,Rv,Sv with chosen direction PQ and RvSv. Then
    {orbit(line PQ,Q), orbit(line RvSv,Sv)}
      ={orbit(line PQ,P), orbit(line RvSv,Rv)}.
In particular the flag at Q must match either P or Rv via an actual translation; its vector is P-Q or Rv-Q. These are actual square chords, hence
    there exists D∈V, |D|=a.                            (5.2)
This directly proves actual membership, even if C/V has torsion; it does not invoke a domain property for the group ring of C/V. A mere equality of point cosets without line labels would be weaker, but actual flag transport here already forces translation.

Combining (5.1) at n0=iD/a with (5.2) gives Z∈V with
    D conj(D)=h,       Im(conj(D) Z)=h.                 (5.3)
In particular D,Z linearly independent over R, and the parallelogram they span has signed area h. We do not infer they form an actual lattice containing V or that G is discrete. They generate a rank-two subgroup of the actual dense group. These are concrete integer-module constraints via (1.1), for example at n=3 the ring R is Z[ω] and all candidate D,Z must be exact R-linear combinations of its three displayed generators. Unlike the enlarged coefficient-field span, (5.3) retains integer arithmetic.

## 6. G18 — surviving odd multiples of 3: quartic radical necessary form

Assume n odd, 3|n. All T directions lie in a single unoriented H-orbit because ω∈K and ω∈<ζ>. From the support first moment for U (§2), at normal i the sum of T outward offsets h lies in i·U=β X. Since i h=ω-conj(ω)∈K, h/β∈B nonzero. Thus 1∈X.

By §3.1 every triangle-matched square direction impossible, §3.1/3.3 forbid preserving or exchanging square directions by reflection. Both square orbits unmatched, reflection-free. G19 supplies actual D,Z∈V satisfying (5.3). If dim_B X=1 then U=K⊂L, impossible by G13; hence dimension exactly two and X=B+B x0 for real x0. We have x0∉L, since otherwise U⊂L. Also h∉B: if h∈B, i=(i h)/h belongs to K, contradicting odd conductor.

Write D=α+γx0, α,γ∈K, γ≠0 (otherwise h∈B). Its norm equation is
    |γ|² x0² + 2 Re(conj(γ) α) x0 + |α|² = h.          (6.1)
The coefficients other than h lie in B. In particular h∈B(x0), and x0 algebraic of degree at most two over B(h). Since B(h)⊂L and x0∉L, the degree is exactly two. [B(h):B]=2 by h∉B, h²=3. Therefore [B(x0):B]=4. This is a sharper small-field degree condition than enlarged G13.

The perpendicular support equation (5.3) forces α and γ to be B-linearly independent. Otherwise α=k0 γ for k0∈B, and writing Z=δ+ε x0 gives
    Im(conj(D) Z)/β=(x0+k0)(A0+B0 x0)=h/β
with A0,B0∈B. Since degree four of x0, no nonzero polynomial of degree ≤2 over B vanishes at x0. The displayed polynomial must be identically equal to h/β nonzero; its x0² coefficient forces B0=0 and x0 coefficient then A0=0, contradiction. Thus α/γ has nonzero imaginary part. Write α/γ=c+iβ k with c,k∈B, k≠0, and set x'=x0+c. Then U=K+K x' and
    D=γ(x'+iβ k),
    x'^2=h/|γ|²−β² k² >0.                              (6.2)
Strict positivity follows since x'=0 would imply x0∈B. This proves G18's quartic radical form. It does not imply x' belongs to a totally real field; indeed at negative-h embeddings the radicand can become negative, as expected from G13.

For an additional exact linear relation, express Z/γ=p+q x'+iβ(r+s x') with p,q,r,s∈B. The perpendicular determinant identity becomes
    |γ|² β (s x'^2+(r-k q)x'−k p)=h.
Because h/β∈B and x' has degree four, comparison of coefficients gives s=0, r=k q, p=−h/(|γ|² β k). Thus any such actual Z satisfies
    Z=q D−γ h/(|γ|² β k),   q∈B.                       (6.3)
The resulting vectors must still belong to the exact V in (1.1), not all such q are asserted available. This reduction may be combined with β's geometric constraints at n=3; no numerical or integer search is executed here. The even order cases are not covered by the odd-order aligner analysis, so we do not claim an order6 result from this proof.

## 7. G20 — residual mixed E7 analytic center groups

Read δ R4 exact δ20.2 at commit 7a4425e92067127a8643a79ead60a16546585385 (path below), whose group computation for the two mixed rotation-path rows (2 and 5) in similarity coordinates with centers 0,1,ζ gives
    Rring=Z[ζ,ζ^-1], I=(1−ζ)Rring,
    G preserving: z↦ζ^k z+b, b∈I,
    G reversing: z↦−ζ^k conj(z)+b, b∈1+I,
    V=I.
Irrational angle θ/π gives ζ infinite order. In physical side-2 triangle coordinates, put origin at the apex center of the center triple and choose axes along a triangle side; the conversion from similarity coordinates is multiplication by a nonzero complex number d (a possible orientation-reversing choice of coordinates instead conjugates all coefficients, with the same reasoning). Thus actual physical V=d I (or d conj(I), which equals d I since conj(I)=I), and the preserving linear subgroup remains <ζ> (possibly invert the chosen generator). In row 2 or 5 the centered preserving relative map has multiplier ζ or ζ^-1. The other affine displacement in physical units is d or dζ, as follows from the displayed original row maps in δ20. This explicit conversion is essential: the constant 1 of center-similarity coordinates is not a physical triangle side vector.

No half-turn belongs to <ζ>. G12 therefore forces the actual reversing multiplier in triangle-side axes to have the form m=ω^(2j) ζ^(-k), using ζ or its inverse consistently. Choose r²=ζ. The enlarged L of G13 becomes L=Q(ξ24,r), since the square root of m can be chosen ω^j r^-k and square-root signs do not alter the field. Actual V gives W=span_L(V)=d L: inclusion immediate, equality because (1−ζ)d∈V nonzero and 1−ζ invertible in L. Thus dim_L W=1, regardless of algebraicity of ζ.

G13's anchor part (§1, independent of the negative-h embedding) says 1∈W and some square chord D∈W. Hence W=L, d∈L, D∈L. In particular h=D conj(D) is a sum of two squares in F=L∩R, and |d|²∈F. This is a stronger explicit field restriction on the actual physical scale/angle d than merely an integer relation among formal normalized row maps.

If ζ transcendental, r transcendental; a cyclotomic automorphism of Q(ξ24) sending h negative and commuting with conjugation extends coefficientwise fixing r. It commutes with conjugation since conj(r)=r^-1. Thus h cannot be a sum of real squares in F, contradiction. If ζ algebraic, r algebraic and infinite order. With F0=Q(ξ24)∩R, use real Cayley parameter t=(r−1)/(i(r+1)); r≠-1. As in G16, r=(1+it)/(1-it), F=F0(t). Every transformed minimal polynomial of t over F0 under a real embedding h↦-h must have NO real root (else extends to F→R). Its degree is therefore even. This is the same type of polynomial obstruction as G16, applied to the actual mixed E7 group via its cyclic module. No claim that every algebraic even-degree case fails or that δ22 partial model is a full dissection. This result only uses the two specified affine groups from δ20; it is not a proof of their geometric classification or of an exclusion of general E≥8 cores.

## 8. Scope, dependencies, remaining tasks

The complete new class exclusion G17 concerns odd finite rotation orders coprime to three, all actual mixed affine offsets and square poses. It applies to arbitrary Jordan cuts and does not rely on the external polygonal theorem, analytic cuts or L6 core. G18/G19 leave odd multiples of three in a strictly smaller actual-module and quartic-radical class; they are necessary conditions only. No global odd-order result beyond G17. Even finite mixed orders and general mixed infinite orders not settled. G20 applies only to the two mixed E7 analytic row groups already obtained by δ20; preserving infinite algebraic groups retain G16. We did not infer area closure from L6, since finite recurrent core does not automatically give closed signed material chains or compatible relative polygonalization. No new result on core dynamics or numerical Hall search. The chosen route was the smaller cyclotomic rational translation span and exact flags, complementary to β's geometric order3 task.

Potential next steps: audit all three odd-order square direction cases, slant sign multiset (4.2), field independence (4.1), and actual flags in G19. Try use integer-module membership of both D,Z in (5.3), and (6.2–6.3), with A11 actual triangle side-axis positions and β support bounds to exclude odd multiples of 3. Seek extension of the small-field argument to finite even rotation orders without i in their cyclotomic field; half-turn aligners change endpoint factors and must be treated explicitly. For E7 use physical d∈L and the actual coset I (rather than density) in geometry of its center positions and triangle support lines.

Pinned inputs:
- round-05 synthesis header, L1–L4, L6 and §8 assignment; prior integrated I1–I4,J1,J6/J7,K1,K3,L3.
- γ round-04.md at ce1f9410375040d2ddd32607c17d4d7785d8dcf0, sections G13–G16; actual branch blob read and confirmed.
- α A11/A12 at https://github.com/tara-sooo/math/blob/b732a93a2c5c99fd81260b203d30b4c165ff746c/research/dudeney-curved/alpha/round-03.md ; exact prior read and integrated K1, ordinary and determinant-twisted actual affine orbit sums.
- α A6/J1 at https://github.com/tara-sooo/math/blob/fa3ce3d20ca814aeb50e56e6ca07367517962866/research/dudeney-curved/alpha/round-02.md ; prior proof audit.
- δ20.2 at https://github.com/tara-sooo/math/blob/7a4425e92067127a8643a79ead60a16546585385/research/dudeney-curved/delta/round-04.md (actual section read); δ group computation conditional on its E7 row classification.
Standard algebra: cyclotomic degrees and conjugation, finite-support group ring domain, real-field embedding and linear independence, no new external literature or priority claim. Proofs written above, no numerical experiment, independent code execution, Lean proof/build or independent audit this round. No external theorem dependency for G17–G19; G20 conditional on analytic row reduction (which uses the prior external polygonal theorem to force a ray). No other branch or existing file changed; no worktree or dependency copy.
