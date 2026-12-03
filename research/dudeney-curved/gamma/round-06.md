# γ round 06 — even rotation orders, actual doubled translations, and an exact odd-order arithmetic countermodel

2026-12-04 JST. Independent mathematical proofs; pending independent integrator audit and Lean verification. No complete unrestricted three-piece theorem.

Plan: https://github.com/tara-sooo/math/blob/1f182a0fd3e05a166fdaee4f92a3bc458e39644f/research/dudeney-curved/round-06-synthesis.md (§§4,7–9), blob d1c26f74b2cd14cb0d81eb377576b10fd3b34302.
Previous γ: https://github.com/tara-sooo/math/blob/8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84/research/dudeney-curved/gamma/round-05.md , blob 96f30ec0c3544a1fa695dedd14466388ffd4f890 (confirmed existing branch read).
Continue existing research/dudeney-curved-gamma branch; only own round-06.md.

## Results

G21. New complete subfamily exclusion for mixed signs, finite preserving rotation order n≡2 mod 4, n>2, gcd(n,3)=1: if any linear reflection in H has axis parallel or perpendicular to a triangle side, no common three-Jordan-piece dissection exists, for any actual offsets or square pose. This includes aligned mirror classes at orders 10,14,22,26 and all such composite orders, regardless of dense translations. The odd-order small-field proof is extended with the true half-turn aligners, not by ignoring them.

G22. For the same even orders n≡2 mod 4, gcd(n,3)=1, assume the enlarged linear field of G13 has a real embedding sending h=√3 to -h. This includes every rational-angle mirror-axis class (relative to T), and also transcendental mirror multipliers at finite rotation order. Then the only possible remaining direction pattern is:
* no linear reflection takes a triangle side direction to any triangle side direction;
* one linear reflection takes a triangle direction to its perpendicular; in reflection eigenaxes, one T tangent belongs to exp(iπ/4) μ_n up to perpendicular/sign, where μ_n is the group of n-th roots of unity;
* the other two triangle direction orbits, interchanged by perpendicularity, are exactly the square's two direction orbits. The first T orbit is unmatched.
Every T edge vector and every S edge vector must be OUTSIDE the actual rational translation span U. The midpoint of the unmatched triangle side, doubled relative to the centered rotation origin, belongs to the ACTUAL V by A12. All non-diagonal reflection configurations under the specified field hypothesis are excluded. The diagonal matched configuration is a residual necessary condition, not a construction or a full exclusion. The field hypothesis in G22 cannot simply be dropped for arbitrary algebraic mirror multipliers.

G23. New exact doubled-anchor lemma for any group containing an actual half-turn (finite or infinite): if the two square line-direction orbits are distinct, all square-to-square aligning linear maps are preserving, and at least one square orbit is unmatched to T, then there exist an actual square edge D and actual translations 2D,Z2∈V with
    |D|²=h,  Im(conj(2D) Z2)=4h.
In particular this applies to the aligned mixed n≡2 mod 4 orders divisible by 3 (including 6) after proving the square-direction exclusions below. For those orders, U=K+K x, [B(x):B]=4, and the same quartic radical and determinant form as G18 holds for D and Z2/2 in U. The distinction between D∈U and 2D∈V is essential; half-turns may replace translating flag matches. This extends the exact-module constraint beyond the odd case.

G24. Exact obstruction to trying to close the odd multiples-of-three family solely by G13/G18/G19 and A11/A12. For EVERY odd finite order n divisible by 3, construct actual dense affine group and T,S placements satisfying ALL exact A11 oriented-line orbit identities and ALL A12 determinant-twisted actual flag identities, and with actual translations D,Z∈V satisfying norm²=det=h, small-span quartic radical and enlarged quadratic-field conditions. This is an explicit algebraic countermodel to sufficiency of those necessary constraints, not a dissection or fractional solution. It violates vertex support when S centered at the rotation center. Thus further geometric/actual dynamics conditions, or a genuinely stronger invariant, are necessary to close that family by these methods.

G21–G24 are derived directly from finite straight data (A6/J1) and prior exact orbit invariants, without regularity of cut boundaries, the external polygonal impossibility theorem, or unproved closed material chains. No new result on M6 or general recurrent dynamics this round.

## 1. Baseline and audit of R5 proofs

T side 2 equilateral, S side a=3^(1/4) square, h=√3=a², exact covers and pairwise disjoint interiors by three closed Jordan disks in both placements, arbitrary isometries. I1 half weights give equal area even with positive-area boundaries, I2 one distinct T corner and full wedge per piece. Normalize h1=id, h2 preserving, h3 reversing for mixed signs; center the actual nonidentity rotation h2 at zero. b=0 excluded by I4. G actual affine group, H linear image, V actual translation vector subgroup, U=span_Q V, N=closure V. Distinguish these throughout.

A6/J1 finite selected straight segment system contains all exterior intervals and is closed under actual positive-length paired matches. A11 assigns length times signed outward affine line orbit labels [G(n,c)]−[G(-n,-c)], so for each polygon separately the orbit counts of outward lines and their negatives agree: 2 times an integer T coefficient equals a times an integer S coefficient and 2/a irrational. A12 actual flag (unoriented affine line, endpoint) in determinant-twisted coinvariant: [g f]=det A_g [f]. Segment endpoint differences telescope under subdivision; cancellation in both placements. An orbit with reversing stabilizer is zero, otherwise each flag is ± its orbit generator, signs determined by transporter. No measure on orbit quotient; actual finite sums.

Review R5 G17–19, precise points requested:
* Small span for mixed finite odd rotation: after choosing T-side axes with C(z)=conj z in H by J6/G12, K=Q(ζ), B=K∩R, β0=Im ζ≠0, U=K b+K conj(b)=X+iβ0 X, X=U∩R dim_B X≤2. Conjugation invariance and decomposition K=B+iβ0 B hold without adjoining i. β0∉B since i∉odd-conductor cyclotomic K.
* Square-swapping reflection sign: for reference half-edge u and offset v=-iu, perpendicular pair uses u'=iu, v'=-iu'=u. If A u'=εu then A v'=-εv because reflection anti-commutes with i. Its group-ring product of differences is -P where P=(e(u)-e(-u))(e(v)-e(-v)); determinant -1 gives +P. Centroid factor e(q)+e(Aq) genuinely positive coefficients even if cosets coincide. No reflection-preserving square aligner permitted in that case. The same computation will be used with ± aligners in §3.
* Slant signs in odd n coprime3: base vertices A=x-1+iy, Bv=x+1+iy, apex C0=x+i(y+h), positive slants Bv→C0 and C0→A. Align second by conjugation with determinant -1. Equality in Z[C/U] is e(C0)+e(conj C0)=e(Bv)+e(conj A). Equality of multisets plus conjugation invariance gives Bv-A=2∈U in either matching. Alternatively applying real projection gives 2e(x)=e(x-1)+e(x+1) in Z[R/X], immediately 1∈X. This alternative helps even n.
* Field independence: for odd conductor m coprime3, B(β0)⊂Q(ζ,i) with conductor dividing 4m. h∈Q(ζ,i) would imply ω=(-1+ih)/2∈Q(ζ,i), contradicting φ(12m)=2φ(4m) and cyclotomic compositum. Thus 1,h,h/β0 B-independent, using β0∉B. Norm and determinant coefficients from K and its imaginary part β0 B give exactly the two inclusions in span_B{1,x,x²}; no complex coefficients mistaken for real ones.
* G19 actual odd anchor: when no reflecting square aligner and no square/T shared direction, only linear identity can align the two opposite sides of one square direction. A11 positive normal side must match negative label of opposite side by actual translation, giving a∈n·V; A12 endpoint multiset in that orbit has only translating transporters, so an end flag matches a start at an adjacent vertex, giving actual edge D∈V. No torsion-free assumption on C/V. G18 then uses these actual anchors in U. The quartic proof and form Z=qD−γh/(|γ|²β0 k) follow by comparing coefficients of degrees≤2 in a degree-four parameter.

These central audit steps agree with M3 (round-06 synthesis). No transfer of F10 to a nonclosed straight system. We also read β R5 BETA18 at commit 4c4e792c388fbc6ef05d127c6c5b0b0c127f1d9f, including order3/conditional order6 small span and swapped reflection factor. That theorem gives slope/offset quartics and exclusion of K-projective square directions; the new even result uses general n≡2 mod4 and actual doubled flags rather than repeating the order3 quartic.

## 2. Finite even order n≡2 mod4: small field and support moments

Write n=2m with m odd, n>2, ζ primitive n-th root. K=Q(ζ)=Q(ζ_m), B=K∩R, β0=Im ζ≠0. As before
    i∉K,  K=B+iβ0 B,  β0²∈B,  β0∉B.                 (2.1)
Indeed adjoining i doubles the degree since φ(4m)=2φ(m). The roots of unity in K are exactly μ_n: if a root of order l lies in Q(ζ_m), then Q(ζ_lcm(m,l))=Q(ζ_m). In the prime factor formula for φ, extending m to a multiple with any new odd prime or any larger prime exponent strictly increases φ, except adjoining one factor 2 to odd m. Therefore l divides 2m. In particular every square root of an element of μ_n belongs to μ_n or i μ_n (the two cosets of μ_n in μ_4m). Similarly every square root of an element of i μ_n belongs to exp(iπ/4) μ_n or i exp(iπ/4) μ_n. We will use that μ_n is the actual linear preserving subgroup, not the full group of roots in an enlarged field.

Use reflection eigenaxes, with actual h3(z)=conj(z)+b and h2 centered as before. Then H consists of ζ^k and ζ^k C, C conjugation. The actual formula (G15) is
    cζ=1-ζ^-1,  R=Z[ζ],
    V=R cζ b + R conj(cζ b) + R(b+conj b).
Conjugating translations and taking rational span yields
    U=K b+K conj(b)=X+iβ0 X, X=U∩R, dim_B X≤2.        (2.2)
Proof: U invariant under K because Q[ζ]=K; cζ nonzero invertible in K. Both b and conj b are in U, converse all word translations lie in their K-span. Conjugation stable, separate real and imaginary as in (2.1). U and V are not generally equal.

For G22 start in triangle-side axes with h3 linear multiplier m0 (use m0 not m=n/2). L=Q(ξ24,√ζ,√m0), F=L∩R as in G13. Then rotating coordinates into eigenaxes multiplies by conj(s), s²=m0, s∈L. The L-span W=span_L V is an L-vector space, hence unchanged as a subset of C by multiplying by this nonzero scalar in L. All physical T unit tangents in the new axes belong to L (they are conj(s) times roots of unity), and a physical S chord in W remains there after rotation. Under the negative-h real embedding hypothesis of G13, its anchors imply
    U⊄L and U⊄aL.                                   (2.3)
Indeed W contains 1 and a square edge of squared norm h, and a∉L by the embedding; W⊂L would imply h sum of two real L-squares, W⊂aL would imply 1∈aL. Both contradict. Here L conjugation-stable, contains i,β0,h and the T directions. In the aligned axis case G21, choose actual T-side axes with C in H (perpendicular axis becomes parallel via -I∈H); m0∈μ_n, so L cyclotomic and (2.3) always holds. In these axes h3 may have multiplier ζ^j rather than 1; formula (2.2) for U remains valid, since multiplying by a K unit in the conjugation term does not change K-span. We may take any linear reflection as a coordinate reference without changing actual piece motions.

Support-offset first moment in C/U: as in G13, for any H-orbit O of oriented normals use labels (normal, offset modulo its scalar projection n·U) and erase direction inside O. The scalar projection spaces coincide along orbit since U invariant orthogonally. Affine displacements lie in U, so extraction invariant. Compare 2 and a times integer sums, both separately zero. Pair O,-O and take additive first moment (a negative coefficient at -c contributes +c). Every side in unoriented direction orbit contributes c, or 2c if O=-O; rational division valid. Thus sum of outward offsets of each polygon's sides in any unoriented direction orbit belongs to n·U. In particular
    a∈n·U for EVERY square unit normal n.             (2.4)
Each square opposite pair contributes a, or two pairs 2a. For n=1,i (unit directions), their projection spaces are X and β0 X; rotating the two by a unit of K preserves these spaces because U stable under such multiplication.

## 3. Square orbit lemmas with half-turns

All arguments here assume (2.1)–(2.4). Let t be one square unit tangent, all four positive tangents t,it,-t,-it. Since i∉μ_n, no preserving rotation exchanges perpendicular directions. The only preserving aligners of a direction to itself are ±I (both present as actual H elements). Reflection aligners may be present and must be treated.

### 3.1 Reflection-preserved square directions excluded

If t∈K or iK, relabel square tangent so t∈K. The projections (2.4) imply a∈X and a/β0∈X. They are B-independent (β0∉B), so span X; both in aL, forcing U⊂aL, impossible. If reflection ζ^k C stabilizes square direction, then ζ^k conj(t)=±t, so t²=±ζ^k and t∈K or iK by §2. Thus no reflecting stabilizer of either square direction.

### 3.2 Unmatched square endpoint extraction, with or without swapping reflection

For an unoriented reference direction d, map endpoint label [d',z+U] to
    Σ_{A∈H:A d'=d} det(A)e(Az+U)
in the group ring Z[C/U] (zero if no aligner). At most four terms, because there are at most two aligners of each determinant sign. Precomposition by B0∈H gives multiplier det(B0) after reindexing. Affine shifts vanish modulo U, so selected segment endpoint cancellation gives equality of extracted T,S expressions. The quotient C/U is torsion-free and the group ring a domain (finite supports lie in finitely generated free abelian subgroup); we do not claim this for C/V.

Choose d=Rt, u=(a/2)t, v=-iu, q square centroid. The opposite side pair with tangents t,-t contributes under identity
    P e(q), P=(e(u)-e(-u))(e(v)-e(-v)).
This follows by expanding endpoint differences at q+v±u, q-v±u. Half-turn image gives P e(-q), since both difference factors change sign. If no reflection exchanges square directions, this is the entire expression on orbit:
    P(e(q)+e(-q)).
If a reflection A exchanges perpendicular directions, precisely ±A align that perpendicular direction to d. Its pair has u'=iu, v'=u. A u'=εu and A v'=-εv (anti-commutation with i); product gains a minus sign which cancels det(A)=-1. Likewise -A. Total is
    P(e(q)+e(-q)+e(Aq)+e(-Aq)).                       (3.1)
No reflection stabilizing d was omitted (excluded in §3.1). No other preserving aligner (i absent) or reflecting aligner (two for each) exists. Centroid factors nonzero with positive integer coefficients.

If orbit unmatched to T, the square expression vanishes, hence P=0 by group-ring domain. Thus some actual square edge D=2u or 2v belongs to U. This factorization is the even-order counterpart of R5's odd result.

### 3.3 Swapping reflection on an unmatched orbit impossible

If A exchanges perpendicular square directions, t²=±i ζ^k, hence t is a diagonal unit exp(iπ/4) times a μ_n element up to perpendicular. If this square direction orbit is unmatched to T, §3.2 provides D∈U. Multiply D by a suitable unit of K to remove the μ_n factor; its real and imaginary parts are ±a/√2. Consequently a/√2 and a/(√2β0) are B-independent elements of X and force U⊂aL, contradiction. Thus swapping can only occur if the common square direction orbit is matched to T. In aligned T-side axes this match is itself impossible: T tangents belong to K(ω), ω=exp(2πi/3), odd-conductor cyclotomic (up to the already present sign), so i∉K(ω). A square match implies t∈K(ω) or iK(ω); then t²∈K(ω), contradicting t²=±i ζ^k. Therefore aligned cases have neither reflecting stabilizers nor swapping, two distinct square orbits, at most one shared with T (perpendicular T-matched unit vectors would put i in K(ω)). At least one square orbit unmatched and §3.2 supplies D∈U. This does not yet give D∈V; see §6.

## 4. G21 — complete aligned even class exclusion

Assume n=2m>2 with m odd and gcd(n,3)=1, and a linear reflection axis parallel or perpendicular to some triangle side. Choose axes along that side with C∈H and T above horizontal base. H has -I, so perpendicular axis also allows parallel reflection via composition. Actual linear h3 multiplier belongs to μ_n in these axes. L=Q(ξ24,ζ) suffices for (2.3) (square roots of linear multipliers in K(i)), cyclotomic negative-h embedding exists. h∉B(β0) since B(β0)⊂Q(ζ,i)=Q(ξ_4m) and 3∤m, as in §1 audit. Thus
    1,h,h/β0 are B-linearly independent.             (4.1)

First exclude any square/T shared direction. Base match gives square tangent in K (up to perpendicular), impossible §3.1. If slant matched, after multiplying by K unit, a square tangent has direction ω or ω² (possibly perpendicular). By §3.3 at least one square orbit unmatched, so D∈U, and after such a K rotation D=±aω^j or ±aiω^j, j=1,2. In the first case real and scaled imaginary components give a, h a/β0 in X (up to nonzero rational factors). These are B-independent by h∉B(β0). In second case they give h a, a/β0 independent since hβ0∉B. In either case X⊂aL and U⊂aL, contradiction. Thus both square orbits unmatched and all previous square conclusions apply.

Triangle slant orbit contains both positive slant directions (by C) but not base, since ζ's order coprime3. Aligners are ±I for slant Bv→C0, ±C for C0→A. To check no others: ratios between distinct triangle tangents are nontrivial third roots; none belongs to μ_n up to sign. Reflection stabilizing a slant would require its multiplier ±ω or ±ω², impossible. All square contributions on this slant orbit vanish. Put A=x-1+iy, Bv=x+1+iy, C0=x+i(y+h), and f(z)=e(z)+e(-z) (cosets in C/U). The correct half-turn plus reflection endpoint identity is
    f(C0)+f(conj C0)=f(Bv)+f(conj A).
Real projection onto group ring Z[R/X] is well-defined since Re U=X, and gives
    2 f_R(x)= f_R(x-1)+f_R(x+1),                     (4.2)
where f_R uses real cosets. The support of RHS contained in {x+X,-x+X}; hence each x±1 equals either x or -x modulo X. If either equals x, 1∈X; if both equal -x, their difference 2∈X so 1∈X. This avoids assuming the odd-order slant multiset identity unchanged. Hence rank≤2 of X yields U=K or U=K+K x0 with real x0.

By §3.2 unmatched square chord D∈U, |D|²=h, and (2.4) perpendicular normal gives Z∈U with Im(conj(D)Z)=h. In rank1 U=K norm would give h∈B, impossible. In rank2 expand D=α+γx0, Z=δ+εx0, coefficients in K. Norm has B coefficients; imaginary part of conj(D)Z has coefficients in β0 B. Thus h and h/β0 belong to span_B{1,x0,x0²}. By (4.1) equality of this span with span_B{1,h,h/β0} holds; x0∈L and U⊂L contradiction (2.3). This finishes G21, all offsets and square poses. No bound on actual translation rank or closure used.

## 5. G22 — general mirror orientation, exact residual diagonal class

Keep n≡2 mod4 and gcd(n,3)=1; work in reflection eigenaxes with T positive tangents t0,t0ω,t0ω², unit t0∈L. Assume negative-h embedding of enlarged field. The direction pattern splits into three cases.

### 5.1 Reflection maps some triangle direction to a triangle direction

If ζ^k C sends Rt0ω^j to Rt0ω^l, then
    t0²=± ζ^k ω^{-(j+l)}.
Choose p mod3 with 2p≡j+l mod3. The tangent t_p=t0ω^p satisfies t_p²∈μ_n, hence t_p∈μ_n or i μ_n. Equivalently a linear reflection axis is parallel/perpendicular to that side: if t_p²=ζ^r, then ζ^r C fixes that line and acts +1 along t_p; -I composition handles the perpendicular case. In fact ± signs already in μ_n. G21 excludes this case. This includes reflection merely interchanging two triangle directions, not only an original generator aligned with one.

### 5.2 No reflection maps any triangle direction to any triangle direction OR its perpendicular

Then T's three unoriented direction orbits are distinct, each with stabilizer ±I only. No preserving rotation aligns distinct T directions (3∤n). At most one T orbit meets S: if distinct T orbits matched to S directions, compose their aligners, using orthogonal maps preserve perpendicularity of unoriented directions. If the S directions are same (including opposite), T orbits would agree, impossible. If perpendicular, some H element sends a T direction to the perpendicular of another. In preserving case it would require ω^j∈μ_n times i up to sign, impossible by fourth power (3∤n); reversing ruled out by the assumption. Thus at least two unmatched T sides.

For each unmatched T side, extracted endpoint equality with only ±I gives f(Y)=f(X) in Z[C/U], hence Y+U=±X+U. Two such sides form a connected path through the three vertices; all three vertex cosets lie in one inversion pair. At least two agree, so an actual T edge D_T∈U (every pair of T vertices is an edge).

Write D_T=c+iβ0 d, c,d∈X. Since T tangents in L, c,d∈L. If B-independent, they span X and U⊂L, contradiction. Otherwise choose one nonzero c_* among c,d. Then c,d∈B c_*, and |D_T|²=4 implies
    c_*²∈B, c_*≠0.                                  (5.1)
Indeed writing c=r c_*, d=s c_* with r,s∈B gives c_*²=4/(r²+β0² s²), denominator positive. Divide U by c_* (nonzero real in L) to U', still stable over K with real span containing 1 and dim≤2. U'⊂L would imply U⊂L. This scaling is an algebraic step on vectors, not changing actual group motions.

By §3.1 no reflecting square stabilizer. If reflection swaps perpendicular square directions and one square direction matches T, conjugating that reflection by a matching H map would send that T direction to its own perpendicular, forbidden. Hence in swap case orbit unmatched and §3.3 excludes. Thus square two separate orbits, at most one T matched (because at most one T orbit shares and both square orbits distinct). §3.2 yields D∈U, |D|²=h. By (2.4) Z∈U with Im(conj D Z)=h. In U' the corresponding scaled vectors have norm² and determinant both h/c_*². Rank1 impossible by h∉B; rank2 write U'=K+K x1. The norm/determinant expansions give
    1,h/c_*²,h/(β0 c_*²)∈span_B{1,x1,x1²}.
Independence follows from (4.1) and (5.1). Therefore x1∈L, contradiction. This proves complete exclusion under the stated direction-noncoincidence premise, for every negative-h field including many noncyclotomic mirror orientations. No assumption that t0 itself is algebraic used in this subcase.

### 5.3 A reflection maps a triangle direction to a perpendicular triangle direction, but never to a triangle direction

From ζ^k C carrying Rt0ω^j to Ri t0ω^l we get
    t0²=± i ζ^k ω^{-(j+l)}.
Thus t0 a root of unity, choose p with 2p≡j+l mod3 as before. The special tangent t_p has t_p²∈i μ_n, so t_p belongs to exp(iπ/4) μ_n up to perpendicular/sign, and its direction orbit invariant under perpendicularity. Indeed ζ^r C takes that direction to perpendicular for some r. The other two T directions t_p ω and t_p ω² have orbits exchanged by perpendicularity, since reflecting sends ω to its inverse. All three T orbits distinct, with no reversing stabilizers: preserving coincidence excluded by order; reflecting T→T excluded by assumption (also follows directly from i∉K(ω)). Denote the three orbits O0,O1,O2 where J O0=O0, J O1=O2. J denotes quarter-turn of unoriented directions, commuting with any H action on those directions because reflection anti-commutation changes only sign.

Claim: no T edge vector can lie in U. If D_T=2t for a root-of-unity T unit tangent t belongs to U, write c+iβ0 d as above. B-independent c,d imply U⊂L, contradiction. If dependent, then D_T=c_* z0 with c_* real nonzero and z0∈K, so t²=D_T/conj(D_T)=z0/conj z0∈K. As t² a root of unity, t²∈μ_n by §2, giving a reflecting stabilizer of T direction, contradiction. Thus every T chord outside U.

If at most one T orbit meets square, two unmatched T sides yield a T edge in U by inversion-pair argument of §5.2, impossible. Hence exactly two T orbits must be shared (at most two because square has two perpendicular directions). Since matching O0 would match only O0 by perpendicular invariance, both shared must be O1 and O2, and O0 unmatched. Square directions therefore also roots of unity and none admits reflecting stabilizer (conjugate any stabilizer by matching H map to get a T reflection stabilizer). The two square orbits are distinct, so no swapping reflection either.

Claim: no square edge D can lie in U. If D=a t_s with t_s root-of-unity square tangent, c=Re D and d=Im D/β0 lie in X and in aL. If independent, U⊂aL contradiction. If dependent, t_s²∈K as in preceding argument, hence t_s²∈μ_n would give reflecting stabilizer, impossible. Thus every S chord outside U. G13's enlarged chord still in W; the distinction between U and W is crucial in this remaining pattern.

Finally A12 actual flag equality on unmatched T side in O0 with no other T side or S side and aligners ±I gives actual preserving transporter from one endpoint to other. No translating transporter possible (edge vector outside U hence V). Therefore a half-turn with center the midpoint of that side belongs to G. As h2^(n/2) is centered half-turn, all linear -I maps have offsets in V, so doubled midpoint belongs to actual V. This is stronger than small coset first moment. Exact geometry or another invariant is needed to rule out this diagonal matched class. We have not asserted it feasible.

Cases 5.1–5.3 exhaust all reflection angle patterns, proving G22. In particular all rational-angle mirror axes qualify for negative-h embedding, and all transcendental linear reversing multipliers at finite rotation order qualify by prior G14 coefficientwise extension. In transcendental case only 5.2 can occur (a coincidence in 5.1 or 5.3 forces algebraic root-of-unity relative axes), so such mirror multipliers are COMPLETELY excluded at these n, even with arbitrary actual b. Some algebraic noncyclotomic fields without negative-h embedding not covered. No full even-order theorem for n divisible by 4.

## 6. G23 — actual doubled anchors, and aligned even multiples of three

General lemma (actual group, not only finite order): suppose H contains -I realized by actual half-turn; center that half-turn at 0 (translations unchanged). No reflection in H takes either square direction to itself or the other, and no preserving rotation exchanges perpendicular square directions (i∉H_+). At least one of two distinct square unoriented direction orbits is unmatched to T. Then actual flags for opposite square sides on that unmatched orbit have only preserving transporters with linear I or -I, and no orientation-reversing stabilizer. These transporters have the form z↦±z+v, v∈V, because centered -I is an actual group map.

Write square vertices in positive order P=q-u-v, Q=q+u-v, Rv=q+u+v, Sv=q-u+v, where u,v perpendicular half-edge vectors of length a/2, with the ordering chosen CCW. For direction Ru, A12 gives equality of the two-element actual flag orbit multisets of terminal flags at Q,Sv and start flags at P,Rv. Equality of flags in an orbit implies corresponding points differ by an actual ±I map; we only use this necessary consequence, not converse. Either paired directly Q↔P,Sv↔Rv or crossed Q↔Rv,Sv↔P. If either pairing realized by translation, a square edge lies in V. If both pairings use half-turns, sums of paired endpoints lie in V. Direct pairing yields 2q-2v and 2q+2v in V, difference 4v; cross pairing yields 2q+2u and 2q-2u, difference 4u. Thus always
    2D∈V for some actual square edge D.               (6.1)
If the unmatched orbit is Rv, relabel u,v; same proof. There is no inference of D itself in V when two half-turns used.

For either square outward unit normal n0 let c_+, c_- denote offsets of sides with normals ±n0, so c_++c_-=a. From A11 exact signed orbit equality separately for S, extract oriented line labels in the orbit of n0 into free abelian group on R/(n0·V) by retaining their scalar offsets. This is well-defined for such an orbit: a linear aligner between any eligible square normals is ±I, and any actual affine shift of such aligner is in V. More generally aligner to chosen n0 differs by centered ± maps where appropriate; can equivalently restrict equality to the square labels and note that if two such labels lie in the same actual orbit their offsets differ by n0·V. Both outward labels c_+,c_- and negative labels -c_+,-c_- occur, since -I in H; the other pair has different direction orbit. Equality of actual orbit counts hence implies equality of these two-element multisets modulo n0·V. Cross matching gives c_++c_-=a∈n0·V; direct matching gives 2c_+,2c_-∈n0·V hence 2a∈n0·V. Thus always
    2a∈n0·V.                                         (6.2)
This argument works even if an orbit contains T directions, since A11 counts separately by irrational side-length ratio. It does NOT divide by two in actual V. Taking n0=iD/a in (6.2) gives Z2∈V with
    Im(conj(D) Z2)=2h,
and (6.1) yields Im(conj(2D) Z2)=4h. This is the desired actual doubled anchor, not a lattice containing V. It also applies to same-sign infinite H when no quarter-turn and some unmatched square direction, because no reflections then exist. No new field exclusion claimed for that infinite case.

Application: n≡2 mod4 divisible by 3, mirror axis parallel/perpendicular to a T side. H contains C in T-side axes. L cyclotomic and (2.3). By §3.1–3.3 no reflecting square aligners; since ω∈K all T directions in K and every square/T match would force t∈K or iK, impossible. Both square orbits unmatched. A11 small first moment for T all sides gives h∈i·U=β0 X. Since i h=ω−conj ω∈K, h/β0∈B nonzero, so 1∈X. G23 supplies 2D,Z2 actual translations; D,Z=Z2/2∈U satisfy |D|²=h and Im(conj D Z)=h. Exactly as in G18:
    U=K+K x, x real, x∉L, [B(x):B]=4.
Proof: rank1 contradicts (2.3); h∉B since i h∈K and i∉K. D=α+γx with γ≠0, norm quadratic over B gives h∈B(x), degree of x over B(h) ≤2, exactly2 as x∉L; hence degree4. If α/γ real (in B), determinant divided by β0 would express nonzero h/β0∈B as (x+c)(A+B' x) at a degree-four x, impossible by polynomial coefficients. Thus α/γ=c+iβ0 k, k∈B nonzero. Shift x'=x+c to obtain
    D=γ(x'+iβ0 k),
    x'^2=h/|γ|²−β0² k²>0.
And for Z=Z2/2 as above,
    Z=q D−γ h/(|γ|² β0 k), q∈B,
by coefficient comparison, exactly G18. The actual integrality restrictions here are 2D∈V and 2Z∈V, not necessarily D,Z∈V. This sharpens the aligned order6 case of BETA18 and extends to all aligned orders n≡6 mod12. It does not give an all-order6 exclusion. More broadly any finite H with n divisible by 4 requires new aligner analysis, not covered by these statements.

## 7. G24 — exact arithmetic countermodel for odd multiples of 3

This section addresses the assigned odd multiples-of-three target. It shows that the known arithmetic constraints themselves do not force a contradiction, even keeping actual V and full line/flag orbit equalities. This is not a common dissection, not a fractional partition, and does not claim to satisfy geometric support or actual nonlinear dynamics.

Let n be ANY odd positive multiple of 3, n≥3, ζ primitive n-th root, ω=e^{2πi/3}. In triangle-side axes choose
    h=√3, a=√h,
    x=√(h-3/4)>0,
    A(z)=ζ z,
    B0(z)=conj(z)+b,
    b=x/2 - i/(8h).
Relative maps id,A,B0; actual T centroid at origin, with base horizontal at y=-1/h. Its vertices
    -1-i/h,  1-i/h,  2i/h
are equilateral side2. Let R0=Z[ζ], R3=Z[ω]⊂R0. Set c3=1−ω^-1=2+ω.

### 7.1 Exact actual translation anchors

By G15, V contains (1−ζ^-1)b, its conjugate and b+conj b=x. Since ω is a power of ζ, c3 is an R0-multiple of 1−ζ^-1 (geometric finite sum for positive powers, or inverse identities for negative powers). Thus c3 b∈V. By conjugation of translations under B0, conj(c3) conj(b)∈V; multiplying by the R3 unit c3/conj(c3)=1+ω gives c3 conj(b)∈V. Their difference is
    c3 (b−conj b)= -c3 i/(4h)= -ω/4,
because (2+ω)i h=3ω and h²=3. Hence
    x R0⊂V,  (1/4) R0⊂V
(using conjugation of translations by A to get full R0 multiples, and the unit ω^-1). This is a containment of actual vectors, no density or field-span replacement. In particular 2, 2ω,2ω² and i h/2=(1+2ω)/2 belong to V. Choose
    D=x+i h/2∈V,    Z=-2∈V.
Then
    D conj(D)=x²+h²/4=h,
    Im(conj(D) Z)=h.                                 (7.1)
These are exact G19 anchors. Actual N=C: for n=3, glide/perpendicular ratio v/u=(-1/(8h))/(x/2)=-1/(4h x) is not in h Q since x irrational (x² irrational), so G6 gives density. For n>3 odd, noncrystallographic order gives density from nonzero translations and rotation. Or directly xR3+(1/4)R3 is dense in plane because x irrational, giving arbitrarily small nonzero horizontal translations and their rotations by ω. The whole V need not equal these contained subgroups.

### 7.2 All exact oriented line orbit identities for T

Let g be B0 followed by translation by -5ω/4 (which lies in V by §7.1). Its imaginary displacement is
    -1/(8h)-5h/8 = -(1+15)/(8h)=-2/h.
Thus its affine mirror/glide axis is precisely y=-1/h, and it maps the actual outward oriented base supporting line to its negative. The other two sides obtained by rotations ω,ω² about T centroid, actual powers of A. Conjugate g by those rotations to reverse each such actual side line. Hence every T outward line individually in the same actual G orbit as its negative: A11's T coefficient sum vanishes separately, not only after passing to U. Tangential glide of g does not affect the supporting line.

Every positively oriented T side edge vector is 2,2ω,2ω², all in V. Its translation moves its start flag on that same line to end flag. The determinant is +1, so each side endpoint difference individually zero in the actual twisted flag quotient, satisfying A12's T side. No need to know whether additional reflecting stabilizers kill some orbit.

### 7.3 All exact oriented line and flag orbit identities for S

Take a square with CCW edge vectors D,iD,-D,-iD, arbitrary centroid q. Because |D|=a, its area is h. Use the two translations from (7.1). For side pair with unit outward normals ±D/a, translating by D (or -D) sends one oriented supporting line to the opposite side line with SAME oriented normal, i.e. negative of the other's outward orientation. For the pair normals ±iD/a, the translation Z has projection a on iD/a by (7.1), hence similarly carries the supporting lines to each other with same normal. Each pair therefore gives zero signed actual line orbit sum, satisfying A11's S part. It is immaterial whether the opposite lines are also related by other group elements.

For A12, write square CCW vertices P,Q=P+D,Rv=Q+iD,Sv=P+iD. The sides along ±D have endpoint flags matched within each side by translations ±D, so their terms vanish. For the other pair, Q→Rv and Sv→P, translation D maps the flags on line SvP to those on line QRv, sending P→Q and Sv→Rv. Thus the two remaining endpoint differences cancel exactly (transport sign +1). The whole S endpoint expression vanishes in the actual determinant-twisted flag space. All these equalities hold for ANY q, not merely in a coarser quotient. In particular A11 and A12 compare both outer polygons successfully, with each total zero separately.

### 7.4 The prior field and quartic restrictions also hold

K=Q(ζ), B=K∩R, β0=Im ζ. ih∈K and h∉B because odd conductor. U=K b+K conj b=K+K x: indeed i/(8h)∈K, x∈V, and const nonzero in V. x∉L for L=Q(ξ24,ζ), since x²=h-3/4 and a negative-h embedding of the real cyclotomic subfield would send its square negative. Therefore X=B+B x, [B(x):B]=4: x² determines h, x degree2 over B(h) by x∉L, h degree2 over B. In G18 notation D=x+iβ0 k with k=h/(2β0)∈B nonzero, γ=1. Then x²=h−β0² k²=h-3/4. Z=-2 equals −h/(β0 k), as required. G13 enlarged W=L(x), quadratic over L, real subfield F(x), and every negative-h embedding has negative radicand for x. In eigenaxes u=x/2,v=-1/(8h), ratio u/v=-4h x generates F(x) (h∈F), degree2, correct discriminant. Thus the countermodel meets the exact norm/determinant, field and quartic conditions, not just loose real span. By G21/G22 it is not in a newly excluded order class (n divisible3).

For clarity we choose q=0 to exhibit why this is not a full solution: every T vertex has distance 2/h from 0, greater than square circumradius a/√2 (squared radii 4/3>h/2). Thus even the identity-owned triangle corner cannot lie in S. It fails actual corner support, irrespective of partition. We do not claim any other q gives a solution or fractional feasibility. The example only establishes that all exact line/flag orbit equations and norm/determinant/field constraints above can coexist; their algebraic conjunction is not enough to close odd multiples of 3. It works for n=3 in particular and is reproducible by the explicit formulas without numerical testing. The next proof in that family must use additional conditions, such as β's support and actual recurrence or stronger affine boundary invariants.

## 8. Scope and next tasks

New full exclusion G21 and broader residual classification G22 cover every aligned mixed even order n≡2 mod4 coprime3, plus all no-coincidence mirror orientations with negative-h embedding (including transcendental mirror multiplier), and reduce the remaining such field cases to the diagonal matched pattern with actual midpoint anchor and no T/S chord in U. No claim that the diagonal pattern has feasible actual motions. Finite even orders divisible by 4 and arbitrary algebraic mirror coefficient fields lacking negative-h embedding remain outside this exclusion. G23 applies more broadly to actual half-turn groups, provides exact doubled anchors and quartic extension for aligned odd-half even multiples of three. G24 proves an explicit obstacle to completing odd multiples3 from the known exact arithmetic alone; no full order3 closure, no real T/S counterexample.

G17 audit, all new results G21–24 use A6/J1 finite selected straight cancellation, A11/A12 actual orbits, I1 area normalization, I4 common-center exclusion, G6/G15 exact module and G13 anchor/embedding when specified. No external polygonal theorem used for these direct conditional deductions. We do not use L6 or M6 as lemmas or claim full area closure for arbitrary core. Other roles handle finite-core dynamics and signed-chain method. Main choice this round: preserve small cyclotomic span and actual half-turn aligners; use exact countermodel to locate insufficiency in odd-family arithmetic, rather than unsupported integer search. No change to G17 scope.

Audit targets: (i) even swapped reflection signs, complete ±I/±A aligners, real projected slant identity (4.2); (ii) G22 direction-coincidence cases and independence scaling c_*²∈B, diagonal orbit pairing, actual midpoint; (iii) G23 actual flag multiset with mixed translating/half-turn transporters and line coset doubling (do not divide actual V); (iv) G24 exact constants c3 i/h=ω, actual translation -5ω/4 moving mirror axis, both square support pairs and flag cancellations. Next consider diagonal matched case using actual coupled slant-square flag identities instead of unmatched only, n divisible4 small-field decomposition, and combine explicit G24-like modules with β geometry and α finite exchange. No full preserving infinite algebraic exclusion this round; doubled anchor lemma gives actual V constraint for its unmatched-square no-quarter-turn subcase.

Pinned inputs:
- round-06 synthesis immutable pin in header, M3 G17–19 review and §8 assignment.
- γ R5 https://github.com/tara-sooo/math/blob/8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84/research/dudeney-curved/gamma/round-05.md, actual branch blob verified.
- γ R4 G13/G15 https://github.com/tara-sooo/math/blob/ce1f9410375040d2ddd32607c17d4d7785d8dcf0/research/dudeney-curved/gamma/round-04.md, prior proof audited in R5.
- α A11/A12 https://github.com/tara-sooo/math/blob/b732a93a2c5c99fd81260b203d30b4c165ff746c/research/dudeney-curved/alpha/round-03.md, exact prior section read and integration K1; A6 at alpha R2 fa3ce3d20ca814aeb50e56e6ca07367517962866.
- β BETA18 https://github.com/tara-sooo/math/blob/4c4e792c388fbc6ef05d127c6c5b0b0c127f1d9f/research/dudeney-curved/beta/round-05.md actual §§18.1–18.5 read. Small span and swap calculation consistent; no independent full audit of β geometry.
Standard algebra: cyclotomic degrees/composita, conjugation and vector-space decomposition, finite-support group-ring domain, field embeddings. All new deductions written as ordinary proofs. No new external literature search or novelty claim, no computational experiment or integer search, no Lean proof/build or independent audit. No worktree/dependency copies. Only own report file added; no other role/parent/old polygonal project or CI changes.
