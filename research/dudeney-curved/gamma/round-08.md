# γ round 08 — quarter-turn groups without a negative-embedding hypothesis

2026-12-04 JST. Independent paper proofs; new results pending independent integration audit and Lean verification. No full three-piece impossibility.

Plan: https://github.com/tara-sooo/math/blob/75ee61b19ebaee3e0bd51a7b0f3692ca2632afd5/research/dudeney-curved/round-08-synthesis.md (§§4–6,8–10), blob 9c4733e6adbca0ab318a6e74207ad9bd68c1cf5a.
Previous γ: https://github.com/tara-sooo/math/blob/9465cd0a6c1d48c9bb5015c61b79dcb265b19a4e/research/dudeney-curved/gamma/round-07.md (blob b106e00fa3baf3791ba857eebc23f1d82a473e7b, existing branch read confirmed).
Only own research/dudeney-curved-gamma branch, round-08.md.

## Results

G29 — O6 extension-of-real-embedding and G26–28 central tensor audit passes. In particular physical K_lin and enlarged real F have equivalent existence of a negative-h real embedding; unit square roots do not block the extension. The prior result excludes all n not divisible12 in that embedding class. No reopening of odd or half-odd already excluded cases.

G30 — ALL mixed finite preserving rotation orders n divisible by 12, arbitrary mirror multiplier (NO negative-h embedding premise). In physical T-side axes centered at the preserving rotation, K0=Q(ζ_n), B=K0∩R, U=span_Q V.
* U is itself a quadratic FIELD extension of K0 and is stable under ordinary complex conjugation, even though the actual reversing multiplier need not belong to K0. In particular 1∈U, both physical offsets/linear multipliers belong to U, and [U:K0]=2. The field E=U∩R is quadratic over B, h is a sum of two squares in E; every real embedding of B sending h to −h has no real extension to E.
* If the T/S direction orbits coincide, U=K0(a) exactly.
* If they do not coincide, U=K0(D) for an actual square edge D of length a. Both its real and imaginary coordinates belong to E. No assertion D∈V.
* Consequently the physical REAL linear coefficient field K_lin=Q(h,entries A2,A3) is either B or E. Every transcendental reversing multiplier, every reversing multiplier of degree >2 over K0, and every totally real enlargement of B by its real/imaginary coordinates is impossible. If m∉K0, K_lin=E and [K_lin:B]=2.
* If the mirror makes rational angle with a triangle side, m must be in the ACTUAL linear rotation group μ_n, so there exists a linear reflection parallel to a T side. This excludes ALL unaligned rational-angle mirrors at orders12,24,36,..., complementing O6. It does not exclude aligned rational mirrors.
* If m∈K0 and the S orbit is unmatched, δ30 forces a reflecting aligner on the S directions: for a unit square tangent t, t²∈m μ_n. Thus if m∈μ_n, the square unit tangent is either in μ_n (matched) or in μ_(2n) \ μ_n (unmatched, half-step directions). For each fixed n this is a finite list of orientations, not a claim of geometry feasibility.
This theorem's field and degree conclusions use ONLY the selected straight invariants, not the external polygonal theorem, G13 embedding premise, or δ30. The last unmatched orientation condition uses δ30/L6.

G31 — ALL mixed finite preserving rotation orders divisible by 4 and coprime to 3: the MATCHED square direction orbit case is impossible, WITHOUT assuming negative-h embedding. This is a new exclusion in the previously unclosed exceptional field classes, including orders4,8,16,20,... . The core is a rational symmetric-tensor factorization and comparison of the a coefficient of a unit reversing multiplier. O6 is used to dispose of mirrors already in the totally real cyclotomic base (including T-direction reflection coincidences); the new algebraic contradiction handles the fields blocking negative-h embeddings. All remaining candidates at these n have three distinct T direction orbits, none matching S, no reversing T-to-T aligner.

G32 — exact necessary algebraic and actual-module classification of the remaining n divisible4, 3∤n cases. In physical axes with an appropriate actual T edge horizontal, K0=Q(ζ), B=K0∩R, h∉B, 1∈U and
    U=K0+K0 D,       |D|²=h,
where D is an actual square edge, m∉K0(h).
    [K0(D):K0]=4,   K_lin=K0(D)∩R,
    [K_lin:B(h)]=2.
In particular higher relative mirror degrees (even degrees >2 as well as odd degrees) are impossible. U is a 2D K0-space here, NOT the degree-four field K0(D). In addition actual 2∈V and h∈Im V. A normalized exact necessary form is
    Z=qD=h-r+i y,       q∈K0 nonzero, c=|q|²∈B_{>0}, r∈B,
    y²=(c+2r)h-(3+r²)>0,
    m=A(1-2Z/c),        A∈K0 nonzero,
    |A|²(1+4r/c)=1,
    U=K0+K0 Z=K0+K0 m.
All negative-h embeddings of B(h) fixing B have no real extension to K_lin by this explicit radicand. The actual b is in this 2D small space and has the parameterization b=p+q_b m with p,q_b∈K0, |p|²≠|q_b|². Actual integer translation formula (G15) remains required. This is a rigorously reduced parameter family, not proof it is feasible or a dissection. The new norm and degree equations do not require a negative-h embedding of the actual physical field; in fact the surviving quartic real field blocks that embedding. No claim of complete order4/8 theorem.

Scope: no new full same-sign infinite or mixed infinite elimination this round. Prioritize the explicitly assigned finite orders divisible12 and exceptional n divisible4. New G30–32 are independent of regularity of cuts, and no invalid closure of the selected straight material is used. Where using O6 or δ30, their earlier finite material/L6 and external-theorem dependency ledger remains explicit.

## 1. Common model and small-space notation

T equilateral side2, S square side a=3^(1/4), h=√3=a². Three closed Jordan disks with exact covers and disjoint interiors in both placements, arbitrary Euclidean isometries including reflections. I1 canonical half-boundary weights force equal area even for positive-area boundaries, I2 distinct T corner owners. Normalize h1=id, h2(z)=ζz, h3(z)=m conj(z)+b, |ζ|=|m|=1, ζ≠1, center h2 at origin. b=0 excluded by common fixed point I4. G actual affine group, H linear image, V actual pure translations, U=span_Q V. For finite order n, ζ primitive n-th root, H_+=μ_n and reversing linear parts μ_n m C, C ordinary conjugation. Use physical triangle-side axes, choosing CCW positive horizontal T tangent (so triangle above that side). Changing from one T side frame to another is rotation by a multiple of π/3; field K_lin unchanged because its matrix entries include h, hence all entries of that coordinate rotation and inverse. The origin remains h2 center; actual motion maps not replaced with other group elements.

Write K0=Q(ζ), B=K0∩R. In this round 4|n so i∈K0, K0=B(i), B=Q(cosθ) (ζ+ζ^-1 generates maximal real subfield since ζ satisfies X²−2cosθ X+1 and is nonreal). In particular real/imaginary parts of K0 are in B. All roots of unity in K0 exactly μ_n: if a root of order l lies there, Q(ζ_lcm(n,l))=Q(ζ_n), and Euler φ of a proper multiple of even n is strictly larger (new odd prime or increase in prime exponent increases φ, and 2 already divides n). Thus l|n. B is totally real: conjugation central in cyclotomic Galois group, every embedding of B has real image. We distinguish K0 from physical real K_lin=Q(h,Reζ,Imζ,Re m,Im m)=B(h,Re m,Im m). Do not conflate either with L=Q(ξ24,√ζ,√m) of G13 and F=L∩R.

Actual translation formula (G6/G15), R=Z[ζ], M=m C, cζ=1−ζ^-1:
    V=R cζ b+R M(cζ b)+R(b+M b).                   (1.1)
The commutator h3 h2 h3^-1 h2 gives cζ b; h3² gives b+M b; conjugation gives M(cζ b) and R translates by h2. RHS normal invariant; quotient by RHS translations satisfies linear dihedral relations, including actual order of h2, hence no further kernel. Because Q[ζ]=K0 and cζ invertible in K0,
    U=K0 b+K0 M(b),  dim_{K0} U≤2.                  (1.2)
Proof: U K0-linear from rotation invariance, contains b by first generator, M b by conjugation; reverse inclusion all word offsets in RHS K0-span, since M semilinear for conjugation of K0 and M²=I. All affine displacements in U. U invariant under M and μ_n. IMPORTANT: we work in T-side axes with arbitrary m, not assume ordinary conjugation preserves U. Even if m∉K0, (1.2) remains valid. If 1∈U then m=M(1)∈U. This is the decisive anchor in the new non-negative-embedding cases.

We will use the elementary fact a∉K0(h) for every finite n: K0(h) is contained in a cyclotomic field (h=2cos(π/6)), its real subfield totally real, whereas a has irreducible polynomial X^4−3 by Eisenstein at 3 and nonreal conjugates. Equivalently the negative-h embedding of a cyclotomic real field containing h forbids real square root a. If 3|n (and 4|n), h∈B; there exists real embedding B→R flipping h, by extending the nontrivial embedding of Q(h) to cyclotomic K0 and commuting with conjugation. In particular no z∈K0 has |z|²=h. If 3∤n and 4|n, h∉K0: otherwise ω=(-1+ih)/2∈K0, contradiction by coprime conductors (φ(3n)=2φ(n)). Then no z∈K0 has norm² h either. These elementary facts about K0 are independent of whether the L or K_lin of the actual mirror admits a negative-h embedding.

## 2. G29 — audit of O6 and prior matched tensor arguments

Read immutable O6 in round-08 synthesis and δ R7 §4 (actual source at 9e98e75f2df2f8af369303699a08709db5fe49fb):
https://github.com/tara-sooo/math/blob/9e98e75f2df2f8af369303699a08709db5fe49fb/research/dudeney-curved/delta/round-07.md .
Prior own R7 G26–28 read from actual branch at exact matching blob. Independently check the O6 extension lemma. K_lin⊂F because i∈L, r²=ζ,s²=m with unit r,s, real/imaginary parts and h in L. L/K_lin finite algebraic (i, roots of unity, r,s). Any embedding σ:K_lin→R extends to embedding ρ:L→C by finitely many algebraic roots; ρ(i)=±i. Since ζ=Reζ+i Imζ and m=Re m+i Im m, the images are unit modulus by unit coordinate equations over real σ(K_lin). Square roots r,s still unit; root-of-unity ξ24 unit. Conjugation equals inversion on r,s,ξ24, and on these generators ρ commutes with conjugation. Thus it commutes on all L, maps F into R. Negative-h embedding of K_lin extends, converse restricts. No condition that σ fixes ζ or angle c. This verifies equivalence even if m transcendental or L is not a number field (the extension L/K_lin is still finite algebraic). Do not assert all such K_lin admit the embedding.

G26 check: t0=(1+ε i)/√2, t1=t0ω=c+id, t2=t0ω²=ε(d+ic) with c=(-1−εh)/(2√2), d=(h−ε)/(2√2). Both signs ε=±1 verified by multiplication. In n=2m_odd coprime3, h∉B(β), i∉K0, β=Imζ∉B; c,d B(β)-independent, hence c,d,d/β B-independent. The second endpoint moment of one T singleton with ±I aligners is 8[p]⊙[t]; square opposite pair with ±I is −4[at]⊙[iat]. Expand endpoints and products as in §3 below. With all edge cosets nonzero in G22, factor lemma over Q forces one of two relations t−r at or t−r iat in U, r∈Q nonzero. Comparing two matched orbits after basis expansion in L⊕aL (under G13 embedding a∉L) gives contradiction as in prior G26. The factor uniqueness requires symmetric algebra over Q rather than over K0 in this case. No multiplication of complex representatives modulo U.

G27 divisible3: non-swap shared + unmatched S pair gives chord D∈U; after align with T, D=a t or ia t. Real/scaled imaginary components independent over B force U⊂aL rank1, otherwise t²∈K0. Rotate to T-side axes by L-unit, multiplier in K0, U conjugation-stable in these axes; support a,a/β independent gives same contradiction. Swap matched: t²∈iμ_n, t,at,iat cosets nonzero by independent diagonal components. Three T tangents align by 1,ω,ω² with ±I; S pair and reflected perpendicular pair give four positive centroid terms. Moments −24[t]⊙[it/h] and −8[at]⊙[iat]. Since i/h∈K0, factor over K0 yields λ,μ∈K0 nonzero and v1=(a−λ)t, v2=(ia−μ)t∈U. Their a-coefficients K0-independent because i∉K0; U∩L=0. Conjugating v1 and scaling by K0 unit/nonzero scalar using conj(t)/t∈iK0 gives (ia−i conj λ)t. Subtract v2 yields μ=i conj λ, impossible. Central signs and factors correct. The unmatched/no-reflecting-aligner case uses δ30; not part of new G31 proof except via O6.

G28 quarter-turn factor: four rotations ±I,±i; if reflection exists, four extra aligners via A fixing reference tangent t. P=(e(u)−e(−u))(e(v)−e(−v)) where v=−iu. A fixes u, negates v, product sign minus canceled by determinant twist. Positive 4/8 centroid factor. In no T-direction reflection alignment with gcd(n,3)=1, three T orbits, S one; two unmatched T singleton inversion relations force triangle chord in U. This combinatorial anchor does NOT require negative-h embedding. G28 used negative-h enlarged rank2 condition to get K0-projective chord in eigenaxes, appropriate within its scope. We avoid that step below.

O6 remaining audit: δ38 physical K_lin real embedding fixing c=cosθ and sending h→−h excludes arbitrary Jordan by discriminant Δ∈Q(c), Δ>0 physical, equal (h/4)||q0||²(det N_size)² in binary residual. The embedding fixes Δ, negates RHS. Read actual δ38 determinant comparison and rotation-only similarity gauge: det B_gauge=k, M=(1/k) B_gauge^T M_phys B_gauge, determinant unchanged; conjugating sine sign changes Q sign and preserves determinant. This principal algebra correct. For finite 12∤n, CRT gives r≡1 mod n, r≡5 or7 mod12, choosing 5 for gcd(n,12)∈{1,2,4}, 7 for {3,6}; r unit mod lcm, fixes ζ and flips h. In G28 case if T-direction reflecting aligner, mirror rational angle and extend embedding within cyclotomic compositum; if not, K0-projective chord gives m∈K0 in T-side axes, K_lin⊂B(h), same embedding fixes c. Together with earlier G26–27 and extension lemma, O6 holds at paper level as in synthesis. This audit rederives central algebra, not independently all of A6/L6/δ29/δ30 or δ38 geometric construction. Prior external polygon theorem dependency exactly as integrated ledger (J3 where used to force core; finite material route not applying polygon theorem to virtual signed paths). No new external theorem build.

We use O6 below only when K_lin is in a totally real cyclotomic subfield at 12∤n, which is within its already-audited scope. New arguments do not assume an actual negative-h embedding when deriving U or m constraints.

## 3. Selected endpoint invariants and tensor formulas

A6/J1 finite selected straight system contains all outer edges and actual positive-length matches. Internal terms cancel by opposite physical positive traversal orientation after finite subdivision. A12 signed endpoint flags use [g f]=det(A_g)[f]; reversing stabilizers kill their orbit. A11 oriented support orbit labels use outward normals without determinant and separately vanish for T and S because side lengths 2,a in irrational ratio. We retain exact actual flags and lines when needed; rational quotient is only a legitimate coarsening, not the actual orbit.

Let E0=C/U, K0-vector space, torsion-free additive group. For fixed unoriented reference line direction d, map direction-point endpoint label [d',z+U] to
    Σ_{A∈H:A d'=d} det(A) e(Az+U)
in Z[E0], zero if no aligner. Finite at most4 terms (≤2 per determinant). Precomposition reindexes with determinant sign, affine shifts vanish modulo U, so extraction invariant on positively oriented material boundary chains under rigid motion with orientation correction. Total T and S extracted endpoint differences equal. Group ring domain: finite supports in finitely generated torsion-free abelian subgroup, free abelian, Laurent polynomial ring. Do not assert this for C/V.

We use additive second moment e(z)↦[z]⊙[z] in Sym²_k(E0), where k=Q or K0 indicated. Symmetric algebra is polynomial ring on a basis; nonzero vector degree-one forms irreducible. In particular equality p⊙t=c v⊙w with c∈k nonzero and all factors nonzero forces t proportional over k to one of v,w. And equality of squares [x]²=h[y]² over K0 with h∈K0 nonsquare forces [x]=[y]=0: if both nonzero, factor uniqueness or independence implies [x]=λ[y], λ²=h, impossible; if one zero both zero. These arguments take place in finite-dimensional span and inclusion into full Sym injective.

One positively oriented length-2 T side with tangent t and midpoint p, only ±I aligners, endpoints p±t. The extracted sum is
    e(p+t)−e(p−t)+e(−p−t)−e(−p+t).
Its moment is 8[p]⊙[t].

Square with reference tangent t, half-edge u=(a/2)t, offset v=−iu, centroid q. Opposite pair with positive t,-t and I aligner gives P e(q), P=(e(u)−e(−u))(e(v)−e(−v)), by direct endpoint expansion. Half-turn adds P e(-q). Perpendicular pair with positive it,-it and rotation -i maps its half-edge iu and offset u to u,v, so contributes P(e(iq)+e(-iq)). If H has a reflecting aligner to either square direction, compose with i^k to obtain a reflection A fixing t, so all reversing aligners are A times the preserving aligners. Since A u=u, A v=−v, sign of P negated and determinant -1 restores it. Thus full S expression
    P C_q,  C_q positive sum of 4 or 8 basis terms.    (3.1)
The lower two moments of P vanish (sum coefficients and additive first moment zero), so multiplying by e(c0) for any centroid coset leaves its second moment 8[u]⊙[v] unchanged (expand (c0+z)²). Therefore S second moment is
    −8[at]⊙[iat]     (no reflecting aligner),
    −16[at]⊙[iat]    (reflecting aligner).              (3.2)
These formulas over Q retain i inside vectors; over K0 with i∈K0 one can pull it out as scalar. If S orbit unmatched to T, (3.1) zero and domain gives u or v zero modulo U, hence both actual square chord directions in U because i∈K0. This is the G28 factor, without negative-h embedding. If matched, evaluate S after an ACTUAL group element aligning one of its directions with a reference T direction; invariance permits this evaluation, and matched edge vector at is an H-image up to sign of actual S edge vector, not necessarily a literal original S edge in original pose. Its centroid irrelevant.

When 3|n and 4|n, all T directions in one orbit by rotation ω∈μ_n, all S directions in one by quarter-turn. Fix T tangent t; positive T tangents t,ωt,ω²t, align by preserving 1,ω^-1,ω^-2 and signs, midpoints r o−it/h where o centroid and r=1,ω,ω² in some order. Sum r o=0, so T second moment
    −24[t]⊙[it/h]=−8 i h [t]² in Sym²_{K0}(E0).
If there is a reflecting aligner to a T direction, compose with rotation/sign to get reflection A fixing t. All reversing aligners are A times the preserving ones. Applying A to the summed moment negates i (A is conjugate-semilinear over K0), fixes t, hence changes sign; determinant twist restores same contribution. More directly sum A(r o)=0 and A(-it/h)=+it/h, multiply by -1 from twist. Thus T moment doubled in this case:
    −16 i h [t]².                                   (3.3)
If T and S direction orbits matched, existence of a reflecting aligner is the SAME for both after aligning by group element: a reflection fixing an unoriented reference line exists iff an aligning reflection, since rotations align each polygon's directions to it. So the doubling factor in (3.2) and (3.3) cancels. These explicit factors will be important below.

## 4. G30 — multiples of 12: field theorem without any actual-field embedding hypothesis

Let 12|n, physical T positive horizontal tangent t=1. Then i,ω,h∈K0 and h nonsquare in K0 (since a∉K0, the only complex square roots of h are ±a). There is one T orbit and one S orbit.

### 4.1 Matched case

By (3.2)–(3.3) over K0, cancelling common doubled factor if present and nonzero scalar -8i gives
    [a]²=h[1]²  in Sym²_{K0}(C/U).
Since h nonsquare in K0, both cosets zero by square factor lemma. Thus 1,a∈U. K0-independence of 1,a and dim≤2 give
    U=K0+K0 a=K0(a).                                (4.1)
No rank-two or negative-h G13 assumption used. Because U invariant under M and contains1, m=M(1)∈U. Actual b∈U by (1.2). This is a FIELD and conjugation-stable, real subfield E=B(a), quadratic over B. Physical K_lin=B(Re m,Im m)⊂E. If m∉K0 then at least one of its coordinates outside B, K_lin=E; if m∈K0, K_lin=B. All negative-h real embeddings of B have no real extension to E, because a²=h. The tensor here forces the square chord in U after aligning to t=1 and therefore all original square chords in U, since H preserves U.

### 4.2 Unmatched case

T extracted moment alone zero, (3.3) forces [1]²=0 hence 1∈U. S unmatched factor (3.1) forces an actual square edge D∈U, |D|²=h. Since h flips sign under some real embedding of B, no D∈K0 can have norm h (real/imag parts in B). Thus D∉K0, so
    U=K0+K0 D.                                      (4.2)
It is not automatically a field; we prove that using M, without assuming ordinary conjugation invariance.

As above m=M(1)∈U, write m=A+C D, A,C∈K0. If A=0 then 1=|m|²=|C|² h, impossible by real embedding of B flipping h (C≠0). So A≠0, including m∈K0 case. Since M(D)=m conj D∈U and D conj D=h∈K0,
    M(D) = A conj D+C h.
Subtract C h and divide by A over K0: conj D∈U. Write conj D=P+Q D, P,Q∈K0; Q≠0 because otherwise D∈K0. Then
    Q D²+P D=h.
D∉K0 implies degree exactly2 over K0. Consequently
    U=K0(D),  [U:K0]=2, U stable under conjugation.   (4.3)
Real E=U∩R a field, U=E(i) (i∈K0, conjugation-stable), [E:B]=2. Writing D=x+iy with x,y∈E yields h=x²+y², so no real extension to E of any negative-h embedding of B. Again physical K_lin=B or E according as m∈K0 or not. Actual b∈U and m∈U. The square's original unit tangent belongs to U(a) because D/a or its quarter-turn, [U(a):U]≤2. We do not assert D∈V or U necessarily K0(a) in unmatched case.

This proves field conclusions in ALL 12|n cases independent of G13 actual F and K_lin negative-h hypotheses. It also proves both actual b and m algebraic; any transcendental reversing multiplier impossible, and [K0(m):K0]≤2. For a non-K0 reversing multiplier, K_lin exactly quadratic E over B, not totally real and every negative-h embedding of B blocked. No assertion every quadratic m feasible. Note the contrast with n not divisible12 where h∉K0 and subtraction of C h is not allowed in the small space; §6 handles that differently.

### 4.3 Rational-angle and remaining direction classification

Suppose the linear mirror makes rational angle relative to any T side. In physical T-side axes m root of unity. If m∉K0, then K0(m)=U by quadratic field conclusion, cyclotomic. Its real subfield E would be totally real, hence every real embedding of B extends to a real embedding of E (finite extension and total reality), contrary to h sum of two E squares and negative-h embedding of B. Thus m∈K0 and, by roots-of-unity lemma §1, m∈μ_n. Then ζ^k m=1 for some actual linear element, so C∈H, reflection parallel to horizontal T side. This excludes all UNALIGNED rational-angle mirrors at every n divisible12. Together with O6, N6, and previous odd closure, all surviving rational-angle finite mirrors are at n divisible12 with a linear reflection aligned to T (not necessarily original h3's own axis, and no claim its actual affine axis lies on the side). No claim that even this aligned class feasible.

More generally m∈K0 (not necessarily root of unity) gives K_lin=B, which has negative-h embedding. If S orbit unmatched and no reflecting aligner between its directions, N6 direction bridge and δ30 free q would give h sum of two B squares, impossible. Hence some reflecting aligner on S exists; composing with rotation quarter-turn to fix its direction gives
    t_s² ∈ m μ_n                                   (4.4)
for a square unit tangent t_s (unit square root sign irrelevant). For m∈μ_n, t_s∈μ_(2n). Matched if and only if t_s∈μ_n, since T directions in μ_n and H=<μ_n,C> in physical axes. Unmatched half-step directions t_s∈μ_(2n) \ μ_n. Therefore finite exact list of square orientations for each rational-angle surviving n (up to square symmetries); for n12 they are multiples of 15° relative to horizontal, with matched multiples of30° and other half-step directions, modulo90° square rotation. Both cases remain open.

For unmatched with m∈K0, t_s²∈K0 and D²=h t_s²∈K0. Thus D pure quadratic radical over K0; E can be generated by nonzero real or imaginary part of D, each squared in B because Re/Im of D² and norm h in B. For rational-angle half-step t_s, D=a t_s, a real, E=B(a Re t_s) when Re t_s≠0 (if zero use imaginary part). Its square h(Re t_s)²∈B and generator outside B by negative-h norm; all half-step directions non-horizontal/nonvertical. This gives explicit field of physical b's coordinates. Does not settle actual geometric recurrence.

## 5. G31 — orders divisible4 coprime3: exclude ALL matched cases including exceptional mirror fields

Let 4|n, 3∤n. Thus h∉K0, i∈K0, K0(h) cyclotomic subfield, [K0(h):K0]=2, a∉K0(h). We may assume a hypothetical solution not already excluded by O6. In particular
    m∉K0(h).                                        (5.1)
Indeed if m∈K0(h), K_lin⊂B(h) totally real, negative-h embedding exists (also fixes c by CRT), contradict O6 or δ38. This is an implication from prior O6, not imposing negative-h embedding on remaining actual field.

No reversing linear element sends any T direction to any T direction: in T-side axes with T tangents 1,ω,ω², alignment requires m=±ζ^k ω^j for some integers k,j; then m root of unity, K_lin cyclotomic real, already excluded (alternatively m∈K0(h), contradiction (5.1)). No preserving rotation aligns distinct T directions since 3∤n. Thus three separate T direction orbits, each with ±I aligners only. S one orbit by quarter-turn. At least two T singleton orbits unmatched. For each unmatched T edge endpoints x,y, endpoint extraction gives e(y)+e(-y)=e(x)+e(-x), hence [y]=±[x] in C/U. Two such edges connect all T vertices, all three cosets in one inversion pair, two agree. Thus an actual T edge lies in U. Choose physical axes so this T side horizontal with positive tangent1 (T above). Since its length2 and U rational vector space, 1∈U. m∈U from M(1). Rotation of axes by T-side angle multiplies m by a root of unity in K0(h), so (5.1) unaffected. We still use K0=Q(ζ), since rotations commute, physical K_lin unchanged as noted §1. No ordinary conjugation stability of U assumed.

Suppose S orbit matched to one of T orbits. Let t∈{1,ω,ω²} its T tangent. There is NO reflecting stabilizer on that square orbit (would yield reflecting T-to-T aligner by matching transport), and no reflection aligning perpendicular S directions (compose with quarter-turn to get such stabilizer). After invariant evaluation of S aligned with t, second moment over Q is
    8[p]⊙[t]=−8[at]⊙[iat].                          (5.2)
One T singleton ±I only; S all four ±I,±i; signs and numeric factors §3. Note i scalar in K0, but here take symmetric algebra over Q, so [iat] is kept as a vector.

If one square chord coset zero, both zero (i∈K0), yielding a t∈U. If [t]=0, RHS zero in domain and again both zero. Otherwise RHS nonzero, all factors nonzero, and unique factorization over Q forces [t] proportional over Q to [at] or [iat]. Thus there is a rational or purely imaginary rational λ (including 0) with
    z=t(a−λ) ∈ U,   λ∈Q ∪ i Q.                     (5.3)
For example if t−r i a t∈U, divide by nonzero scalar -r i∈K0 to get (a−1/(r i))t∈U. λ=0 in zero square-coset case. This stronger restriction than an arbitrary λ∈K0 is why use Sym_Q instead of Sym_K0.

z∉K0(h), since t nonzero in K0(h), a∉K0(h). Therefore 1,z K0-independent, U=K0+K0 z. By m∈U and (5.1) write
    m=A+C t(a−λ),  A,C∈K0, C≠0.                   (5.4)
Both A,C constants in SMALL K0; not arbitrary enlarged coefficients. Set v=A/C∈K0. Use unit equation |m|²=1, divide by |C|² nonzero, let w=v conj(t)−λ∈K0(h). Because a real:
    |a+w|² = a² + 2 a Re w + |w|²
             = 1/|C|².
The constant and Re w belong to B(h) and a∉B(h), so comparing independent components over B(h) gives
    Re(v conj t−λ)=0,   h+|w|²=1/|C|²∈B.          (5.5)
Write w=i y, y∈B(h). If t=1, y∈B (v∈K0, λ∈K0), contradiction h∉B.

If t=ω or ω², write t=(-1+ε i h)/2, ε=±1, v=v_R+i v_I, v_R,v_I∈B. First equation (5.5):
    −v_R/2 + ε h v_I/2 = Re λ∈B.
Since h∉B, v_I=0 and v_R=−2 Re λ. Thus
    y=−ε h v_R/2 − Im λ.
Because λ is real rational or purely imaginary rational, either Imλ=0 or Reλ=0 (possibly both). In first case y∈h B, in second y∈B. In either case y²∈B since h²=3. This contradicts h+y²∈B in (5.5). All cases impossible.

This is G31. It requires only prior O6 for mirrors in K0(h)/rational-angle cases, and finite straight invariants with rational tensor and unit norm for all remaining matched possibilities. In particular no negative-h assumption on the actual mirror field in new part. It excludes matched orbit even if K_lin already contains a or h sum of squares; the contradiction uses h∉B and λ in Q ∪ iQ, NOT negative-h embedding of actual coefficients. n=4 is covered. Unmatched case still possible as formal arithmetic, treated next.

## 6. G32 — exact reduction of unmatched residual n divisible4 coprime3

Continue §5, so 1∈U, m∈U, m∉K0(h), no reflecting aligners between T directions, T three distinct singleton orbits, S one unmatched orbit (G31). Factor (3.1) gives actual square chord D∈U with |D|²=h. Since h∉K0, D∉K0 (K0 conjugation-stable). Thus
    U=K0+K0 D.                                      (6.1)
This is small space only; we next determine field generated by D and physical m.

### 6.1 Degree-four small-field and quadratic physical mirror field

Write m=A+C D with A,C∈K0, C≠0 by m∉K0(h). A≠0: if A=0 then 1=|m|²=|C|² h∈B h, impossible h∉B. Write M(D)=m conj D=P+Q D with P,Q∈K0. Multiplying by D gives
    Q D²+(P−h C)D−h A=0.                            (6.2)
This is a nonzero polynomial over K0(h) of degree≤2 (constant nonzero). Also conj D=(P+Q D)/(A+C D)∈K0(D), denominator m≠0. Hence K0(D) conjugation-stable and h=D conj D∈K0(D). It follows [K0(D):K0(h)]≤2. Degree1 would give m∈K0(h), excluded. So [K0(D):K0(h)]=2 and [K0(D):K0]=4. In particular U=K0+K0 D is NOT the whole degree-four field.

Let E=K0(D)∩R; stable conjugation and i∈K0 give K0(D)=E(i), [E:B]=4, [E:B(h)]=2. Physical K_lin=B(h,Re m,Im m)⊂E. Since m∉K0(h), at least one coordinate outside B(h); quadratic degree gives
    K_lin=E, [K_lin:B(h)]=2.                         (6.3)
Consequently no transcendental mirror multiplier or higher (including even >2) relative degree of physical linear field over B(h) can survive. This narrows O6's previous requirement of an arbitrary even extension degree to exactly two at all these n. Also K0(m)=K0(D) since C≠0 and A,C∈K0. The norm equations themselves show h sum of two squares in E, but E lacks a real extension of negative-h embeddings fixing B. We derive explicit radicand next. This is not a contradiction; we characterize the exceptional field instead.

### 6.2 Actual V anchors from T flags and lines

All three T singleton direction orbits now unmatched. Exact A12 on each side separately gives actual equal endpoint flag orbits, with only preserving aligners ±I and no reversing stabilizer. Hence the endpoints of each side either differ by an actual translation in V or are mapped by actual half-turn preserving its line and exchanging them. We centered h2, so ζ^(n/2) gives actual centered -I map; all -I affine maps have offset in V (compose with centered -I). A half-turn swapping endpoints x,y thus gives x+y∈V.

Exactly one T edge direction has its actual length-2 edge vector in U. At least one already by singleton inversion path and choice of horizontal base. If another, then ω or ω²∈U after rational scaling, 1∈U. Since ω∈K0(h) \ K0, this would imply U=K0+K0ω=K0(h), contradict m∈U and (5.1). Thus both slant edge vectors outside U hence not in V; their actual flag matches MUST be half-turns about their midpoints. Write T vertices
    A_v=x−1+i y0, B_v=x+1+i y0, C_v=x+i(y0+h).
Then
    A_v+C_v, B_v+C_v ∈ V.
Subtract them:
    2∈V.                                           (6.4)
This is stronger than rational span anchor. Moreover exact A11 on horizontal base supporting line: its unoriented direction orbit contains no other T side, so its outward line must be in same ACTUAL orbit as its negative. A linear transporter reversing its outward normal can only be -I, since any reflection taking its unoriented direction to itself excluded, no other rotation sends that normal to negative. Thus some actual -I affine element z↦−z+v, v∈V maps base line to itself, giving Im v=2y0. Subtract its imaginary coordinate from that of A_v+C_v or B_v+C_v, which equals 2y0+h, to obtain
    h∈Im V.                                        (6.5)
These statements do not say ih∈V or h∈V. They are genuine exact integer subgroup constraints and use actual affine line/flag invariants, not projection of closure N. They hold in chosen T-side axes (a Euclidean frame, not arbitrary rescaling). This step uses h3 actual offset still unknown; no geometric support feasibility asserted.

### 6.3 Explicit normalized mirror equation

Use (6.5) and U=K0+K0 D. Since K0=B+iB,
    Im U=B+B Re D+B Im D.
Therefore choose r∈B and nonzero q∈K0 such that
    Re(q D)=h−r.
Indeed h expressed as B-linear combination of 1,Re D,Im D; choose real/imag parts of q accordingly. q≠0 because h∉B. Define Z=qD, c=|q|²∈B strictly positive, and y=Im Z. Then
    Z=h−r+i y,
    y²=c h−(h−r)²=(c+2r)h−(3+r²).                 (6.6)
y nonzero: if y=0 then Z∈K0(h) and D=Z/q∈K0(h), degree contradiction. Hence radicand positive physically. No assertion Z actual translation; it is a K0 multiple of D and belongs to U. U=K0+K0 Z with Z∉K0(h). Write m=A+C' Z, A,C'∈K0, C'≠0 (m∉K0(h)). From M Z=m conj Z∈U, and conj Z=2(h−r)−Z, norm Z=c h:
    M Z = 2A(h−r)−A Z+C' c h
         = −2A r−A Z+(2A+C' c)h.
Since U=K0+K0 Z and h∉U (if h∈U then U=K0(h), impossible), the final coefficient must vanish. Thus C'=-2A/c, A≠0, and
    m=A(1−2Z/c).                                   (6.7)
Take norm, using Re Z=h−r, |Z|²=c h:
    1=|A|² (1−4 Re Z/c+4 |Z|²/c²)
     = |A|² (1+4r/c).                              (6.8)
So 1+4r/c positive and reciprocal norm square in B. These equations give explicit algebraic form of every candidate mirror multiplier for the remaining n divisible4 coprime3. They are necessary, not asserted sufficient.

Field K0(D)=K0(Z)=K0(h,y), because h known from norm, and y=(Z−(h−r))/i. Thus physical K_lin=B(h,y) with y² as (6.6). Since physical radicand >0 and h>0, c+2r>0. Under any real embedding of B(h) fixing B and sending h negative, the radicand becomes
    −(c+2r)h−(3+r²)<0.
Hence no real extension to K_lin, giving explicitly the blocked embedding required by O6. For any embedding of B not identity, the same positive-sign argument does not automatically apply to c+2r or physical radicand; we only claim the specified embeddings fixing B here, and full absence of negative-h embeddings follows more generally from O6 or h sum of two E-squares. This distinguishes the necessary arithmetic reduction from a contradiction. At n=4, B=Q, c is a sum of two rational squares (q∈Q(i)), r rational; (6.6)–(6.8) give explicit quartic real field over Q and rational norm conditions. At n=8,16 etc B is appropriate real cyclotomic subfield.

Since m=A+C'Z with C'≠0, U=K0+K0 m. Actual offset b∈U, write b=p+q_b m with p,q_b∈K0. Then
    M b=m conj b=conj(q_b)+conj(p)m.
By (1.2) b,M b must span U, so determinant of their K0 coordinate columns is
    p conj(p)−q_b conj(q_b)≠0.                     (6.9)
Thus actual offset parameterization with |p|²≠|q_b|²; actual V still given exactly by (1.1) with b, M and R=Z[ζ]. Require (6.4),(6.5) on that actual module, not just U or its closure. These remaining integer and geometric conditions not solved. No proof there exists any feasible actual pose. In particular the result does NOT close order4, even though all matched cases and all degrees other than the specified quadratic extension are eliminated.

A useful arithmetic point for further work: equations (6.6)–(6.8) describe mirror m by just r∈B and q,A∈K0 with exact norm equations and radical. One can test actual module conditions using algebraic representations in K0(h,y). Unlike arbitrary algebraic no-negative-h mirror field, it is now a precisely prescribed quartic extension of small K0 (real physical degree2 over B(h)). No uniform bound on denominators, integer coefficients or geometric offsets beyond prior β results claimed.

## 7. Overall finite quarter-turn consequences and scope

For finite mixed n divisible4, these results exhaust the two divisibility cases for the new field-degree reduction:
* 12|n: G30 all mirrors, [K0(b,m,D):K0]≤2 in sense b,m and actual square chord all in same U quadratic field (indeed D∉K0, field exactly quadratic). Matched U=K0(a). Unmatched U=K0(D), m unit with field K_lin=B or E. Rational-angle mirror m∈μ_n, fixed n only matched or half-step square orientations via δ30 if m∈K0. Transcendental and >2 relative mirror fields excluded unconditionally, unaligned rational angles excluded. Aligned rational angles still open.
* 4|n, 3∤n: G31 eliminates all matched cases independent of actual embedding; G32 every remaining has m∉K0(h), S unmatched, T no reflection-to-T alignment and exact 2∈V, h∈Im V, U=K0+K0 Z, K_lin=B(h,y) specified by (6.6)–(6.9). In particular degree exactly2 over B(h), absolute degree over B 4. No entire finite order exclusion beyond O6, but a strictly narrower exceptional field/pose family. G32's proof needs O6 to exclude m∈K0(h) and rational-angle mirrors, and G31 to exclude matches; new polynomial/actual flag steps use only finite selected skeleton.

Together with N6/O6, all rational-angle finite mixed candidates must have n divisible12 AND linear H reflection aligned to a T side. This is stronger than previous requirement 12|n alone. All transcendental mirrors at n divisible4 now excluded (previous only coprime3); for other even n prior O6/G27 excludes transcendental mirrors since 12∤n. The entire finite mixed transcendental mirror class is therefore excluded across all n>2 (odd already N6), using combined earlier results and G30. We do not extend G32 to n≡2 mod4 without negative-h embedding, where i∉K0, nor assert all finite H excluded.

New direct proofs G30 field/degree/rational-angle and G31's unit comparison, G32 flag/norm arithmetic do not rely on G13's enlarged negative-h embedding for actual field, on regularity, or on signed-area deformation of selected straight chains. Combined full G31/G32 exclude the already closed subfamilies via O6, with its δ38/L6 and prior external-theorem dependency ledger; G30 unmatched m∈K0 orientation-list conclusion invokes δ30/L6. New proofs do not claim independent external polygon impossibility theorem verification. No new actual recurrence, Hall computation or full infinite-order theorem. Same-sign infinite algebraic groups remain under K3/G16/δ37, mixed infinite h∈Q(c) under δ39; this round chose finite quarter-turn groups as assigned priority.

Suggested next audit: (i) all-quarter-turn S factor and T reflected centroid sign in §3 (especially factor2 common in matched 12|n); (ii) G30 conjugation of D from M(D)−C h, A≠0 via negative-h embedding of SMALL B; (iii) G31 Q-tensor proportionality yields λ∈Q∪iQ, then unit equation (5.5), no i scalar in Sym_Q; (iv) G32 actual midpoint and base-line membership, h∈Im V not ih∈V; normalize Z=qD, compare (2A+C'c)h∈U and h∉U; field degree and blocked embedding. Consider use of exact normalized G32 field and actual module conditions for order4 with β geometry, or n12 aligned half-step finite exceptional orientations with δ38 discriminant/core constraints. Need new ideas to close U=K0(a) matched aligned n12, and no-negative-h half-odd fields. Do not infer that field classification is sufficient or that arbitrary ray linear holonomy implies actual words.

Pinned dependencies:
- round-08 synthesis header O3/O4/O6 and §9 assignment.
- own R7 G26–28 header; prior G13/G15, G17–23 at immutable pins in previous reports; actual prior branch blob verified.
- δ R7 δ38/39 at 9e98e75f2df2f8af369303699a08709db5fe49fb, actual §4 source read and central algebra checked; N6/δ30 free-normal theorem at δ R6 4485be0cce72809fe21b26959390790c2e76bff5, prior G25 audit.
- α A6/J1 at fa3ce3d20ca814aeb50e56e6ca07367517962866, A11/A12 at b732a93a2c5c99fd81260b203d30b4c165ff746c, prior exact reads and integrated K1; L6 finite material from R5 synthesis.
Standard algebra: cyclotomic degrees, field conjugation/embedding, group-ring domain, symmetric algebra factorization, coefficient comparison. All new deductions in this report, no external literature search, numerical experiments or computer enumeration, Lean proof/build, independent new audit or priority claim. No worktree/dependency copy, no other math branch/parent/old polygonal project or CI changes.
