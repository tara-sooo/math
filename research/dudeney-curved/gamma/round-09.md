# γ round 09 — finite mixed rotations: exact quadratic physical field and integer module anchors

2026-12-04 JST. Ordinary mathematical proofs and an exact finite integer enumeration. New deductions pending independent integration audit and Lean verification. No full unrestricted three-piece impossibility.

Plan: https://github.com/tara-sooo/math/blob/949e9b93f213624929513047abe586869ebe1aea/research/dudeney-curved/round-09-synthesis.md (§§4–5,7–9), blob 5e085c7f5bfea0282731eacbe0d22b872eb29539.
Prior γ: https://github.com/tara-sooo/math/blob/e45557591edb2e9619006738ea085a4b64f39ffe/research/dudeney-curved/gamma/round-08.md (blob c69b96e80d246405d3430b1db7d42f6395cd36fb; existing branch read confirmed).
Continue research/dudeney-curved-gamma, own round-09.md only.

## Results

G33 — audit G30–32 and P7a/b, use δ44 in its exact scope. The new δ44 theorem eliminates all totally real physical linear fields, including rational-angle mirrors at multiples12. The previous surviving matched K=B(a) at 12|n requires m outside the rotation cyclotomic field. Recheck tensor prefactors, field closure and conjugation, actual midpoint and line anchor, and degree of physical real field. No independent full rebuild of δ42–43 surface topology in this report.

G34 — all half-odd even finite rotation orders n≡2 mod4, n>2 (including orders6,10,14,18,...), without assuming a negative-h embedding of the ACTUAL physical field. Using δ44, any survivor has NO shared direction orbit between T and S; no reflecting linear element sends a T direction to any T direction or its perpendicular. Both square direction orbits are distinct (no swapping reflection); reflecting stabilizers of individual square directions are not excluded. In physical T-side axes with an appropriate T edge horizontal, put K0=Q(ζ), K1=K0(i), B=K0∩R, B1=K1∩R, U=span_Q V. Then
    U=K0+K0 D=K0+K0 m, 1∈U,
    |D|²=h, D actual square edge,
    [K0(D):K0]=4, [K0(D):K0(h)]=2,
    K_lin=K1(D)∩R, [K_lin:B1(h)]=2.
U is a 2D small space, NOT the quartic field. Exactly one of the perpendicular square edge directions has its chord in U, both are in K_lin(i). If 3|n, K1=K0(h) and K1 U is a quadratic field over K1; if 3∤n, i∉K0(D) and K1 U is not a field (K1(D) has degree4 over K1). The complete shared-orbit exclusion uses a norm coefficient comparison, not G13's earlier negative-h premise. The field result requires δ44 only to ensure m outside the totally real base K1(h); given that premise the new proof uses finite selected straight invariants alone.

G35 — combined ALL finite mixed rotation survivors (even n>2): physical real K_lin is an EXACT quadratic extension of F_b=Q(h,cosθ,sinθ), every actual offset and every actual square side vector has coordinates in K_lin. For any such candidate, in appropriate physical axes 1∈U and
    U=K0+K0 m,\quad b=p+q m,\quad p,q∈K0,\quad |p|²≠|q|².
There exist nonzero d,e∈K0 such that an actual square edge D=d+e m and
    r=|d|²+|e|²,\quad s=conj(d)e,\quad
    y²=(2r h−3−(|d|²−|e|²)²)/4>0,
    m=((h−r)/2+i y)/s,\quad K_lin=F_b(y).
Here r, |d|², |e|²∈B (small real cyclotomic field), and y real outside F_b. This gives a uniform explicit radical form, even for orders6 and the formerly arbitrary even-degree mirror extensions. It blocks every negative-h real embedding of F_b by explicit radicand sign. This is necessary and not sufficient for actual dissection. For matched 12|n, further m=C(a+i r0), C∈K0 nonzero, r0∈B nonzero, |C|²(h+r0²)=1 and every negative-h real embedding of B has σ(r0)²>h.

G36 — actual integer anchors and offset formula. If 3∤n (any remaining even n), exact A12 and A11 force
    2∈V,\quad h∈Im V
in the chosen horizontal T-edge frame. If 3|n and T's direction orbit is unmatched to S (including ALL remaining half-odd even orders divisible3), exact A12 and A11 force
    12∈V,\quad 2h∈Im V.
The new 12 anchor is obtained by EXHAUSTIVE exact enumeration of 6 permutations × 8 half-turn signs in the actual endpoint flag identities over the Eisenstein integers, with reproducible code and actual run result (36 cases horizontal step2, one step4, 11 step6, universal lcm12). It is not a density claim or dividing in V.
For both cases let ell=2 or 12 respectively, R=Z[ζ], cζ=1−ζ^-1. The actual reversing offset necessarily has the parameterization
    b=ell (conj(r1)−s1 m)/(|r1|²−|s1|²),
    r1,s1∈R, r1−s1∈cζ R,\quad |r1|²≠|s1|².
The displayed congruence is automatic for every even n>2 not a power of2; for n=2^k it is parity modulo cζ (R/cζ R=F2). For fixed m this is an exact characterization of the actual integer anchor ell∈V, within the small span rank-two class; it is stronger than merely writing b as arbitrary K0 coefficients. This is useful at order4/6/12 unmatched cases. For 12|n matched S/T, the proof does not supply ell∈V; it supplies the independent actual projection constraints 2h,4a∈Im V (in a T-side horizontal frame). For half-odd even orders with no reflecting stabilizer of square directions, G23 continues to force actual 2D,Z2∈V, det(2D,Z2)=4h for the unique square edge direction in U.

No full order4/6/12 closure, no new infinite-order theorem, and no numerical Hall search. These deductions narrow every remaining finite field-compatible class to a prescribed quadratic physical extension and, except matched multiples12, to the explicit actual integer offset formula. No assertion that the resulting parameter families admit actual three-piece dissections.

## 1. Setup, dependencies, and audit

T equilateral side2, S square side a=3^(1/4), h=√3=a². Three closed Jordan disks with exact covers and disjoint interiors in both placements, arbitrary rigid motions. I1 canonical half-boundary weights justify equal area even with positive-area boundaries; I2 distinct T corner owners and wedge. Normalize relative motions h1=id, h2(z)=ζ z centered at origin, h3(z)=m conj(z)+b for mixed determinants, |ζ|=|m|=1, b≠0 by I4. G actual affine group, H linear image, V actual pure translations, U=span_Q V. Distinguish V, rational span, closure N. Finite preserving order n gives H_+=μ_n, the actual cyclic rotation group, reversing parts μ_n m C, C conjugation. n=1,2 and odd n prior exclusions (N6 etc.); only even n>2 here. All coordinates physical orthonormal, lengths 2,a unchanged. Choose axes along a positively oriented T edge as convenient; such rotation by a T-side angle multiplies m by a root of unity and does not change K_lin (coordinate matrices in Q(h)).

Set K0=Q(ζ), B=K0∩R, K1=K0(i), B1=K1∩R. K0 and K1 are complex cyclotomic fields, B,B1 totally real. K1=B1(i), B1=Q(Re ζ,Im ζ) because K1 is generated by those real entries and i. Set F_b=B1(h), K_lin=F_b(Re m,Im m)⊂R physical real field. For 4|n, K1=K0. For n=2l with l odd, K0=Q(ζ_l), i∉K0 (degree doubles on adjoining i by Euler phi), and h∉B: if 3|l, ih=ω−conj ω∈K0 and h∈K0 would give i∈K0; if 3∤l, h∈K0(i) would imply ω=(-1+ih)/2∈Q(ζ_4l), contradicting cyclotomic compositum degree. Here ω=e^(2πi/3). Thus for half-odd even orders always h∉K0. If 3|l, h∈K1 and K1=K0(h) (both extensions degree2); if 3∤l, h∉K1. For 4|n, 3∤n also h∉K0 by the same missing factor3 cyclotomic degree. For 12|n h∈B, with real embedding B→R sending h negative. No element of K0 has norm² h in ANY of these cases: norm lies in B, either h∉B or its negative real conjugate contradicts sum of squares in B. The element a is outside every cyclotomic field: it is real, X^4−3 is irreducible by Eisenstein, has nonreal conjugates, whereas a real subfield of a cyclotomic field is totally real. In particular a∉K1(h). These facts refer to SMALL fields, not a negative-h embedding of K_lin.

Actual module formula G15:
    R=Z[ζ], cζ=1−ζ^-1,\quad M(z)=m conj z,
    V=R cζ b+R M(cζ b)+R(b+M b).
                                                         (1.1)
The commutator h3 h2 h3^-1 h2 gives cζ b, h3² gives b+M b, conjugation supplies second translation and rotations supply R multiples; quotient by their normal translation subgroup satisfies actual linear dihedral relations. Taking rational span, Q[ζ]=K0 and cζ invertible in K0 give
    U=K0 b+K0 M b, dim_K0 U≤2.                         (1.2)
All affine displacements in U, invariant under actual H, M semilinear over conjugation of K0. Do NOT assume U invariant under ordinary conjugation unless proved, nor K0(i)-linear for half-odd orders. The anchor 1∈U gives m=M(1)∈U.

### 1.1 Use of δ44 and audit of its application

Read actual δ R8 §4.1–4.2, §5.1–5.2 at f2bb9b9a874a78986e003cadf5f7901525669499:
https://github.com/tara-sooo/math/blob/f2bb9b9a874a78986e003cadf5f7901525669499/research/dudeney-curved/delta/round-08.md .
Use the theorem as integrated in round-09: for arbitrary Jordan cuts, h=sum of two K_lin-squares, and if actual square direction is K_lin-projective then the actual side vector lies in K_lin²; if actual unit direction in K_lin² then a∈K_lin. No inference that actual unit direction must be K_lin-valued. Full topological proof δ42–43 (local-coefficient intersection pairing of thickened ordered graph, split rank2) independently assigned α and δ; not re-proved here. δ44 uses L6/δ29–30/δ36/δ42–43, not a polygonalization of wild arcs; prior external theorem dependency exactly I6/J3 as in synthesis. Audit here of APPLICATION, not an independent proof of all preceding topology.

Because F_b is totally real cyclotomic containing h, a real embedding flips h (extend embedding of Q(h) to cyclotomic compositum and commute with conjugation). Thus if m∈K1(h)=F_b(i), physical K_lin=F_b, contradict δ44. More generally any root-of-unity m, or any m in any cyclotomic field, gives totally real K_lin and contradiction. We may assume for EVERY remaining finite candidate
    m outside all cyclotomic fields, in particular m∉K1(h).
                                                         (1.3)
Actual K_lin need not admit negative-h embedding (indeed cannot); nothing below assumes one. If an audit of δ44 changes that theorem, the new half-odd proof still holds conditionally under explicit (1.3), and the prior G30–32 deductions keep their original premises. This separates the δ44 dependency from new direct arithmetic.

### 1.2 Prior G30–32 and P7 central audit

Re-read R8 report and round-09 P3/P7; key checks:

* A6/J1 finite selected straight skeleton includes exterior edges, actual matches, finite subdivisions. A12 determinant-twisted flag endpoints; (1.3 of R7) extraction by all linear aligners valid. Single T side ±I moment 8[p]⊙[t]. Square opposite pair ±I gives −4[at]⊙[iat]; quarter-turn pair gives another identical contribution (v=−iu; rotation −i of half-edge iu and offset u sends to u,v). Any reflecting stabilizer negates v but determinant−1 restores product. With quarter-turn four preserving centroid factors, or eight total including reversing coset, moment −8[at]⊙[iat] or doubled. Three T rotations with ω in group, ±I: −24[t]⊙[it/h] by zero centroid sum; reflecting coset doubles by negating i and orientation twist. At 12|n both doubling factors equal in matched orbit, so over Sym²_K0(C/U) [a]²=h[1]², h nonsquare K0 ⇒ both cosets zero. Hence U=K0(a). Unmatched T ⇒1∈U, S product forces D∈U; A+C D=m, A≠0 by small-B negative-h embedding, M D−C h=A conj D gives conj D∈U since h∈K0. Then quadratic equation QD²+PD=h, Q≠0, U=K0(D) field, ordinary conjugation-stable. P7a: δ44 excludes m∈K0, thus K_lin=U∩R (quadratic degree over B) and all square chords and b have real/imag coordinates in K_lin. In matched case C≠0 and Re(A conj C)=0, norm equation |A|²+h|C|²=1 by coefficient comparison over B(a). Valid.
* G31 4|n,3∤n: (1.3) excludes m in K0(h), no T reflecting aligners. Three T direction orbits, one S orbit, two unmatched T sides give a T chord in U by inversion-pair cosets; choose that side horizontal ⇒1∈U. In matched case tensor over Q (not K0) factor or zero cosets gives z=t(a−λ)∈U, λ∈Q∪iQ incl0. U=K0+K0z, m=A+Cz with C≠0. Unit norm after division by C t gives h+2a Re w+|w|²=1/|C|², w=(A/C)conj t−λ∈K0(h). Compare a over B(h), Re w=0. For t=1, |w|²∈B; for t=ω^±1 real part forces Im(A/C)=0, Re(A/C)=−2 Reλ since h∉B, and Im w lies in B or hB because λ real or pure imaginary. Thus |w|²∈B, contradiction. No use of negative-h embedding of actual K_lin. P7b unmatched: U=K0+K0D, m=A+C D, A,C≠0, M D=P+QD; multiply by D ⇒ QD²+(P−hC)D−hA=0, conj D=(P+QD)/m∈K0(D), h in field. Degree4 over K0, degree2 over K0(h), real field K_lin by (1.3). U is NOT that field. Both actual slant T edges outside U since two independent T directions in U would give U=K0(h). Their exact endpoint flag matches must be half-turns, offsets in V, difference actual 2∈V; actual base line reversal half-turn offset imaginary part2y0 vs slant midpoint 2y0+h gives h∈Im V (not ih∈V). Normalized Z=q_D D=h−r_D+iy_D, c=|q_D|², M Z membership and h∉U gives m=A(1−2Z/c), norm |A|²(1+4r_D/c)=1, y_D²=(c+2r_D)h−(3+r_D²)>0. Checked algebra. Our new unified radical below is complementary and does not require this projection to normalize D.
* Actual flag transporter arguments in G31/G32 use exact A12 orbit equality, not the rationalized coset factor. Both A11 and A12 derived from finite selected straight material, no unproved closed-chain area identity.

G30–32 principal prefactors and P7 conclusions pass audit. The source proof of δ44 is not independently reconstructed here; no new Lean, prior external theorem revalidation or literature claim.

## 2. G34 — half-odd even orders: exact direction exclusions and physical field

Let n=2l>2 with l odd. Hence no preserving quarter-turn, but centered half-turn h2^(n/2)=-I actual. Work in physical T-side axes, with one positive T tangent 1; other positive tangents ω,ω². We assume (1.3) by δ44. In particular no reflecting H element sends any T line direction to any T line direction OR to a perpendicular T line direction: such a map ζ^k m C would give m=± i^j ζ^-k ω^r for some integers k,j,r, hence root of unity, contradiction. This includes stabilizing T direction. No issue of choosing mirror eigenaxes and incorrectly claiming ordinary conjugation stability.

### 2.1 Exact selected endpoint formulas with reflecting square stabilizers

For reference unoriented direction d, extract signed label [d',z+U] into
    Σ_{L∈H : L d'=d} det(L) e(Lz+U)
in integral group ring Z[C/U], zero for no aligner. This reindexes with determinant sign under linear actions, affine displacements vanish modulo U, and selected straight endpoint cancellations give equality T vs S. The group ring is a domain since C/U torsion-free and finite supports generate a finitely generated free abelian subgroup. No domain assertion for C/V. For second moment use additive map e(z+U) ↦ [z]⊙[z] in Sym²_k(C/U), k=Q or K0 as specified; it is NOT multiplication of quotient complex coordinates.

Square with unit positive tangent t, half-edge u=a t/2, offset v=−iu, centroid q0. Opposite pair under ±I contributes
    P (e(q0)+e(−q0)),\quad P=(e(u)−e(−u))(e(v)−e(−v)).
A reflecting stabilizer of this direction can be chosen to fix t by multiplying by -I. It negates v, fixes u, and determinant−1 reverses the sign change of P. If such stabilizer exists, add two more terms e(A q0)+e(−A q0) to positive centroid factor. If a reflection swaps perpendicular directions, there are ±A aligners of other pair instead: its half-edge iu and offset u align to εu,−εv; product gains minus, twist cancels, yielding same positive additional centroid terms. Stabilizing and swapping cannot coexist, as composing would give a preserving quarter-turn in H. No preserving rotation swaps perpendicular directions. Thus on ANY unmatched square orbit, whether stabilizing/swapping reflections exist or not, we get P times positive nonzero centroid factor zero, so P=0. This yields an ACTUAL square chord D∈U, |D|²=h (either 2u or 2v). No assumption i∈K0, no inference both chords in U or D∈V.

On a matched S orbit, there cannot be any stabilizing or swapping reflection: after H-aligning to a T direction, it would send that direction to itself or perpendicular, forbidden by (1.3) as above. Consequently S has two distinct direction orbits whenever one matches T, and matched opposite pair has only ±I aligners to itself, moment −4[at]⊙[iat]. This is from 16[u]⊙[v], with centroid independent because zeroth/first moments of P vanish. Evaluation of S after actual aligning group element is an invariant evaluation only; not changing original piece motions. Its aligned actual square chord belongs to U if original chord does, by H-invariance.

### 2.2 Anchor a horizontal T edge and find D∈U, in all orientation patterns

If 3∤n, no preserving rotation aligns distinct T directions either (ratios nontrivial cube roots up to sign), so T has three distinct singleton direction orbits. At most one matches S: if two match to same S orbit, T orbits identical; if two match to different perpendicular S directions, composing orthogonal aligners would send some T direction to perpendicular of another, forbidden for reflecting maps as above and for preserving rotations since fourth power would be nontrivial cube root (3∤n). Thus at least two T edges unmatched. Their endpoint extraction with ±I aligners only gives e(y)+e(−y)=e(x)+e(−x) for endpoints x,y, hence [y]=±[x]. Those two sides connect all three vertices; all three cosets in one inversion pair, at least two agree, actual T edge chord lies in U. Choose that T side horizontal in physical axes. Its length2 and rationality give 1∈U. Changing axes does not invalidate (1.3). There is at least one unmatched square orbit: if square has one orbit by swapping, it cannot match T; if square two orbits, at most one matches T. Apply unmatched square factor to get D∈U.

If 3|n, all T directions in one orbit by ω rotations, no reversing aligners of T directions. In reference horizontal t=1, align T midpoints r_j o−i/h, r_j=1,ω,ω² (o centroid), with both ±I. Second moment
    −24[1]⊙[i/h] = (−24i/h)[1]²
in Sym²_K0(C/U), since i/h=(ω−conj ω)/3 ∈K0. If T orbit unmatched to S, this forces 1∈U. S all unmatched, so D∈U by factor. If one S orbit matches T, no stabilizing or swapping reflection and two S orbits distinct, so other S orbit unmatched gives D∈U. Align matched S pair to t=1 by actual H element; D or its perpendicular is horizontal, so the aligned chord is ±a or ±ia and belongs to U. Hence matched S second moment −4[a]⊙[ia]=0 because at least one factor zero, and T moment forces 1∈U again. We have obtained a real horizontal anchor in all half-odd cases and D∈U, including matched cases before excluding them. This step did not assume the square has no reflecting stabilizers when unmatched.

### 2.3 Norm comparison eliminates every matched case

We have 1,D∈U, D∉K0 by norm² h∉B. Therefore U=K0+K0 D, and m=M(1)∈U. By (1.3), m=A+C D with A,C∈K0 and C≠0. Suppose any S orbit matches T. The above unmatched square factor gives actual square chord D∈U of either direction; H-transport aligning matched square tangent to t∈{1,ω,ω²} and changing sign if needed yields a chord D'=a t or ia t in U. Replace D by D', since norm still h and D'∉K0. Thus D=a t0 with t0 a root of unity (t or it); t0 need not belong to SMALL K0. Write m=A+C a t0 over K0. Norm unit:
    1=|A|²+h |C|²+2a Re(conj A C t0).                 (2.1)
All coefficients other than a lie in a real cyclotomic field containing h, hence a is outside it. Comparing 1 and a forces Re(conj A C t0)=0 and
    1=|A|²+h |C|².
Since |A|²,|C|²∈B, C≠0, h∉B, contradiction. This argument works even when actual K_lin already contains a, and for both 3|n and 3∤n. It does not assert that the actual physical field has negative-h embedding. Thus all half-odd even survivors have unmatched S/T.

In addition, no swapping reflection between square directions can occur even in the unmatched case. If ζ^k M sends D to ±iD, then iD∈U (apply inverse rotation, signs), so iD=P+Q D with P,Q∈K0. If P=0, i=Q impossible i∉K0; otherwise D=P/(i−Q)∈K1. But m=A+C D would lie in K1, contradiction (1.3). Therefore both square direction orbits distinct, no swapping. The same argument shows no perpendicular chord iD in U even without a swap. One square direction chord is in U, the other not. Reflecting stabilizer of either square direction may remain; cannot use G23 if it exists. This completes the direction exclusion and anchor part of G34.

### 2.4 Field degree and real physical field

Write again
    U=K0+K0D,\quad m=A+C D,\quad A,C∈K0.
C≠0; A≠0 since otherwise 1=|C|² h contradicts h∉B. From H-stability write M D=P+Q D, P,Q∈K0. Multiply by D:
    Q D²+(P−h C)D−h A=0.                            (2.2)
Nonzero polynomial over K0(h) degree≤2 (constant nonzero). Also conj D=(P+QD)/m ∈K0(D), since m=A+CD nonzero. Therefore K0(D) stable under ordinary conjugation and contains h=D conj D. Since D∉K1(h) (else m therein), [K0(D):K0(h)]=2. With h∉K0, degree4 over K0. U is only 2D K0-space, not the field.

Adjoin i, obtaining K1(D), stable under conjugation. It contains h; degree exactly2 over K1(h) by (2.2) and m∉K1(h). Moreover K1(h,m)=K1(D), since m=A+C D, C≠0. Real and imaginary parts of m belong to K1(D)∩R, since i in field and conjugation stable. Conversely K_lin(i)=K1(h,m) because K_lin contains real/imag rotation and mirror entries, h, and conj m=1/m. Hence
    K_lin=K1(D)∩R,\quad [K_lin:F_b]=2.               (2.3)
Here K1(h)=F_b(i); both K_lin and F_b real and their extensions by i degree2. This proof avoids any mistaken assertion K0(D) already contains i in the coprime3 case.

If 3|n, K1=K0(h)⊂K0(D), so K1 U=K1+K1D=K0(D) quadratic FIELD over K1. If 3∤n, h∉K1, so [K1(D):K1]=4; K1 U=K1+K1D only dimension2 over K1, not field (if field would contain h by conjugation via M or by being equal K1(D)). In latter case i∉K0(D): otherwise K1(D)=K0(D), impossible since degrees over K0 would be 8 and4. In both cases all actual square chord coordinates lie in K_lin, including the perpendicular chord iD because i in K_lin(i). All actual offsets b∈U⊂K_lin(i) likewise. Thus every half-odd even field-compatible candidate has actual linear field exactly quadratic over F_b and no matched direction orbit. No actual negative-h embedding used, only δ44 to get (1.3) initially.

## 3. G35 — unified finite mixed norm family and exact degree

Combine G34 with G30/P7a and G31/G32/P7b. For any remaining even finite mixed order n>2, in appropriate physical T-side axes:
    [K_lin:F_b]=2,\quad 1∈U,\quad m∉K1(h),\quad
    U=K0+K0 D=K0+K0 m,
where D is an actual square chord (nonzero, norm² h). Explanation:
- 12|n: G30 gives U a quadratic K0-field, actual D in U and m∈U; δ44 excludes m∈K0, K_lin=U∩R. In matched case U=K0(a), original S chord in U by H-invariance from aligned horizontal chord. In unmatched U=K0(D). F_b=B since h,i in K0.
- 4|n,3∤n: G31 all matched excluded, G32 field degree2 over K0(h) with real field K_lin. Actual D∈U and m∈U, both outside base K0(h) by degree proof. F_b=B(h).
- n≡2 mod4: G34 above, F_b=B1(h).
No finite order odd or n=1,2 remain by earlier theorems. Thus ALL finite mixed residual physical fields are exactly quadratic over the rotation-plus-h base. This improves δ45's even-degree necessary condition without bound; no claim that all those quadratic fields survive geometry.

Since 1,m independent over K0, U=K0+K0m. Write actual b=p+q m with p,q∈K0. M b=m conj b=conj q+conj p m, so b,Mb span U iff |p|²−|q|²≠0, required by (1.2). Conversely this determinant condition gives full small span for any unit m outside K0. It does not imply any actual dissection. Now write actual square chord
    D=d+e m,\quad d,e∈K0.
Both nonzero: if either zero then norm² D lies in B as norm of a K0 coefficient, h∉B except 12|n, and in that case a negative-h real embedding of the SMALL B also forbids such a norm. Define
    r=|d|²+|e|²∈B,\quad s=conj d e∈K0\{0}.
Then
    h=|D|²=r+2 Re(s m).
Set y=Im(s m)∈K_lin. The unit equation |m|²=1 gives the exact form
    m=((h−r)/2+i y)/s,
    y²=|s|²−(h−r)²/4
       =[2r h−3−(|d|²−|e|²)²]/4.                   (3.1)
Since y∈F_b would imply m∈K1(h), excluded, y∉F_b and nonzero. Thus physical radicand strictly positive. Conversely Re m,Im m in F_b(y), so K_lin=F_b(y), the exact quadratic extension. This derives a uniform explicit necessary radical with d,e in the SMALL cyclotomic K0, not just arbitrary coefficients in the actual larger field. It uses actual square chord in U, no assumption actual unit tangent in K_lin². Every actual offset and both perpendicular chords in K_lin(i), proved above even when U not i-linear.

Under any real embedding σ:F_b→R sending h to −h, the quantities |d|²,|e|² are sums of squares of their real and imaginary coordinates in F_b, so σ(r)>0 (nonzero). The transformed radicand is
    [−2σ(r)h−3−(σ(|d|²)−σ(|e|²))²]/4<0.
Therefore all such embeddings blocked, as required by δ44. This directly explains the compatible-field case: it is not a contradiction. All physical fields have this signature restriction, no need to assume negative-h embedding in the actual field. Formula (3.1) is also algebraically reversible for norm and small span alone: given d,e nonzero in K0 and real y with (3.1), |m|=1 and |d+e m|²=h; if m outside the base and p,q determinant nonzero, get M-stable U and exact (1.2). This is not sufficient for exterior flags, directions, fractional matching or actual Jordan geometry.

### 3.1 Matched multiples12

Here U=K0(a), m=A+C a with A,C∈K0, C≠0 by δ44. Compare real a coefficient and constant over B(a):
    Re(A conj C)=0,\quad |A|²+h |C|²=1.
A≠0 because |C|² h=1 would contradict negative-h real embedding of SMALL B. Thus A/C=i r0 with r0∈B nonzero (i∈K0), and
    m=C(a+i r0),\quad |C|²(h+r0²)=1.               (3.2)
For every σ:B→R with σ(h)=−h, σ(|C|²)>0, hence σ(r0)²>h. This is a concrete norm inequality on all such conjugates. Actual b parameterization p+q m as above and G15 remain necessary. No full matched-multiple12 contradiction derived here; exact support constraints in §4.3.

## 4. G36 — actual affine flag integer anchors

The field results do not replace actual G and V by U. We now extract exact V constraints, independent of its closure. Center h2 as before, so centered -I actual. Every group map with linear ±I has offset in V (compose with centered -I if needed). Use A12 actual point-on-line flags with determinant twist. On T directions no reversing aligner by (1.3); hence actual flags in these orbits have no reversing stabilizer, and all transports between eligible T flags preserving (det+1). Exact A11 oriented line orbit counts of T vanish separately from S because 2/a irrational; exact A12 compares endpoints of T and S (unweighted), so can separate unmatched T directions.

### 4.1 If 3∤n, all remaining even n

By G31/G34 no shared T/S direction orbit. Three separate T orbits, no T reflecting aligner. We already chose horizontal T chord in U. Exactly one T edge vector lies in U: if another, ω or ω² belongs U, hence U=K0+K0ω=K0(ω) (ω∉K0, [K0(ω):K0]=2 by cyclotomic degrees), which is cyclotomic, contradict m∈U and (1.3). Thus both slant edges outside U hence outside V. A12 endpoint equality on each unmatched singleton T orbit forces actual preserving transporter between its own end and start flags, linear ±I; translation impossible for slants, so actual half-turn about each slant midpoint. Write vertices A=x−1+iy0, Bv=x+1+iy0, C0=x+i(y0+h). Then A+C0 and Bv+C0 belong V. Difference gives
    2∈V.
Exact A11 horizontal base outward line in same actual oriented affine line orbit as its negative (only T side in orbit). Linear map sending normal to its negative must be -I since reflection excluded; actual offset v∈V with Im v=2y0. Comparing with Im(A+C0)=2y0+h yields
    h∈Im V.                                        (4.1)
The proof extends G32's exact anchors to half-odd even n with 3∤n; no need i∈K0, h∈Im V does not mean ih∈V. No inference 2 or h unit in R or closure.

### 4.2 If 3|n and T orbit unmatched: universal actual 12 anchor

This includes all remaining half-odd even n divisible3 by G34, and unmatched multiples12. The three positive T tangents align to 1 by rotations r_j∈{1,ω,ω²} (these are actual powers of centered h2). Centroid o, aligned midpoints r_j o−i/h. Write terminal and start endpoints:
    Y_j=r_j o−i/h+1,\quad X_j=r_j o−i/h−1.
The supporting lines are horizontal in these aligned evaluations. A12 for the single unmatched T orbit gives equality of 3 end-flag and 3 start-flag multisets in ACTUAL flag orbit space, with no sign since no reflecting aligner. Thus there is a permutation π of the three indices and signs ε_j∈{+1,−1} such that
    Y_j−ε_j X_{π(j)}∈V
for all j: actual transporter between horizontal flags has linear ±I and offset in V. In particular
    d_j o+k_j∈V,\quad
    d_j=r_j−ε_j r_{π(j)},\quad
    k_j=(1+ε_j)+(ε_j−1)i/h.                        (4.2)
We need only necessary position equations, not assume position equality suffices for flag equality. No dividing in V. d_j∈R3=Z[ω]⊂R; V is R3-module because h2 rotations. For each zero d_j obtain k_j∈V. For any pair j,k eliminate centroid:
    w_{jk}=d_k k_j−d_j k_k∈V.                      (4.3)
We calculate the horizontal integer anchor forced by these actual vectors across every possible π,ε (48 patterns, a superset of realizable patterns).

Use pair representation (u,v) of u+v ω. Multiplication (u,v)(x,y)=(ux−vy,uy+vx−vy), from ω²=−1−ω. To use pure integer arithmetic, let L0 be the R3-module generated by actual k_j for d_j=0 and actual w_jk. By definition L0⊂V. Compute L=3L0 in the integer lattice R3: multiply (4.2) constants by ih=1+2ω to get v_j=(2,4) for ε=+, (2,0) for ε=−. The eliminated scaled values v_j when d_j=0 or d_k v_j−d_j v_k equal ih times actual L0 generators. Multiplying each by −ih=(-1,-2) gives EXACTLY 3 times actual generators, because (ih)^2=−3. These steps merely compute the lattice 3L0; we do not assert division by ih or 3 in V. L generated over Z by columns 3w and ω 3w for the original actual w generators.

For rank-two integer lattice of columns (u,v), index I in Z² equals gcd of all 2×2 determinants (Smith normal form or elementary integer column operations). Projection onto v-coordinate has image g Z, where g=gcd of v coordinates. The intersection with horizontal axis is ℓ Z, since index is ℓ g (basis one horizontal generator, one with second coordinate g). Thus horizontal real values in L0=(1/3)L are exactly (I/(3g)) Z. The actual subgroup V contains that lattice, so the calculated horizontal step belongs to V.

Exact computation: executed the following JavaScript integer enumeration in this round. All integers are small (coefficients of powers of ω, no floating transcendental evaluation). It is also reproducible in Node without dependencies.

    const R=[[1,0],[0,1],[-1,-1]];
    const mul=(a,b)=>[
      a[0]*b[0]-a[1]*b[1],
      a[0]*b[1]+a[1]*b[0]-a[1]*b[1]
    ];
    const sub=(a,b)=>a.map((x,i)=>x-b[i]);
    const sc=(a,k)=>a.map(x=>k*x);
    const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
    const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
    const lcm=(a,b)=>a/gcd(a,b)*b;
    let hist={},L=1;
    for(const p of [
      [0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]
    ]) for(let mask=0;mask<8;mask++){
      const e=R.map((_,j)=>(mask>>j&1)?-1:1);
      const d=e.map((s,j)=>sub(R[j],sc(R[p[j]],s)));
      const v=e.map(s=>s===1?[2,4]:[2,0]);
      const w=[];
      for(let j=0;j<3;j++){
        if(d[j].every(x=>x===0)) w.push(v[j]);
        for(let k=j+1;k<3;k++)
          w.push(sub(mul(d[k],v[j]),mul(d[j],v[k])));
      }
      const cols=w.map(x=>mul([-1,-2],x))
                  .flatMap(x=>[x,mul(R[1],x)]);
      let g=0,I=0;
      for(let j=0;j<cols.length;j++){
        g=gcd(g,cols[j][1]);
        for(let k=j+1;k<cols.length;k++)
          I=gcd(I,det(cols[j],cols[k]));
      }
      if(!g||!I) throw Error("rank");
      const step=I/g/3;
      hist[step]=(hist[step]||0)+1;
      L=lcm(L,step);
    }
    console.log(JSON.stringify({hist,L}));

Actual output:
    {"hist":{"2":36,"4":1,"6":11},"L":12}

Every one of 48 patterns yields full rank; real positive generator either 2,4,6. Universal multiple 12 is in L0⊂V for any of them:
    12∈V.                                          (4.4)
This is an actual arithmetic anchor in physical side-2 coordinates, not a rational-span statement. 12 is the lcm for these computed submodule steps; no claim it is the sharp universal anchor of the entire V or of actual solutions. All patterns covered; no assumption each realized.

Also A11 yields actual projection:
    2h∈Im V.                                       (4.5)
Proof: align all three outward T normals to reference −i by centered rotations r_j. Their scalar offsets c_j sum h because normals sum zero and inradius1/h. Negative labels can align by additional centered half-turn, retaining scalar offsets −c_j. All eligible labels now oriented normal −i, actual transporters fixing that normal must have linear I (no reflection along T direction). Thus equality of actual orbit counts separately for T implies equality of multisets of c_j and −c_j modulo Im V (scalar projection sign irrelevant). Sum gives 2h∈Im V, not necessarily h∈Im V. This use of A11 is independent of A12 unmatched requirement and also works in matched T orbit case below. This completes actual G36 anchors.

### 4.3 Matched multiples12: exact support projection conditions

T orbit matched to S possible only 12|n among remaining finite cases. Here m outside cyclotomic by δ44; no reflecting T-to-T aligner. A11 still separates T and S weighted sums by irrational length ratio, so (4.5) holds for T even when matched. Evaluate S by actual group element aligning one direction to horizontal T tangent. Then all S normals align to −i by powers of actual centered quarter-turn, no reversing stabilizer of reference direction. Four outward offsets sum 2a (opposite pairs a), negative labels align via centered half-turn retaining their negatives. Equality of actual counts for S modulo Im V gives 4a∈Im V. This works even if original S orbit matches T through reversing element, since actual group action on entire positive boundary preserves the A11 orbit expression, and aligned evaluation has all square normals in rotation subgroup. Thus
    2h,4a∈Im V                                    (4.6)
in matched 12|n case. This is two genuine independent algebraic projections, h∈B, a∉B. It does NOT give actual 2 or12 in V: A12 compares T to S in shared orbit, cannot isolate the T endpoint multiset as in §4.2. No inference integer offset formula there without an actual real-vector anchor. The distinction is essential.

## 5. G36 continued — exact R-module offset parameterization

For all remaining even finite candidates U=K0+K0m, m∉K0, b,Mb are K0-independent by (1.2). Rewrite G15 actual V:
    M(cζ b)=conj(cζ) M b, \quad conj(cζ)=−ζ cζ.
Because −ζ is R-unit,
    V=R cζ b+R cζ M b+R(b+M b)
     ={r1 b+s1 M b: r1,s1∈R,\ r1−s1∈cζ R}.        (5.1)
Proof: coordinates (r1,s1) in generators (cζ,0),(0,cζ),(1,1) exactly congruent pair mod cζ R. The coordinates are UNIQUE since b,Mb K0-independent. This expression retains the actual integer ideal condition, not replacing R by K0. R/cζ R is trivial or F_p according to Φ_n(1): R=Z[X]/(Φ_n), cζ associated to 1−ζ, quotient is Z/(Φ_n(1)). For n>1, Φ_n(1)=p if n prime power p^k, 1 otherwise. Elementary proof from product (X^n−1)/(X−1)=∏_{d|n,d>1} Φ_d(X), evaluate at1, induct on n; prime power factor p, for multiple distinct primes the proper prime-power divisors already multiply to n, remaining factors positive integers, so current factor1. For even n>2, non-unit case only n=2^k and p=2. Thus congruence automatic for order6,10,12,14,18,...; parity condition for order4,8,16,... .

Whenever actual ell∈V for nonzero real ell∈Q (above ell=2 for 3∤n or ell=12 for 3|n unmatched), by (5.1) write
    ell=r1 b+s1 M b,\quad r1,s1∈R,\quad r1−s1∈cζ R.
Apply M (semilinear over conjugation of K0) to obtain
    ell m=conj(s1)b+conj(r1) M b.
Left pair ell,ell m K0-independent; therefore coefficient matrix determinant
    Δ1=|r1|²−|s1|²∈B,\quad Δ1≠0.
Solve:
    b=ell (conj(r1)−s1 m)/Δ1,\qquad
    M b=ell (r1 m−conj(s1))/Δ1.                    (5.2)
Conversely given unit m∉K0, integer pair r1,s1 satisfying congruence and Δ1≠0, define b by (5.2). It and M b independent over K0 (invertible linear transformation of 1,m). Formula (5.1) then valid and r1 b+s1 M b=ell, so actual ell∈V. Thus (5.2) with congruence is an EXACT parameterization for the particular real-vector anchor in the two-dimensional small span class, not a sufficiency theorem for line/flag/geometry. In particular it substantially reduces the arbitrary K0 coefficient pair p,q from earlier G32 to actual cyclotomic integer pair. No denominator uniform bound asserted. Additional exact h or2h projection condition from §4 still needed, all geometry/Hall constraints still needed. For n4, R=Z[i], r1,s1 Gaussian integers with r1≡s1 modulo 1−i, Δ1 nonzero integer, ell=2. For n6, R=Z[ω], no congruence restriction, Δ1 nonzero integer, ell=12. Both can be used directly with finite Hall or support tests; infinitely many pairs remain. For matched n12 we have only projection constraints, not (5.2) with these ell values.

For half-odd even n, G34 excludes swapping reflection and there are two distinct square orbits, both unmatched. If NO reflecting stabilizer of individual square directions, the hypotheses of G23 hold; apply exact A11/A12 half-turn multiset:
    2D,Z2∈V,\quad |D|²=h,\quad Im(conj(2D) Z2)=4h.
The D direction in U is unique since iD∉U, so this anchor must be the same edge direction (up to sign) found above. Actual square stabilizing reflections may still occur; do not invoke G23 in that case or for quarter-turn merged orbit. No assertion 2D or Z2 themselves generate V. Formula (5.1) allows their exact coordinate membership to be checked in the same r1,s1 integer parameterization.

## 6. Scope, verification, and next targets

New half-odd theorem G34 closes ALL matched poses for remaining n≡2 mod4 even>2, reduces all unmatched half-odd fields to exact quadratic real extension of F_b and excludes swapping reflection. Together with G30–32 and δ44 the degree condition now holds for EVERY finite mixed survivor, with explicit radical G35 and actual integer anchors G36 (matched multiples12 only projected anchor). No complete finite-order impossibility: the remaining compatible fields satisfy the necessary sum-of-squares condition and may require new algebra or geometry. No claim that explicit radical or offset formula suffices for fractional matching or actual geometry. No infinite preserving/mixed extension this round; prioritized finite compatible half-odd and actual module route in assignment. No numerical Hall or semialgebraic global feasibility search. P6 universal fractional approximation not used, its independent audit left to β; no re-proving eliminated negative-h family. G33 audit covers applications and prior algebra, not δ42–43 independent topological reconstruction.

Proof dependencies: I1/I2/I4, G15 actual module, A6/J1 finite selected straight skeleton, A11/A12 exact line/flag invariants, G23 only for specified no-reflecting-stabilizer subcase. G30–32 and P7 as audited above; δ44 integrated theorem used to enforce (1.3), with its L6/δ29–30/δ36/δ42–43 topology dependencies. New direction, tensor, norm and exact integer arguments need no regularity of pieces, no external polygonalization of selected skeleton, no use of now-eliminated anisotropic residual for compatible fields. Prior external polygon impossibility dependency only as in I6/J3 where needed for previous structural route; no new external theorem verification. The new direct theorem G34 also holds under explicit (1.3) without invoking δ44. Standard algebra: cyclotomic degree and norm, conjugation and quadratic extensions, finite-support group ring domain, symmetric algebra factorization, integer lattice index gcd-minors formula (or Smith normal form). No new external literature or novelty claim, no Lean proof/build. Exact 48-case integer enumeration actually executed, output/code above, not independent rerun by another reviewer. No other math branch/parent/CI or previous report changes.

Audit next: (i) check half-odd T anchor for 3|n matched case when D chosen perpendicular, i/h scalar in K0; (ii) compare 1,a terms in (2.1) over cyclotomic real field even when t0 not in K0; (iii) no-swap argument and K0(D) vs K1(D) field degree; (iv) unified radical with d,e nonzero all n including12|n, signs under negative-h BASE embedding; (v) actual multiset signs in (4.2), integer enumeration 3L0 scaling without illicit division, A11 projection2h and4a; (vi) actual ideal congruence and determinant formula (5.1)–(5.2). Use integer parameters to tighten β fixed order4/6 Hall and actual corner support, and attempt matched 12|n additional A12 arithmetic across unequal side counts. Need new argument beyond compatible-field condition, particularly in infinite algebraic classes.

Pinned inputs:
- round-09 synthesis at header, P3/P7 and δ44–45 review/assignment.
- prior γ round-08.md header G30–32; earlier reports G13/G15/G17–23/G26–28 at pins therein.
- δ R8 actual §4–5 https://github.com/tara-sooo/math/blob/f2bb9b9a874a78986e003cadf5f7901525669499/research/dudeney-curved/delta/round-08.md read and theorem scope checked.
- α A6/J1 at fa3ce3d20ca814aeb50e56e6ca07367517962866, A11/A12 at b732a93a2c5c99fd81260b203d30b4c165ff746c, prior exact reads/integrated K1; L6 structural finite material.
