# γ round 07 — close the even n≡2 (mod 4) negative-embedding family by matched-orbit tensors

2026-12-04 JST. Ordinary mathematical proofs, pending independent integration audit, no Lean formalization. The unrestricted three-piece problem remains open.

Plan: https://github.com/tara-sooo/math/blob/7a2b9f8a9571174389151935ed5e272ae67f7795/research/dudeney-curved/round-07-synthesis.md (§§4–6,8–9).
Previous γ: https://github.com/tara-sooo/math/blob/30577cdc303d1c82a3ba872a2709fe9dabff5d0f/research/dudeney-curved/gamma/round-06.md (blob 02d11f390ae3cb38217ca27a651c6c3782caa49f; current branch read matches).
Continue existing branch research/dudeney-curved-gamma, only own round-07.md.

## Main results

G25 — independent audit of N6a/b passes at paper level. The new full odd-order and aligned n≡2 mod4 exclusions genuinely follow from the earlier small-field square direction exclusions and δ30 free-normal deformation on L6 finite material data. No conflation of an exterior orbit countermodel with actual material data. Review the normal holonomy criterion and why setting the homogeneous core to zero after the injectivity argument is legitimate.

G26 — complete elimination of G22's residual diagonal matched class (mixed n≡2 mod4, gcd(n,3)=1). The two matched singleton triangle direction orbits each give a quadratic tensor identity over Q on C/U, where U is the actual rational translation span. Factoring rank-one tensors forces relations between a triangle tangent and one of two perpendicular square vectors. Comparing the two relations in the small cyclotomic field's real/imaginary decomposition gives a contradiction. Thus ALL such orders with G13's negative-h real embedding are impossible, including all rational-angle mirror directions, not just aligned ones. No δ30 or forced-ray dependency in this result.

G27 — close the entire n≡2 mod4 mixed family with negative-h embedding, INCLUDING n divisible by three (order6 etc.). For divisible-three orders, N6's free-normal theorem excludes unmatched square directions with no reversing aligner. In the remaining matched cases: a non-swapped square yields a chord in U, forces the T tangent K-projective and then the square small-field support moments contradict rank two. A swapped matched square (diagonal) yields a single tensor equation over the SMALL COMPLEX field K, using the three triangle rotations in H. Two independent a-coefficients in the rational span and conjugation then contradict i∉K. Thus every finite mixed n=2m>2 with m odd and a negative-h real embedding of G13's enlarged real field is excluded. In particular:
- ALL mixed finite n≡2 mod4 with rational-angle mirror axis relative to T, all offsets, square poses;
- ALL mixed finite n≡2 mod4 with transcendental mirror multiplier (G14);
- any other algebraic mirror multiplier in the same field-embedding class.
This includes the complete rational-axis order6,18,30,... classes, including unaligned mirrors. Not a complete order6 theorem for fields without such embedding. G27 uses N6/δ30 for one subcase, with the prior material-decomposition dependency; the matched cases are direct finite straight invariants.

G28 — new partial extension to quarter-turn-containing groups, n divisible by 4 and coprime to 3. Under G13's negative-h embedding, if no reflection maps any triangle direction to a triangle direction, then a triangle chord lies in U and its direction in mirror axes is K-projective. In physical axes with that triangle side horizontal, the actual mirror multiplier belongs to the small cyclotomic field K=Q(ζ), and the enlarged field is cyclotomic or contained in a finite algebraic extension thereof given by its square roots. In particular ALL transcendental mirror multipliers at such n are excluded. ALL rational-angle mirror orientations not parallel/perpendicular to a triangle side (of any linear reflection in H) are excluded. Thus for n=4,8,16,20,... rational-angle mirror class with gcd(n,3)=1, only the aligned case survives this theorem. The aligned case is not closed. A general quarter-turn square endpoint factor, with correct reflecting stabilizer signs, is also obtained: an unmatched square orbit forces an actual square chord in U even when all four sides and reflecting aligners occur. No assertion that the chord belongs to the integer group V.

## 1. Baseline and notation

T equilateral side2, S square side a=3^(1/4), h=a²=√3. Three compact closed Jordan disks, exact union and pairwise disjoint interiors in both placements, arbitrary rigid motions including reflections. I1 half-weights give equal area also for positive-area boundaries; I2 distinct corner owners. Normalize h1=id, h2 preserving, h3 reversing for mixed case. Center the nonidentity rotation h2 at zero. Common-center cases excluded by I4. G actual affine group, H linear image, V actual translations, U=span_Q V, N=closure V. Do not confuse these.

In mirror eigenaxes h2(z)=ζ z, h3(z)=conj(z)+b, b≠0; or choose axes with C=conjugation in H and write h3(z)=ζ^j conj(z)+b. This coordinate change does not replace actual relative piece motions. For finite rotation order n, H=<ζ,C> in mirror axes and preserving subgroup μ_n. From G15 actual module formula, with R=Z[ζ], cζ=1−ζ^-1,
    V=R cζ b+R M(cζ b)+R(b+M b)
where M is the actual reversing linear part. In eigenaxes M=C. Since Q[ζ]=K=Q(ζ), nonzero cζ invertible over K, the rational span is
    U=K b+K conj(b)                                   (1.1)
in eigenaxes (and in any axes where M=m0 C with m0∈K). It is a conjugation-stable K-vector space of dimension ≤2. Write B=K∩R, β=Im ζ (nonzero for n>2). Then K=B+iβ B, U=X+iβ X for X=U∩R, dim_B X≤2, by separating real part and scaled imaginary part. When i∈K, equivalently K=B+iB, U=X+iX.

In physical triangle-side axes use G13's enlarged L=Q(ξ24,√ζ,√m0), where m0 is actual reversing multiplier in THOSE axes, F=L∩R. Unit square roots; signs immaterial. The rotation into mirror eigenaxes uses s=√m0∈L, so all T unit directions in those axes belong to L and W=span_L V is multiplied by a nonzero L scalar, hence unchanged as a subspace. L stable under conjugation and contains i,ω,h,β, with ω=exp(2πi/3). Unless otherwise specified assume that F has a real embedding sending h to -h. G13 then forces
    dim_L W=2, 1∈W, W contains a square chord, a∉L,
    U⊄L, U⊄aL.                                      (1.2)
Indeed W=L(D) quadratic, where |D|²=h, and a real in L would make h a square in F. We use dimension two over L also to exclude ANY containment U⊂λ L with λ≠0, not only λ=1 or a. This is legitimate in mirror axes and after multiplication of coordinates by an L-unit. We never assert U itself is an L-vector space.

All our direct invariants come from A6/J1 finite selected straight skeleton. It contains all exterior intervals and actual matching straight subintervals in both placements; common finite subdivision yields opposite physical normal/traversal cancellation. No integration on wild boundary or claim that a selected chain per piece closes. In the actual flag version A12 uses det-twisted labels, a reversing stabilizer kills its orbit. In the small quotient C/U we can extract direction-resolved endpoint sums as follows.

For unoriented reference direction d, send each endpoint label [d',z+U] to
    sum_{A∈H : A d'=d} det(A) e(Az+U),               (1.3)
in the group ring Z[C/U], zero outside orbit. At most four aligners (≤2 for each determinant sign). This is determinant-equivariant by reindexing, and affine displacements vanish modulo U, which is H-invariant. With positive intrinsic/physical boundary orientation correction, (1.3) gives equal T and S sums. The group ring is a domain: finite supports lie in a finitely generated torsion-free abelian subgroup, which is free abelian and has Laurent polynomial group ring. No analogous assertion for C/V (possibly torsion).

A11/J7/G13 also give support first moment in the SMALL U quotient:
    sum of outward offsets of sides in any
    unoriented direction orbit of either polygon ∈ n0·U
for unit normal n0 in that orbit. Derivation: extract oriented support offset labels modulo n0·U in O and -O; offset spaces coincide for H-related normals and for their negatives. By irrational 2/a ratio T,S integer count expressions vanish separately. Apply first moment; negative label at -c contributes +c, and if orbit self-negative count twice, divide in rational span. In particular every square normal satisfies
    a∈n0·U.                                          (1.4)
No such division in actual V. For axes n0=1,i, scalar spaces are X,βX when using K=B+iβB; when i∈K both equal X.

## 2. G25 — N6a/b independent audit

Read actual δ R6 §3.1 and §4 at commit 4485be0cce72809fe21b26959390790c2e76bff5:
https://github.com/tara-sooo/math/blob/4485be0cce72809fe21b26959390790c2e76bff5/research/dudeney-curved/delta/round-06.md .
Read prior own R5 §§3–6 (G18/19) and R6 §6 application (G23) at pinned reports; these give both unmatched square direction orbits and no reflecting aligner between either pair of square directions for odd multiples3, and aligned n≡2 mod4 divisible3. Their odd/even unmatched-square extraction signs were independently checked in R6; key point reflection swapping the perpendicular pair exchanges factors with one minus, determinant -1 reinforces rather than cancels. For odd order no preserving half-turn, for even order ± aligners present. If a square direction in K or iK, support a and a/β in X independent over B (i∉K implies β∉B), so U⊂aL contradicts G13. Reflection-preserved direction has t²∈±μ_n, t∈K or iK in these orders. For swapping reflection t²∈±i μ_n; no match to T in aligned axes (T tangents in K(ω) not containing i); unmatched factor yields a square chord in U, rotating to ±45° gives independent components a/√2,a/(√2β) in X, again contradiction. For 3|n aligned T directions all in K, so no square match. This confirms the directional hypotheses of N6, not merely the field/actual norm and determinant anchors.

Direction bridge for δ30: set Hhat=<H,J>, J quarter-turn. For any A orthogonal, A J=det(A) J A, so Hhat={J^k A:k mod4,A∈H}. If neither S line direction is H-matched to any T line direction, no square unit normal is in the Hhat orbit of a T normal. A reflection J^k A in Hhat fixing the square unit normal q would have det A=-1 and A q=J^-k q, hence A aligns square directions, impossible by the second hypothesis. Normal vs tangent changes nothing on unoriented directions because perpendicularity commutes with H. The finite directed normal graph of δ30 uses ±A_j^-1 A_i, powers of J, all in Hhat. If its square component anchored to T, propagation puts q in such orbit; if unanchored but allowable q-space dimension1, nonidentity holonomy fixes actual q and is a reflection (only nonidentity O(2) with fixed nonzero vector). Therefore absent both direction conditions the component is free2D. This is a sufficient test, not an equivalence to all possible free graph structures.

Audit of central free-q argument with finite core quadratic Q and K_lin=Q(h,entries A2,A3) in physical T axes (real). In δ29 material system the noncore square-bearing scalar components cannot contain T terminals if square direction unanchored; rescale their scalar lengths by 1/a and normals by a so outer sizes b_T=2,s_S=1,q=a q_actual, actual increments and core vector x* unchanged. Actual Q(x*)=0. At fixed actual scalar lengths and other normals and x*, closure defect ν3+D(x*) is affine linear in q. If its linear part M had a nonzero kernel direction, vary q along that line while preserving ALL scalar/normal equations and zero closure. δ29 area identity would force h=||q+t z||²+Q(x*) for every real t, impossible. Thus M invertible. Now rational length solutions near the rescaled actual ones exist by rational linear equations with rational specified sizes; choose keeping M invertible. Set other free noncore normals and independent homogeneous core x to zero, keep T-anchored normals K_lin-valued, solve q in K_lin². This use of x=0 AFTER proving invertibility is valid; it does not assert Q identically zero. Area identity gives h=q·q. It is crucial that δ29 allows signed virtual chains, not actual embedded deformations. No application of polygon theorem to these paths.

For odd finite order, J6/G12 implies C in H after choosing T-side axes; A2,A3 multipliers roots of unity. For aligned even n≡2 mod4 the same, since -I converts perpendicular to parallel. K_lin lies in real cyclotomic field containing h, so has real embedding h→-h by extending the nontrivial embedding of Q(h) to cyclotomic field and commuting with conjugation. Hence sum of two squares impossible. N6a (all odd finite n>1) and N6b (all aligned n≡2 mod4 n>2) pass audit; n=1,2 prior cases. This is an audit of central direction and free-q proof, not a new independent exhaustive audit of all L6 and δ29 material construction details. We use δ29–30 as integrated results with L6 finite material data. The prior external polygon theorem enters only where earlier J3 forces nonempty infinite core; structural finite decomposition covers finite residual case too. No new Lean build or external theorem verification. G24 is still an exact countermodel to the WEAKER A11/A12 and field/module conditions, not to N6, since it does not realize the finite material system.

More generally, if F of (1.2) has negative-h embedding, then K_lin in physical T axes is a subfield of F: entries are real/imag of ζ and m0 and h, all in F. Thus whenever N6's two direction conditions hold, δ30 gives contradiction without requiring a rational mirror angle. We will use this general version in §5.

## 3. Quadratic endpoint extraction: two elementary formulas

Notation: [z] denotes z+U in the additive quotient E=C/U, a Q-vector space and also K-vector space when appropriate. For any base field k=Q or K, use the additive linear map from Z[E] to Sym²_k(E) defined on group-ring basis e(z) by
    e(z) ↦ [z]⊙[z].
This is an additive map, NOT a ring homomorphism, and no undefined multiplication of actual representative complex coordinates modulo U is used. We will compare the second homogeneous moment of expressions from (1.3). Write products of vectors in Sym² as ⊙.

(a) Single triangle side with positive unit tangent t, endpoints p−t,p+t (length2), midpoint p. If its only aligning elements to its own unoriented direction are ±I, its extracted group-ring expression is
    e(p+t)−e(p−t)+e(−p−t)−e(−p+t).
Second moment equals 8[p]⊙[t], by expanding bilinearly. If more triangle sides in orbit, sum after aligning each by actual element with determinant twist; in our use all triangle aligners preserving in the relevant orbit.

(b) Square opposite pair in direction t, half-edge u=(a/2)t, centroid q, offset v=−iu (CCW positive tangent t). The two sides t,-t under I give
    P e(q), P=(e(u)−e(−u))(e(v)−e(−v)).
Half-turn adds P e(-q). If no other S direction in orbit, total
    P(e(q)+e(−q)).
Second moment is 16[u]⊙[v]=−4[a t]⊙[i a t].
For verification, the zeroth and first moments of P vanish, and second moment 8[u]⊙[v]; each extra centroid factor e(c) shifts arguments, which leaves this second moment unchanged because lower moments zero. This proof works over Q even if i,a not in scalar field. If a reflection aligns the perpendicular direction to t, its pair uses u'=iu, v'=u, and A u'=εu, A v'=−εv. Product of differences changes sign and det -1 restores it. With both ±A, centroid sum has four positive terms; second moment is 32[u]⊙[v]=−8[a t]⊙[i a t]. No assuming all aligners preserving when they are not.

When square direction matched to reference t up to an H map, we may compute (b) on the image of S under an actual group element with that linear map: (1.3) extracted endpoint expression of whole polygon is invariant under G after positive-orientation correction, exactly as for each piece. This is just an invariant evaluation, NOT changing original piece motions/poses to claim another actual solution. If the pair matches by reflection, its positive orientation is corrected by determinant; the formula on the image S is the stated one. Its centroid can be arbitrary and disappears from moment. This handles signs and possible different aligning maps for the two orbits.

Elementary tensor factor lemma: in Sym_k(E), if p⊙t=c v⊙w with c∈k nonzero and all four vectors nonzero, t is proportional over k to either v or w. If p⊙t is a nonzero scalar multiple of t⊙t, both v,w proportional to t. Proof restrict to finite-dimensional span of displayed vectors, extend a basis (inclusion of symmetric algebras injective); Sym is polynomial ring over k and nonzero degree-one forms irreducible. Unique factorization gives result. This uses no positivity of tensor form; in particular works over complex field K. Proportionality over Q is stronger than over K for the two-orbit argument in §4.

## 4. G26 — eliminate the G22 diagonal matched pattern, n≡2 mod4 coprime3

Write n=2m, m odd, 3∤m, n>2. K=Q(ζ)=Q(ζ_m), B=K∩R, β=Im ζ≠0, i∉K, β∉B, β²∈B. h∉B(β) because B(β)⊂Q(ζ,i), conductor 4m coprime3; h∈Q(ζ,i) would imply ω=(-1+ih)/2 there, contradict cyclotomic compositum degree. In particular 1,h are independent over B(β), and 1,1/β independent over B.

G22 in prior R6 reduces under (1.2) to three distinct T direction orbits O0,O1,O2, none with reversing stabilizer, O0 invariant under perpendicularity, O1,O2 exchanged by perpendicularity. Only O1,O2 matched to S, one opposite pair each. No T or S chord in U. The O0 tangent t0 has t0²∈i μ_n, so by common coordinate rotation by element of μ_n, choose
    t0=(1+ε i)/√2, ε∈{+1,-1}.
Reason square roots of μ_n are μ_n or i μ_n, since n=2m with m odd; signs in μ_n. Such rotation preserves K,U and the linear group form, conjugation remains an element of H. Actual h3 may have multiplier in μ_n rather than 1, harmless for (1.1). Triangle positive tangents t0,t1=t0 ω,t2=t0 ω², with
    t1=c+i d,
    c=(-1-ε h)/(2√2), d=(h-ε)/(2√2),
    t2=ε(d+i c).                                    (4.1)
c,d nonzero and their coefficient matrix in 1,h (after common 1/(2√2)) invertible over Q. All in L. The quantities c,d,d/β are B-linearly independent. To prove, first c,d independent over B(β) by h∉B(β). A B-relation λc+μd+ν d/β=0 then forces λ=0, μ+ν/β=0, so μ=ν=0. In particular c,d/β independent. Also c2=εd,d2=εc give independence of c2,d2/β by same argument.

For each j=1,2, use extraction (1.3) on O_j at Rt_j. There is one T side with ±I aligners and exactly one square opposite pair after alignment by group element, with ±I aligners, no reflections stabilizing d or aligning the other S pair (distinct square orbits). Formulas §3(a),(b) yield, in Sym²_Q(E),
    8[p_j]⊙[t_j]=−4[a t_j]⊙[i a t_j].               (4.2)
All [t_j], [a t_j], [i a t_j] nonzero by G22 (T/S chords outside U; aligned square chord and perpendicular edge are also actual H-transports of S edges, U invariant). Thus [p_j] nonzero too, and factor lemma gives either
    t_j−r a t_j∈U   or   t_j−r i a t_j∈U
for some nonzero rational r (may depend on j). Rational, not arbitrary real or complex; this is why we used Sym over Q.

First alternative impossible for either j. Its real and scaled imaginary components in X are
    (1−r a)c_j, (1−r a)d_j/β.
The nonzero real factor 1−r a times independent B-pair spans X (dim≤2), so U⊂(1−r a)L. Then W has L-dimension at most1, contradicting (1.2). This also explains why using enlarged W as endpoint quotient from the start would lose the obstruction.

Consequently both j have second alternatives, write r,s nonzero rationals:
    t1−r i a t1∈U,     t2−s i a t2∈U.                (4.3)
The first gives two real elements of X:
    c+r a d,    (d−r a c)/β.                         (4.4)
They are independent over B: any relation, expanded in L+aL (direct sum as a∉L), gives constant coefficient λc+μ d/β=0 and hence both zero. Thus these two form a B-basis of X. The real part of second (4.3), using (4.1), gives ε(d+s a c)∈X. Express in basis (4.4), compare L-components (again direct sum L⊕aL), divide common ε:
    d∈span_B{c,d/β}.
This contradicts the proved independence of c,d,d/β. No remaining diagonal pattern. Combining G21, G22, G26 closes ALL mixed n≡2 mod4 coprime3 under negative-h enlarged field embedding. This includes all rational-angle axes and transcendental mirror multipliers; G26 itself needed no δ29–30 or J3 forced ray. Other algebraic fields not admitting such embedding are not covered.

## 5. G27 — close n≡2 mod4 divisible3 under the same field hypothesis

Now n=2m>2, m odd, 3|n. K,B,β as above, i∉K, ω∈μ_n⊂K, i h=ω−conj ω∈K and i/h∈K. h/β∈B nonzero. T three directions belong to ONE unoriented H-orbit O_T (rotations by ω). Work in mirror eigenaxes, T tangent t0 arbitrary unit in L. We prove contradiction in every remaining orientation case under (1.2). This proof does NOT assume original mirror angle rational.

### 5.1 Square stabilizers and unmatched cases

By R6 §3.1 (also restated in §2 audit), square t∈K or iK impossible, since a,a/β∈X independent imply U⊂aL. In particular no linear reflection preserves either square direction, because t²∈±μ_n implies square root in μ_n or i μ_n for odd m. Preserving quarter-turn absent. If reflection swaps perpendicular square directions, they give ONE orbit, and t²∈i μ_n. If this orbit is unmatched to T, the R6 §3.2 factorization with ±I,±A and positive centroid factor forces D∈U, rotating to diagonal gives a/√2,a/(√2β) in X independent, contradiction. Thus the swap can occur only in matched case.

If no swap, square directions give TWO distinct orbits, no reflecting aligners. If neither matches O_T, apply the audited N6/δ30 direction bridge (§2): free square q, h sum of two squares in K_lin⊂F, impossible by negative-h embedding. Here use of finite material core is essential; earlier formal orbit constraints alone had countermodels.

If one of the two S orbits matches T, the other unmatched (O_T one orbit), its endpoint factor with ±I gives an actual square chord D∈U of either square direction. This is the remaining non-swap case; handled next.

### 5.2 Non-swap with a shared orbit is impossible

If at least one square direction matches T, choose reference T tangent t0 (any T side, since their rotations in K). A square tangent in shared orbit is, up to sign, r t0 or r conj(t0), r∈μ_n; the other square direction is its perpendicular. Thus the chord furnished by unmatched factor can be rotated/reflected using H (which preserves U) and sign-changed so that
    D=a t0 or a i t0 lies in U.                       (5.1)
Here reflection of perpendicular changes its sign, immaterial. We do not assume this chosen chord in V; U suffices.

Write D=c+iβ d, c,d∈X. Since t0,i,β∈L, both components in aL. If B-independent, they span X giving U⊂aL, contradiction. Otherwise choose nonzero real c_* among them; both B-multiples, so D=c_* z0, z0∈K nonzero. It follows D/conj D=z0/conj z0∈K; from (5.1) t0² or -t0² equals that ratio, hence
    t0²∈K.                                          (5.2)
This is projective information, not assertion t0 a root of unity. In particular it works for a general algebraic mirror axis with t0 in L.

Now rotate coordinates by conj(t0) so that the T side is horizontal. This is an L-unit, preserving (1.2). In these physical axes the actual linear reversing multiplier is conj(t0)²∈K (original M=C), or a μ_n multiple if chose other reflection as reference. Hence U' (the rotated U) is conjugation-stable K-space by (1.1): even when C not an actual H element in these axes, M=m' C with m'∈K, and stability under K and M implies stability under conjugation. It decomposes as X'+iβ X'. Every T tangent is a power of ω in K. H preserves K because its rotations and reversing multipliers lie there; therefore a square tangent matched to T belongs to K in these axes, and the perpendicular belongs to iK. Using scalar projection spaces on these two square normals as in (1.4), a∈X' and a/β∈X'. Since β∉B, independent, so U'⊂aL. Undo coordinate rotation (L-unit), contradict (1.2). This excludes ALL matched non-swap cases without rational mirror hypothesis. In particular no need to assume root-of-unity consequence of (5.2).

### 5.3 Swap and matched: a new single-orbit tensor contradiction

Remaining case reflection swaps square perpendicular directions, same orbit matches O_T. Thus a T tangent t has t²∈i μ_n in mirror axes: square tangent satisfying that relation can be transported to T by rotation/reflection in H, which preserves this coset of squares (conjugation changes sign of i, -1∈μ_n). All T tangents t,ωt,ω²t have this property. Their orbit has no reflection stabilizing a T side (would imply t²∈μ_n, impossible i∉K); no reflecting aligner between two of the T directions (as ω∈μ_n, such aligner composed with ω-rotation would stabilize one). It does have swapping reflection to perpendicular, as supposed. After invariant evaluation of S by an actual group element, take a square tangent t as well. All four S sides in this one orbit, two ±I aligners for reference pair and ±A reflection aligners of other pair.

In this case all of [t], [a t], [i a t] in E=C/U are nonzero. Indeed t²∈i μ_n implies t up to a K unit diagonal (±45°), so if t∈U its real and scaled imaginary components after K-rotation are ±1/√2 and ±1/(√2β), independent over B. They would span X, U⊂L contradiction. For a t or i a t in U, corresponding independent components are in aL, contradict U⊂aL. This uses actual small U, not enlarged W.

Use second moment over K (not Q this time). For T align three positive tangents to t by rotations 1,ω,ω², and their negatives. If centroid o, aligned midpoints are r o−i t/h (r=1,ω,ω² up to ordering), whose centroid terms sum to zero. Thus §3(a) gives
    −24[t]⊙[i t/h]
as second moment. Square with 4 centroid terms from swap/half-turn gives −8[a t]⊙[i a t] by §3(b). Equality is therefore
    [a t]⊙[i a t]=3[t]⊙[i t/h]= (3i/h)[t]²
       in Sym²_K(E).                                (5.3)
Last equality valid because i/h∈K (while i itself not in K), and 3i/h nonzero. The nonzero-square factor lemma forces
    [a t]=λ[t],    [i a t]=μ[t],   λ,μ∈K nonzero.
Consequently U contains
    v1=(a−λ)t,    v2=(i a−μ)t.                       (5.4)
These vectors are K-independent: any K-relation k1 v1+k2 v2=0, divide by t∈L nonzero and compare coefficient of a in L⊕aL to get k1+i k2=0. Because i∉K, both zero. Hence v1,v2 form a K-basis of U by dimension≤2. The same a-coefficient argument shows
    U∩L={0}:                                         (5.5)
if linear combination belongs to L, coefficient k1+i k2 must vanish.

Now conj(t)/t=t^-2 belongs to i K^\times because t²∈i μ_n. Thus conjugating v1, using conjugation stability of U and multiplying by a suitable nonzero K element, gives
    (i a−i conj(λ))t∈U.
Subtract v2: (μ−i conj λ)t∈U∩L. By (5.5), μ=i conj λ. This is impossible since μ,λ nonzero in K and i∉K. Contradiction. This is an entirely small-field obstruction, distinct from the Q-tensor comparison of two singleton orbits in §4; here triangle rotates through all three directions and the factor [i t/h] becomes a scalar multiple over K.

Sections 5.1–5.3 exhaust orientations for n≡2 mod4 divisible3. Together with G26 this proves G27: for mixed finite n≡2 mod4, n>2, every negative-h enlarged-field embedding case is impossible. In particular all rational-angle mirror axes (L cyclotomic), all transcendental mirror multipliers at finite n (G14 coefficientwise automorphism), and all other fields with required embedding. No assumption on square direction beyond what was derived; all affine offsets. Earlier N6 aligned class included, now eliminated even unaligned rational order6 and other divisible-three n≡2mod4. Do not assert full order6 theorem if F lacks negative-h embedding. For unmatched free-q branch, dependency on δ29–30/L6 material construction explicit; matched subcases purely A6 orbit data. n=2 already separately excluded by I4/G6/I6 or K6 in integrated baseline, not proved here anew.

## 6. G28 — quarter-turn-containing rotations: first new consequences

Let n divisible by 4 and gcd(n,3)=1. K=Q(ζ), B=K∩R, now i∈K. In mirror axes H=<μ_n,C>, U=K b+K conj b=X+iX, dim_B X≤2. Enlarged L,F and negative-h hypothesis (1.2) unchanged. We cannot use β∉B or two distinct square direction orbits, since both fail. We give separate analysis.

### 6.1 General unmatched square factor when quarter-turn is present

Every square line direction is H-equivalent by ±i. Choose reference t. All four positive tangents t,it,-t,-it; half-edge u=(a/2)t, v=-iu. For the pair along t, rotations ±I contribute P(e(q)+e(-q)) with P as §3(b). For perpendicular pair u'=iu, v'=u, rotation ±i aligning the pair to d takes factors to P (choose rotation -i sends u'→u,v'→v), giving P(e(iq)+e(-iq)). If a reflection aligns ANY square direction to reference, compose with quarter-turn and half-turn to get a reflection A fixing the vector t (linear reflection in reference line), A u=u, A v=-v. All reversing aligners are then A times the preserving aligners, so applying A to their total changes product P sign and determinant -1 restores it, adding four positive centroid terms. If no reflecting aligner, none of these terms present. This is complete: rotations aligning reference ±I and other pair ±i, reflections a corresponding coset when available. Thus full extracted S expression equals
    P C_q,  C_q=sum of 4 or 8 group-ring basis terms
with positive coefficients, even if cosets coincide. In particular an UNMATCHED square orbit gives P=0 by domain, hence an actual square chord D∈U, and because i∈K both perpendicular square edge vectors belong to U. This does not require reflection-free square directions. No inference D∈V, and no division in actual V. If orbit matched, equality includes T terms and we cannot force P=0 from factor alone.

This calculation holds for any finite or infinite preserving linear subgroup containing quarter-turn, when U is H-invariant rational subspace containing displacements, and T unmatched. Underlying square rotation alignment set still just ±I,±i; no averaging infinite group. It is useful for n divisible4 beyond the current coprime3 classification as well.

### 6.2 Three distinct triangle orbits force a projective anchor

Assume no reversing element maps ANY T line direction to a T line direction (including itself). No preserving rotation aligns distinct T directions since n coprime3 (would require ω or ω² up to sign). Thus T has three distinct direction orbits, each only ±I aligners. S directions now ONE orbit, can match at most one T orbit. At least two T sides unmatched, and extraction gives
    e(Y)+e(-Y)=e(X)+e(-X)
for endpoints X,Y of each such side. Multiset equality gives Y+U=±(X+U). The two sides connect all three vertices, whose cosets then lie in one inversion pair; two agree, hence some actual T edge D_T∈U. This follows from finite endpoint identities alone, not actual full affine transporter for both sides; no need to know which chord.

Write D_T=c+i d with c,d∈X∩L. If B-independent, they span X; U⊂L contradict (1.2). If dependent, choose real c_*≠0 from c,d and get D_T=c_* z0 with z0∈K nonzero. For T unit tangent t0 of that edge (length2),
    t0²=D_T/conj(D_T)=z0/conj z0∈K.                  (6.1)
Thus in physical axes along this side, the reversing multiplier is conj(t0)²∈K (in eigenaxes original C), and all actual linear coefficients lie in real field generated by h and real/imag parts of K. Since i∈K, real/imag components are in B, so K_lin⊂B(h), which is totally real cyclotomic subfield. This conclusion is stronger than only algebraic multiplier and uses actual small span; no rational-angle assumption in this derivation.

In particular any transcendental reversing multiplier relative to T-side axes is impossible here: (6.1) forces algebraicity in one T-side frame, and changing to another multiplies by root of unity. If a reflection DOES align a T direction to a T direction, direct formula t0²=±ζ^k ω^{-(j+l)} gives t0 root of unity (as in G22) and again algebraic mirror multiplier. Therefore all transcendental mirror multipliers at n divisible4 coprime3 are excluded: G14 supplies the negative-h embedding for transcendental mirror multiplier, and the two reflection-alignment alternatives exhaust. No analogous conclusion for n divisible3 in this argument (then T has one orbit even without reflection).

If mirror axis makes rational angle with a T side, t0 is root of unity in eigenaxes. For n divisible4 the roots of unity in K=Q(ζ_n) are exactly μ_n. Proof if order l root belongs, compositum Q(ζ_lcm(n,l))=Q(ζ_n) so Euler φ values equal; increasing a multiple of even n strictly increases φ (any new prime odd multiplies by ≥2, larger exponent multiplies by prime), hence lcm=n. Then (6.1) implies t0²∈μ_n and a reflection ζ^k C fixes t0's line, contradicting no T-direction reversing aligner. Thus under rational-angle hypothesis case no aligning reflection excluded. If some reflection sends T direction j to T direction l, solve 2p≡j+l mod3 in triangle tangent list t ω^p; its square belongs to μ_n, hence a linear reflection parallel or perpendicular to a T side (indeed can choose parallel). Consequently the ONLY residual rational-angle mirror class for n divisible4 coprime3 is aligned. The entire unaligned rational-angle family eliminated at n=4,8,16,20,..., regardless of offsets or S pose. This is a substantial order4/8 subfamily exclusion, not full order4 closure. For non-rational algebraic mirror direction, (6.1) need not imply a root of unity; remaining class includes unit algebraic m0∈K not root-of-unity, and fields without negative-h embedding. We have not excluded aligned n divisible4. The field L after choosing side axes in (6.1) is Q(ξ24,√ζ,√m0), with m0∈K; it need not itself be cyclotomic (arbitrary square root of a unit element), so do not replace negative-h enlarged-field hypothesis silently by K_lin totally real. δ30 may add more constraints but no general contradiction derived here. n divisible4 with 3|n also open.

## 7. Dependency and scope ledger

New full family results:
- G26: n≡2 mod4 coprime3, negative-h enlarged field, all mirror/offset/pose cases. Direct A6/J1, G13, G22 and symmetric tensors, no δ30 or external polygon theorem.
- G27: n≡2 mod4 divisible3, same field assumption, all mirror/offset/pose cases. Matched cases direct A6/G13, swapped tensor; unmatched case δ30 free-normal on finite core (L6 or finite saturation). Thus all n≡2 mod4>2 with negative-h F excluded. In particular all such rational-angle axes and transcendental mirror multipliers. No assertion all possible F admit required embedding.
- G28: n divisible4 coprime3, no-aligning-reflection implies small-field projective T chord and m0∈K in T-side axes; excludes rational-angle unaligned and all transcendental mirrors there. Quarter-turn unmatched S factor extends independently to general H with quarter-turn and appropriate quotient. Aligned and non-rational algebraic cases not fully excluded.
- N6a/b central audit passes, no reopening closed odd-order arithmetic. G23 actual doubled anchors remain valid only under distinct square orbits, not used when quarter-turn merges them. G24 still a weaker arithmetic countermodel, not actual material solution.
- Remaining same-sign infinite algebraic and mixed infinite rotation groups not further closed this round. No new rank2 binary core contradiction; we used only δ30 free-q case, not asserting Q=0 generally. We prioritized finite even families and did not duplicate β Hall/geometric work or α dynamics. No full arbitrary Jordan or finite analytic theorem.

Potential next audits: (i) verify Sym²_Q(E) factor comparison (4.2) and c,d,d/β independence incl ε=-1; (ii) verify all non-swap case rotations (5.1) and conjugation stability after T-side coordinate change, use a/β in smaller space, no need root-of-unity t0; (iii) check swap tensor coefficients (5.3), conjugation and U∩L proof (do not treat i as K scalar); (iv) quarter-turn reflection product signs and roots-of-unity argument. Extend §6 to aligned n divisible4 and n divisible3 using matched-orbit tensor and δ31 projective offset plus actual A11/A12. Also investigate whether when L lacks negative-h embedding, the smaller cyclotomic rational span and δ31 can give new obstruction without G13 rank-two hypothesis. No unsupported full-family claim.

Pinned sources:
- round-07 synthesis at header, N3/N4/N6 and assignment §8.
- own γ R6 header, G21–G24; own γ R5 https://github.com/tara-sooo/math/blob/8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84/research/dudeney-curved/gamma/round-05.md , G17–19; G13/G15 in R4 https://github.com/tara-sooo/math/blob/ce1f9410375040d2ddd32607c17d4d7785d8dcf0/research/dudeney-curved/gamma/round-04.md .
- δ R6 §3.1/§4 at 4485be0cce72809fe21b26959390790c2e76bff5, actual source read and central free-q audit in §2.
- α A6/J1 at fa3ce3d20ca814aeb50e56e6ca07367517962866, A11/A12 at b732a93a2c5c99fd81260b203d30b4c165ff746c, previous reads/integrated proofs; L6 finite material from R5 synthesis, δ29 construction integrated N4.
Standard algebra: cyclotomic degrees and conjugation, finite-support group rings, symmetric algebra polynomial domain and unique factorization, elementary linear independence. Proofs written in this file. No new external literature search or novelty claim, numerical experiment or computer enumeration, Lean proof/build, independent audit of new G26–28. No worktree/dependency copy or other math branch/parent/CI modifications.
