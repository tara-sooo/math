# γ round 11 — generator-field obstruction, mixed infinite actual module, and complete rational-trace E7 exclusion

2026-12-04 JST. Paper proofs and exact finite integer audit; new arguments pending independent integration audit, no Lean formalization. No complete arbitrary-Jordan impossibility.

Plan: https://github.com/tara-sooo/math/blob/5d7a1804445fdaa1b92b592ae8c9dd9ca66341c3/research/dudeney-curved/round-11-synthesis.md (§§6–12), blob 2ec4af0b5ed353c1a1d2a0373b82e4cee3e60f8f.
Previous γ: https://github.com/tara-sooo/math/blob/9f8a953e799fa118e733fa326cbba518acc4a16a/research/dudeney-curved/gamma/round-10.md (blob b1115864e87890fdba93ade0d251dc11d8b47e0d, existing branch read confirmed).
Continue existing research/dudeney-curved-gamma, only own round-11.md.

## Results

G42 — central G38–40 and R5/R6 application audit passes. Independently replayed all 384 Gaussian integer patterns of G40: histogram 1:252, 2:96, 4:36, all rank two, lcm 4, exactly previous result. R5 field-valued centers follows from actual affine words, not merely linear holonomy. R6 four failed square tests genuinely imply D_core=Q=0 and preserving capped tori, using δ51 for D_core nonzero rather than a premise of noncircularity. Additional observation: even without assuming D_core nonzero, failure of all four tests EXCLUDES any actual S direction matched to T under Hhat=<H,J> or fixed by a reflection of Hhat, by δ44 actual projective side theorem. Thus these angle families have genuinely unmatched, reflection-free square direction orbits, not just a restriction on their normal transport graph.

G43 — new whole-class preserving generator theorem, EVEN WITH arbitrary finite torsion. Write infinite preserving H=<ρ,τ>≅Z⊕C_N (ρ infinite, τ primitive root of even order N), K0=Q(ρ,τ). Then
    h=√3 ∈ Q(ρ)∩R = Q(Re ρ).
At least HALF of all complex conjugates of ρ (count distinct roots of its irreducible polynomial) must have modulus DIFFERENT from 1. More precisely every embedding of Q(ρ) sending h to −h sends ρ off the unit circle. Thus all infinite generators whose trace field lacks h are impossible even if adjoining finite torsion supplies h; all irreducible rotation polynomials with more than half their roots on the unit circle are excluded. For example unit-circle conjugates of Salem numbers of degree≥6 cannot serve as generators of any preserving survivor. No assumption that the generator is an algebraic integer or that the actual offset is integral. This strengthens G39's result for H=±ρ^Z to all even torsion orders. It uses G38 and δ44.

G44 — new exact classification for MIXED infinite groups. In physical axes along the T side parallel to a linear reflection (J6), H=<ζ,C>, C conjugation, K0=Q(ζ), B=Q(c), ζ=c+i s, K=Q(c,s)=B(s), h∈B. Then for EVERY actual solution, irrespective of Q_core rank or circularity:
    2∈V, 1∈U, U=K0 e+K0 conj(e), dim_K0 U≤2,
where e is the offset of an ACTUAL group generator with linear part C (h3 multiplied by an appropriate power of h2; group unchanged, original piece placements unchanged).
* If i∉K0, then U=K0(i)=K(i), EXACTLY, not just containment. Both actual reversing offset and both actual S chords belong to K(i). In particular rank-one U is impossible in this entire case.
* If dim_K0 U=1 then necessarily i∈K0, U=K0=K(i), both actual S chords and all centered actual affine offsets in K0. Thus every rank-one mixed survivor satisfies the SAME small-field cosine constraints as preserving H=±ζ^Z: h,s∈Q(c), degree of ζ over Q divisible by8; no totally real trace field. All circular centers of such rank-one mixed candidates are field-valued by R5's same argument.
* If i∈K0 and rank U=2 with no reflecting S aligner, actual square chord D and Z with norm/determinant h are in V. If this D∉K0, U is a quadratic conjugation-stable field over K0. If D∈K0, no corresponding new bound on other U basis coordinate claimed.
* If i∉K0, the actual integer anchor 2∈V gives a precise reversible offset parameterization for this anchor and rank:
    R=Z[ζ,ζ^-1],  r∈R nonzero,  t∈K \ sB,
    e=(1+i t)/r.
Every actual solution in this case has such parameters, and conversely the displayed parameters ensure the actual 2 anchor and full small rank two for the generated group, not the full exterior flags, geometry or dissection. In particular e is algebraic in the known motion field. The T base height is in K. The proof does not require any bound on Laurent coefficients or use density as actual membership.

The crucial new integer argument works even when the slant T orbit is matched to S: one other S orbit is unmatched and has no reflecting aligner, so an actual square chord is in V. The matched S pair's endpoint factor is therefore zero in Z[C/V] (no domain assumption). Hence the slant T endpoint relation isolates again, forcing actual 2∈V using the affine involution induced by the actual reflection lift on C/V. The subsequent field classification handles stabilizing reflections, swapping reflections, and no reflecting aligner separately.

G45 — all FOUR remaining E7 rows (preserving1/3, mixed2/5) with rational-multiple trace angle c=λ a (a=3^(1/4), λ∈Q nonzero, |λ|a<1) are impossible. No parity restriction on λ numerator. The mixed rows have rank-one U by δ20's exact module, so G44 supplies the same i∈Q(ζ) condition as G38 for preserving rows. For the full rational family, prove the auxiliary Diophantine theorem
    q^4−3p^4=z² has no rational nonzero p,q with q≠0,
using the rank-zero elliptic curve E: y²=x³−3x and an explicit 2-isogeny descent (standard Mordell-Weil and isogeny facts; local square-class proof and finite torsion counts given). This removes the even-numerator gap of G39. Thus the exact old δ22 trace is excluded in both determinant patterns where the respective E7 groups apply. More generally this excludes ANY preserving H=±ζ^Z or rank-one mixed group at these angles, not just E7. Also the entire explicit G41/R6 family t_half=λ√(h−1) with λ nonzero even integer cannot realize the mixed E7 rows2/5, since Q(c)=Q(h) and s∉Q(h), contrary to G44 rank-one theorem. Its general rank-two mixed case remains possible as far as these necessary conditions go.

G46 — additional field-valued circle endpoint/radius constraints for circular components with field-valued affine group (all preserving, all mixed rank-one, all mixed i-absent after G44). Every actual root circular center lies in K(i); all other centers obtained by actual transport. Any actual endpoint orbit with two independent transported field-defined line constraints has coordinates in K, hence component squared radius in K. Same-radius distinct-circle intersections supply such line constraints by subtracting squared distances; in particular a junction on three distinct centers of the same radius forces noncollinearity and unique field-valued endpoint. Explicit formula for E7 centers 0,d,ζd when three same-radius support circles share a point. This is an exact conditional test for original endpoint/circle incidence, NOT an assertion that every material graph has such a junction or that distinct formal boundary circuits impose common endpoint equations. Radius and endpoint field membership without such an anchor remains open.

No full E7 or all infinite-order exclusion. The new results eliminate entire families, strengthen actual small-space/offset classification, and offer explicit algebraic restrictions for further geometry. All finite global H archived per δ50; no renewed finite-order analysis.

## 1. Setup and audit (G42)

T equilateral side2, S square side a=3^(1/4), h=a²=√3. Three compact closed Jordan disks, exact covers, disjoint interiors in both placements, arbitrary rigid motions including reflections. I1 half-boundary weights justify equal area even positive-area Jordan curves, I2 three distinct T corner owners. Normalize h1=id, h2(z)=ζ z nonidentity rotation centered at0, h3 preserving or reversing with displacement b≠0 (common fixed-point case I4 excluded). G actual affine group, H its linear image, V actual pure translations, U=span_Q V. N=closure V; none of the following use density as a substitute for V. Physical orthonormal axes, unless explicitly a scalar rotation of frame for a projection calculation; side lengths unchanged.

Inputs: immutable synthesis R at header; actual previous γ R10 report (live branch blob verified); actual δ R10 §§6–7 at e285f3b7868149654dd97f81b39430c50bb73d28, α R10 §§6–7 at 94ad9ce8b2aa2e3b1eec8358e8f80285de093c4f, read for angular lift, actual boundary tracking and rank-one versus rank-two affine constraints. Prior δ R9 §§3–6, δ R8 §§4–5, G15/G23/G38 and δ20/E7 read in earlier turns and central proofs integrated. All finite global H now excluded by δ50, all-preserving D_core=Q=0 by Q7, all rank-zero recurrent components circular preserving torus by δ52/δ58/A43. We do not use an impossible anisotropic rank-two form in the compatible-field branch.

### 1.1 G38–40 audit

For all-preserving algebraic H, K0=Q(H), U=K0 b from nonzero commutator and Q Laurent algebra being a finite-dimensional field. -1∈H by A11 direction parity. If i∉H, two square direction orbits at most one matched to T: when ω∉H two matches would imply ω^j in H times a power of i, fourth power forces ω∈H; when ω∈H only one T orbit and no i in H, cannot match both. G23 actual half-turn anchor after centering actual halfturn:
    2D,Z2∈V, |2D|²=4h, Im(conj(2D)Z2)=4h.
Hence Z2/(2D)∈K0 with imaginary part1 and conjugation-stability gives i∈K0. No inference i∈H or R. If i∈H obvious.

T actual singleton endpoint flags, with only ±I linear aligners, put endpoint cosets modulo V in a common orbit of the affine involution x↦d_P−x induced by an actual halfturn. Two unmatched T sides connect three vertices, two cosets agree ⇒ actual T chord∈V ⇒ choose horizontal and 2∈V, U=K0. When ω∈H and T unmatched, G11's product and first moment anchor 1∈U. If S unmatched, product of opposite-pair differences times positive centroid sum gives D∈U (both perpendicular vectors once i∈K0). Norm gives h∈K0, ω=(-1+ih)/2. If S merged and matched, ω∉H, support moment gives a∈K0(h) and if h∉K0 involution of K0(h) fixing i sends a to ±ia, squares to −a, impossible. If ω∈H, S matched but i∉H, other S orbit gives U=a K0, T support h∈a F0 ⇒a∈F0. All-aligned ω,i∈H: tensor [a]²=h[1]² implies a∈K0 by rank1. AFTER endpoint extraction, quotient C/U by Q[1]; T factor vanishes, square product nonzero unless [a] or [ia] in Q[1], contradict K0-linearity if [1] nonzero. This proves U=K0 even in that case. This is not a claim that the new quotient is H-invariant before extraction. Actual b and S chords K0-valued, physical real field K_lin=F0=K0∩R. If ω∉H exact T support lines each reversed by actual halfturn, actual halfturn offsets K0-valued, two independent T normals field-valued ⇒ T centroid field-valued. No assumption about S centroid. Central algebra and exact aligner proof pass.

G40 12 anchor for ω∈H, T unmatched: center an actual affine map with primitive torsion multiplier τ, then actual centered third roots and halfturn available, V unchanged. R9 48-pattern calculation valid in infinite group because uses only Z[ω]-module and exact actual alignments, not finite global order. For i∈H, S unmatched, same centered torsion lifts of i and -I. Independently re-executed G40's entire 384-case JS enumeration (same Gaussian pair multiplication, 24 permutations, 16 signs, eliminated coefficients d_k v_j−d_j v_k and v_j when d_j=0; columns coefficient and i multiple; gcd minors I, vertical gcd g, step I/g). Output EXACTLY:
    {"hist":{"1":252,"2":96,"4":36},"L":4,"zero":[]}
All rank2. Thus 4D,4iD∈V for this unmatched merged orbit. Source code in immutable previous report, this is an independent exact replay, not new numerical exploration. No inference for matched orbits or arbitrary reflections.

### 1.2 R5 and R6 audit, new exterior direction consequence

R5: on a circular component with field-valued actual affine generators, formal holonomy has a nonidentity rotation (otherwise finite orbit after common center, contradicted by assigned simple dense ray). Its unique center d/(1−μ) is field-valued because word multiplier μ and offset d field-valued; all other centers by actual tree transport. No radius or endpoint field claim.

R6: δ49/51's universal allowable normal ratio holds whenever D_core≠0, not only if actual support noncircular. If exterior normal graph connected, h square in physical K. If disconnected, both spaces 1D (free2D would force all 1+n² squares in a number field). Square direction fixed by reflection of Hhat=<H,J>, so δ44 projective actual chord belongs to K(i). G41 strips even exponents in square of this chord, yielding one of h,h/2,h(1+c)/2,h(1−s)/2 square in K. Thus if all four fail D_core=0, Q=0 and δ52/δ58 give only preserving torus components. No converse Q=0⇒D_core=0 in general mixed. Rank-two circular case also excluded in this family. This application is independent of actual noncircularity.

NEW separate observation, useful below: if all four fail, an actual square direction cannot be Hhat-related to a T direction at all. Such a unit vector is K-valued since T directions and Hhat entries K-valued, so δ44 would give a∈K, first square test. Nor can a reflection of Hhat fix the square direction: its fixed line K-defined, δ44 yields actual chord in K(i); its square is h i^j ζ^k, reduce j,k mod2 exactly as G41 to obtain a square test. If reflection sends square line to itself unoriented, compose with -I in Hhat as needed to fix oriented vector; if sends it to perpendicular, compose with ±J to fix. Hence all four fail implies actual S directions unmatched to T, distinct under H and no reflecting aligner between them or to themselves. This statement uses δ44 and actual directions ONLY, not the graph connection criterion; even circular rank-zero components obey it.

R7/R8 circuit budgets not independently audited here (assigned α/δ), not used in new algebra. δ44 and δ49/51 inherited finite signed graph and local-coefficient surface dependencies; no independent full rebuild or new Lean. I6/J3 prior external polygon impossibility theorem used to force infinite simple nonlinear ray, not applied to signed self-crossing virtual paths. G43–45 use only prior group/straight invariants and field theorem, not a new polygonalization.

## 2. G43 — infinite preserving generator must itself carry h

Write H=<ρ,τ>≅Z⊕C_N as K3/G16, τ primitive N-th root, N even, ρ infinite order. K0=Q(ρ,τ) number field, F0=K0∩R. G38 gives i,h,ω∈K0 and K_lin=F0, δ44 requires h=sum of two F0-squares (so no real embedding sending h negative). We use actual infinite generator ρ, not one of original two relative maps necessarily; any choice of generator of the free part together with full torsion works.

Claim 1: h∈Q(ρ). Otherwise Q(ρ,h)/Q(ρ) quadratic (h²=3), with automorphism fixing ρ, flipping h. Extend to a complex embedding σ:K0→C by algebraic embedding extension. Under it |σρ|=1 because ρ fixed, |στ|=1 because τ root of unity, σi=±i. Thus all real and imaginary parts of ρ,τ are mapped to REAL numbers:
    σ Reρ=(σρ+(σρ)^-1)/2,
    σ Imρ=(σρ−(σρ)^-1)/(2σi),
and same for τ. They generate F0: the field F' they generate is real, and F'(i)=K0, so fixed real subfield equals F'. Therefore σ|F0 is a real embedding flipping h, contradiction. Thus h already in Q(ρ), not merely supplied by torsion.

Since ρ nonreal infinite order, Q(ρ) is quadratic over Q(cρ) with cρ=Reρ via X²−2cρ X+1; Q(cρ) is real and the conjugation fixed field. In particular
    h∈Q(cρ), [Q(ρ):Q] divisible by4.                (2.1)
The stronger degree condition of G39 for K0 with all torsion remains valid; (2.1) concerns the free generator's INDIVIDUAL field.

Claim 2: for every complex embedding φ:Q(ρ)→C with φ(h)=−h, |φ(ρ)|≠1. If modulus1, extend φ to K0 and repeat preceding argument; torsion always maps to unit modulus, hence real embedding of F0 flipping h, impossible. Exactly half of embeddings of Q(ρ) send h negative, since Q(h)⊂Q(ρ), each of its two embeddings extends the same number of times (separable number fields). Therefore at least half of roots of the minimal polynomial of ρ are off the unit circle. Consequence: EVERY infinite preserving generator having strictly more than half its conjugates on the unit circle is excluded. For instance the unit-circle conjugates of a Salem number of degree≥6 (by definition exactly two conjugates off the unit circle) cannot serve, with ANY extra finite torsion. We do not claim degree4 Salem exclusion from root count alone; if trace field lacks h, Claim1 separately excludes. No algebraic-integer assumption for theorem.

This also strengthens mixed δ45-style cosine restriction in preserving groups: every real embedding of Q(cρ) sending h negative must have |φ(cρ)|>1, since if strictly inside, both roots of quadratic multiplier unit, contradiction; equality impossible by injectivity. Extra torsion cannot evade this test. If i∈Q(ρ), then sinθρ∈Q(cρ), all real embeddings of this field send cρ into (-1,1), so no h-negative real embedding exists at all. This last case includes H=±ρ^Z by G38; do NOT assert i in Q(ρ) for general torsion, only i in K0.

Thus we obtain a whole generator-level arithmetic exclusion independent of E7 center graph size, using earlier small-field anchor and coefficient-field theorem. Remaining algebraic generators with many nonunit conjugates are not excluded by root count.

## 3. G44 — mixed infinite exact integer anchor and small-space classification

### 3.1 Aligned axes, exact group/module, directional orbits

Mixed infinite H_+=<ζ>, ζ=c+i s infinite order. No nontrivial root-of-unity power, no preserving halfturn or quarter-turn. A11/J6 forces one linear reflection parallel to a T side; choose that positively oriented side horizontal and centered h2 at origin. Then C:z↦conj z belongs to H, H=<ζ,C>. Original h3 multiplier m∈<ζ>. Multiply h3 on left by actual power h2^j with ζ^j m=1 to get g(z)=conj z+e, e=ζ^j b. The ACTUAL generated affine group is unchanged (h3 recovered by inverse power); original piece motions still used for the invariants. This replacement is only for group/module calculations and extracting actual aligners. g² is translation, so g induces affine involution on C/V.

Let K0=Q(ζ), B=Q(c)=K0∩R, K=Q(c,s)=B(s). By δ39 h∈B, c algebraic, all remaining rotation multipliers algebraic. s≠0, K0=B+i s B, s²=1−c²∈B. In particular i∉K0 iff s∉B, in this case [B(s):B]=2 and K0(i)=K(i) degree2 over K0. Actual G15 formula with R=Z[ζ,ζ^-1], cζ=1−ζ^-1:
    V=R cζ e+R conj(cζ e)+R(e+conj e).
                                                       (3.1)
Proof G15 works for infinite order; no finite-order relations required, actual dihedral generators modulo generated translations and relation CζC=ζ^-1. More explicitly g h2 g^-1 h2 yields cζ e, g² yields e+conj e, conjugates/rotations generate RHS; quotient has representatives h2^k g^ε and any translation has k=0,ε=0 since H infinite dihedral, hence no additional translation kernel. Q Laurent algebra equals K0 (algebraic), so
    U=K0 e+K0 conj e, dim_K0 U≤2,
    U stable under conjugation, U=X+i s X,
    X=U∩R, dim_B X=dim_K0 U≤2.                    (3.2)
The decomposition follows by real part and imaginary part divided by i s in K0. All group offsets belong U. We distinguish K, real physical coefficient field, from complex K0 and U.

T positive tangents 1,ω,ω². There are exactly TWO unoriented T direction orbits, base and two slants. Reflection C stabilizes base, exchanges slants. No preserving rotation aligns different T directions because it would be nontrivial root of unity. No reflection stabilizes a slant line: ζ^k must equal its squared unit tangent, a nontrivial third root, impossible. The only reflecting aligner between the two slants is C; from a line to itself only I. No H map sends any T direction to any perpendicular T direction: ζ^k would be a root of unity built from i and ω, hence k=0, and ±i ω^r cannot equal ±ω^l or their conjugates (unoriented angles differ by 90° plus multiple60°). Thus at most one square line direction can be matched to T, and if S directions exchanged by reflection neither can match T. Preserving rotation never exchanges perpendiculars. If a square direction matches a T SLANT orbit, neither stabilizing nor swapping reflection on S is possible (conjugate to T slant stabilizer or a T-to-perpendicular map). If S matches base, reflection stabilizer possible but slant orbit is unmatched. These facts concern actual H, not its closure.

### 3.2 Exact actual flag anchor 2∈V, INCLUDING matched slants

Use A6/J1 selected straight cancellation, exact A12 twisted flag equality (determinant on endpoint invariant). We need not use group ring domain over C/V (may have torsion). The actual group acts on additive cosets C/V; two affine maps with same linear part differ by V, so their actions there agree. Extract an endpoint flag in one reference direction orbit by the sum of its aligning affine maps modulo V with determinant signs; elsewhere zero. All aligner sets here finite of size≤2, even for infinite H. Under a group element this extraction reindexes with its determinant, so correct positive boundary traversal gives equality of T and S sums. In slant orbit reference right slant, right aligner I, left aligner g with det−1; neither has reversing stabilizer. Write T vertices
    A=x−1+i y0, Bv=x+1+i y0, C0=x+i(y0+h).
For positive CCW traversal A→Bv→C0→A, the extracted T expression is
    e(C0)−e(Bv)−e(g A)+e(g C0)                     (3.3)
in Z[C/V], where e(z) now denotes basis symbol of coset z+V (NOT affine offset e). The sign minus of g is essential. Actual affine g with C linear need not fix origin.

If slant orbit unmatched S, expression zero. Equality of multisets {C0,g C0}={Bv,g A} modulo V implies A≡Bv: apply g (involution) to one of the two possible pairings. More explicitly if C0≡Bv, g C0≡g A implies C0≡A; if C0≡g A, g C0≡Bv, apply g to first gives g C0≡A. Hence
    2=Bv−A ∈V.                                    (3.4)

If slant orbit matched S, §3.1 says no S reflecting aligner, two distinct S direction orbits, other unmatched. On that unmatched opposite pair only I aligns its own line direction (no halfturn), exact A12 gives equality of terminal/start multisets in C/V. For square vertices q±u±v, half-edges u,v perpendicular length a/2, the two possible pairings give either actual 2u∈V or actual 2v∈V. This is exactly the translation-only part of G19; no division in V. Let D be this actual square chord in V. Now align the matched S direction to the reference slant by an ACTUAL group map (evaluate the invariant on its image with positive-orientation correction; does not change piece placement). This transports D into V by H-invariance. The extracted matched S pair has only I aligners after alignment, and expression
    e(q') (e(u')−e(−u')) (e(v')−e(−v'))
where u',v' are aligned half-edge and perpendicular offset (sign convention v'=−iu'). This follows by expanding four endpoints of opposite sides with opposite traversal; valid in Z[C/V]. Since one full edge 2u' or 2v' is in V, one difference factor is ZERO EXACTLY, irrespective of zero divisors. Therefore S contribution zero even in shared orbit. T expression (3.3) zero and (3.4) follows again. This is the new actual anchor for every mixed infinite candidate, including all S direction choices and either original reversing multiplier. Does not require δ44 or D_core assumptions; only actual side alignments and A12. Because U rational and K0-linear, 1∈U.

### 3.3 Auxiliary unmatched-square factor and support projection

At least one S orbit unmatched in all cases (§3.1). Work now in torsion-free C/U, so Z[C/U] is domain (finite supports generate a free abelian subgroup). For unit square tangent t, u=a t/2, v=−iu, q centroid. Unmatched opposite pair extraction gives
    P e(q), P=(e(u)−e(−u))(e(v)−e(−v)).
If reflecting stabilizer A of its line direction, A u=ε u, A v=−ε v; product changes sign, determinant twist−1 restores, adds P e(Aq). If instead swapping reflection A aligns other perpendicular pair (half-edge iu and offset u) to reference, the factors map to εu and −εv, same sign restoration, adds P e(Aq). Stabilizing and swapping cannot coexist because product would give preserving quarter-turn. No other aligner. Hence unmatched expression P times positive nonzero centroid sum. Domain gives P=0, an actual square chord D_s∈U (either direction). No assertion D_s∈V with reflecting aligner.

A11 support first moment in rational U quotient yields a∈n·U for EVERY square unit normal n. For detail: scalar offset space n·U same for H-related normals and their negatives, since U H-invariant. Extract oriented support labels with offset c modulo this space; all affine shifts vanish. Integer counts of T and S vanish separately because lengths 2,a irrational ratio. For an unoriented orbit choose oriented n and opposite orbit if different. Sum of eligible outward offsets on opposite S sides is a per pair, 2a if merged pairs; first moment of signed equality gives this sum (or twice it if oriented orbit self-negative) in n·U. Divide only in rational vector space, not V. Thus support holds irrespective of reflection stabilizer or swap. When no reflecting S aligner, actual orbit for n contains no other S normal except n, and negative label from opposite side has same normal; exact equality gives a∈n·V since only I fixes n (no reflecting stabilizer), so transporter translation. In this no-reflection case the unmatched flag argument above gives D_s∈V and choosing perpendicular normal to D_s yields actual Z∈V with
    |D_s|²=h, Im(conj(D_s) Z)=h.                    (3.5)
These are actual, not rational, anchors.

### 3.4 All i-absent mixed fields: U=K0(i) exactly

Assume i∉K0, equivalently s∉B and [K:B]=2. We prove full U classification in every S orientation using δ44 only where square direction is K-projective. First 1∈U by (3.4). Three cases.

(A) No reflecting S aligner. Use D_s,Z∈V as in (3.5). If U=K0, Im(conj D_s Z)∈s B, impossible h∈B nonzero since s∉B. Thus U has rank2, X=B+B x for real x∉B (because 1∈U). Write D_s=A+C_1 x, Z=P+Q x with A,C_1,P,Q∈K0.

If C_1=0, (3.5) divided by s gives h/s linear polynomial in x over B. Since h/s∉B, its coefficient of x nonzero, so x∈B(s). As x∉B, B(x)=B(s). If C_1≠0, |D_s|²=h yields degree at most2 equation for x over B, leading coefficient |C_1|² nonzero; x∉B implies exact degree2. Determinant in (3.5) divided by s is polynomial of degree≤2 in x over B, so h/s∈B(x). Hence s∈B(x), and degree2 implies B(x)=B(s). In either case X=B(s), U=X+i s X=B(s)(i)=K0(i). No assumption D_s outside K0 in first branch.

(B) Reflection stabilizes square line direction. Let t be its oriented unit tangent. Its square t²∈±<ζ>⊂K0, because ζ^k C takes t to ±t. Rotate coordinate subspace U' = t^-1 U (not change actual group). Then conjugation of U' is t U = t² U'=U', hence U' decomposes X'+i s X' with dim_B X'≤2. By support projection from §3.3 for square normals, a∈X' and a/s∈X'. They are B-independent since s∉B, so X'=a B(s) and U'=a K0(i). The square tangent is K-projective because reflection matrix (or its negative) fixing it has entries K; δ44 implies actual full square chord a t∈K(i). Consequently
    U=t U'=a t K0(i)=K0(i)
as a nonzero scalar in that field multiplies the field onto itself. No need a∈K itself.

(C) Reflection swaps square perpendiculars. Their single orbit unmatched by §3.1, hence D_s∈U from §3.3. Swapping reflection sends D_s to ±iD_s, so both in U, K0-independent since i∉K0. Compose the swapping reflection with a quarter-turn or its negative in Hhat to fix the line's oriented vector. Its entries in K, δ44 gives D_s∈K(i). Therefore U=D_s(K0+K0 i)=K0(i).

These exhaust directions. Thus when i∉K0, all candidates rank2, exact U=K0(i)=K(i), actual b and e in this field, BOTH actual S chord vectors in it: in A from D_s and perpendicular multiplication by i, B/C already proved. Since actual C-reflection lift and all actual relative linear maps have entries K, all centered actual affine word offsets in K(i). This is independent of core rank or angular circulation. The only inherited nonlinear-geometry field result used in B/C is δ44's projective actual chord. For A only straight invariants and δ39 h∈B. No assumption of compatible field being totally real.

### 3.5 i-present, rank-one theorem and one rank-two refinement

In every mixed infinite solution 1∈U. If dim_K0 U=1, U=K0. By §3.4 necessarily i∈K0. Then h∈B, K=Q(c,s)=B (since s∈B). Unmatched square factor yields D_s∈U=K0 and perpendicular iD_s∈K0. Actual b and e in U, so centered actual affine maps all field-valued. The same conclusion that actual field is F0 as in G38 now holds for every rank-one mixed survivor. Since h,s∈Q(c), and h has no negative real embedding of K by δ44, [B:Q(h)] even by odd-degree real root extension. Thus [Q(ζ):Q]=2[B:Q] divisible by8. Every real embedding of Q(c) sends c into (-1,1) (s²=1−c² and s nonzero), and no such embedding flips h. Q(c) cannot be totally real. If ζ has H=±ζ^Z in preserving case, the same statements are G39. For both these rank-one cases ζ has no real conjugate: if σζ real nonzero, σc=(σζ+(σζ)^-1)/2 real with absolute value≥1, then s∈Q(c) maps real, impossible. All conjugates off the unit circle in these cases occur in distinct inverse/conjugate quadruples (minimal polynomial closed under conjugation and inversion because ζ^-1=conjζ). This is an additional necessary polynomial structure, not full exclusion.

If i∈K0 and dim U=2 with no reflecting S aligner, (3.5) still valid. Write X=B+B x, D_s=A+C_1 x. If D_s∉K0, C_1≠0 and norm equation gives x algebraic degree2 over B, hence U=K0(x) conjugation-stable quadratic FIELD over K0, not only vector space. Here K0=B(i), B(x) real. If D_s∈K0, (3.5) no longer forces x algebraic, and we do not assert actual b field-valued in that remaining subcase. Other i-present rank-two reflecting aligners not completely classified. These limitations are important for the general mixed nonzero-Q branch.

### 3.6 Exact Laurent-ring offset parameterization in i-absent case

In §3.4, U rank2 and e,conj e independent over K0 by (3.2). Since conj(cζ)=−ζ cζ unit associate in R, (3.1) gives exact module
    V={r e+u conj e : r,u∈R, r−u∈cζ R}.           (3.6)
Proof coefficients from generators (cζ,0),(0,cζ),(1,1) exactly congruent pairs. Independence makes coordinates unique. No assertion R/cζR finite or trivial (ζ not root of unity).

Actual 2∈V means there are r,u∈R with congruence such that 2=r e+u conj e. Conjugate this equation and compare unique K0 coordinates to get r=conj u and u=conj r. Necessarily r nonzero. The congruence is automatic for r−conj r since in R/cζR, ζ≡1 and ζ^-1≡1, so Laurent-polynomial evaluation modulo ideal fixed by conjugation. Hence
    Re(r e)=1,\quad r e=1+i t,\quad t∈K
because e∈K(i). Equivalently
    e=(1+i t)/r,\quad r∈R\{0},\quad t∈K.           (3.7)
Rank2 iff t∉sB: e and conj e span over K0 the same space as 1+i t,1−i t, thus as 1,i t. Since K0=B+i s B, i t∈K0 iff t∈sB. Conversely take any r∈R nonzero and t∈K\sB, set e as (3.7). Then U=K0(i), actual formula (3.6) valid, r e+conj r conj e=2 with required congruence, so 2∈V. This is an exact parameterization of the actual integer anchor and rank for the affine group alone. Additional exact S flag and support tests, true polygon geometry and fractional matching still required; no claim of an actual solution or uniform denominator bound.

Actual horizontal T base at height y0 is reversed by affine reflection/glide g followed by translation v∈V, by A11 separate T count in base direction (no other T side in its orbit). Its linear C reverses base outward normal, hence Im(e+v)=2y0. Therefore y0∈K in §3.4 or rank-one §3.5 (all group offsets field-valued); this is a base-height statement, not entire centroid. For reference the exact slant oriented support condition is also explicit: right outward normal n_R=(h/2,1/2) maps by C to negative left n_L=(-h/2,1/2). A11 forces c_R+c_L=h+y0=n_L·(e+v') for some actual v'∈V. Together:
    2h=−h Re(e+v')+Im(v'−v).
This follows by subtracting the base equation; no inference ih∈V. It can be tested using (3.6) and (3.7). The horizontal centroid coordinate remains unrestricted by these two equations.

## 4. G45 — all rational multiples of a excluded in all four E7 rows

### 4.1 E7 field and actual module reduction

Read δ R4 actual §5 and §7 at 7a4425e92067127a8643a79ead60a16546585385 (prior pin). Remaining E7 center-graph rows1/3 preserving: exact H=±ζ^Z, V=d(1−ζ)R after restoring physical similarity by nonzero d, R=Z[ζ,ζ^-1]. Mixed rows2/5: exact preserving multipliers ζ^k, reversing −ζ^k conjugation in similarity coordinates, V=d(1−ζ)R. After physical T-side mirror alignment H=<ζ,C>, same rotation field and scalar multiple module (change d), rank U=1 over K0=Q(ζ) since algebraic. These are actual group computations δ20, not just rational rank of holonomy at one center. Thus for both remaining determinant patterns:
    i∈Q(ζ),\quad h,s∈Q(c),\quad 1−c² is a square in Q(c).
For preserving use G38, for mixed rank1 use new G44. The latter also yields actual 2∈V irrespective matched S orientation. Hence in mixed E7, d=2/((1−ζ) f), f∈R nonzero, and U=K0 in aligned physical axes. With no reflecting S aligner, actual D_s,Z in V from (3.5), so there are g1,k1∈R:
    D_s=2g1/f, Z=2k1/f,
    4|g1|²=h|f|², Im(k1/g1)=1.
These are stronger actual integer parameters than arbitrary field-valued centers; no such D_s actual membership asserted for reflected S aligners. In preserving E7 retain G40's 2D anchor instead. All mixed rank-one groups, not only E7, now require small i.

For the explicit G41 half-angle family u=λ√(h−1), λ nonzero even integer, c=(1−u²)/(1+u²), s=2u/(1+u²), we know Q(c)=Q(h), s∉Q(h) since h−1 has negative norm and is nonsquare in Q(h). Hence i∉Q(ζ) (equivalence with s∈Q(c)), so mixed E7 rows2/5 and every rank-one mixed group impossible at these angles. General mixed rank-two group at same angles still subject to R6 torus-only and G44 exact U=K0(i) and actual offset formula, not excluded. This uses actual GLOBAL V rank of the E7 rows, not a claim every local circular torus has rank-one global U.

### 4.2 Complete Diophantine exclusion for rational multiple traces

Let c=λ a, λ nonzero rational, |c|<1. Then Q(c)=Q(a), with h=a² and [Q(a):Q(h)]=2 (X^4−3 Eisenstein). Infinite order automatic: trace 2c has nonreal conjugates (a→±ia) whereas root-of-unity trace all real. If s∈Q(c), s²=1−λ² h. Write s=u+v a, u,v∈Q(h); squaring and comparing a coefficient forces uv=0. Thus either 1−λ²h or (1−λ² h)/h is square in Q(h). Norm of second is (1−3λ^4)/(−3)<0, impossible for a square. Norm of first must be rational square:
    1−3λ^4 = w²,\quad w∈Q.
Writing λ=p/q in lowest terms, q>0, p≠0, yields q^4−3p^4=z² with z integer (rational square root of integer). G39 ruled out odd p mod16. Here prove no solution for ANY nonzero p, rational or integer.

Auxiliary theorem: elliptic curve E over Q,
    E: y²=x³−3x,
has rational points ONLY O and (0,0). We give a complete standard 2-isogeny descent calculation, using the Mordell-Weil finite-generation theorem and standard elliptic-curve group law/isogeny facts (not a database rank lookup, no web). The isogenous curve is
    E': Y²=X³+12X.
For y²=x³+B_0 x, B_0≠0, square-class map α to Q*/Q*² sends O→1, (0,0)→B_0, other (x,y)→x. It is a group homomorphism: for three nonzero x-coordinates of line intersection with intercept n, cubic product x1 x2 x3=n²; negation preserves x, so addition respects square classes; lines through (0,0) use x(P+(0,0))=B_0/x(P), exceptional pairs/tangencies covered by these formulas and O. For our curves no other rational 2-torsion because x²=3 or x²=−12 has no rational root. The 2-isogeny φ:E→E' has X=y²/x²=x−3/x; compatible Y=y(1+3/x²) up to sign. Dual ψ:E'→E has x=(X²+12)/(4X), with standard factor4, and kernel {O,(0,0)}; composition [2] up to sign (sufficient for image 2E). To avoid an unsupported rank formula, check kernels of square-class maps:
    ker α_E=ψ(E'(Q)), ker α_E'=φ(E(Q)).
For nonzero coordinate the displayed isogeny coordinates are squares (X=(y/x)²; x=(Y/(2X))²). Conversely if x=s0² in E with s0 rational nonzero, solve X²−4x X+12=0: roots X=2(x±y/s0), nonzero, satisfy X²+12=4xX, hence E' ordinate ±2s0 X rational. Its image under ψ has same x and appropriate sign y. If X=s0² in E', solve x²−Xx−3=0, roots (X±Y/s0)/2 nonzero, then E ordinate ±s0 x rational and φ image has prescribed X and Y up to choice of sign. O is in both images; rational (0,0) on each has nontrivial square class (-3 or12), so excluded from the respective kernel. Standard isogeny formulas used only for group hom and composition with dual.

For a square class of nonzero rational x, choose signed squarefree b1 with x=b1 (M/e0)², M,e0 coprime integers, e0 nonzero. All primes dividing b1 divide B_0: at prime l∤B_0, if v_l(x)>0 then v_l(y²)=v_l(x), if v_l(x)<0 then v_l(y²)=3v_l(x), so odd valuation impossible. Substitution gives necessary quartic
    N²=b1 M^4+(B_0/b1)e0^4
with N rational, hence integer since RHS integer. This follows by dividing y² by b1² M²/e0^6. We now compute both square-class images exactly.

E has B_0=−3, possible signed squarefree classes 1,−1,3,−3. O and rational 2-torsion supply 1,−3. Class −1 would require N²=−M^4+3 e0^4; modulo3 gives 3|M,N, then modulo9 gives 3|e0, contradiction coprime. Class3 requires N²=3M^4−e0^4; modulo3 gives 3|e0,N, then modulo9 gives 3|M, same contradiction. So |α_E|=2.

E' has B_0=12 and nonnegative x (x<0 gives y²<0), so classes 1,2,3,6; O and 2-torsion supply 1,3. Class2 requires N²=2M^4+6e0^4, class6 requires N²=6M^4+2e0^4. Modulo16 fourth powers are0 or1 and at least one of M,e0 odd. RHS 2,6 or8, none square modulo16. Thus |α_E'|=2.

Index argument: [E(Q):ψ E'(Q)]=2, [E'(Q):φ E(Q)]=2. Since T'=(0,0)∈E'(Q) has nontrivial α_E'(T')=3, kerψ is not contained in φ E(Q), so φ E(Q)+kerψ=E'(Q). Hence ψ E'(Q)=ψφ E(Q)=2E(Q). Thus [E(Q):2E(Q)]=2. By Mordell-Weil, finitely generated group of rank r with |E(Q)[2]|=2 has index 2^(r+1); r=0.

Determine torsion by good reduction at primes5,7 (discriminant 1728, good at both). Exact point counts including infinity, independently executed integer loops:
    for(let p of [5,7]){
      let count=1;
      for(let x=0;x<p;x++)for(let y=0;y<p;y++)
        if(((y*y-x*x*x+3*x)%p+p)%p===0)count++;
      console.log({p,count});
    }
Output p=5 count2, p=7 count8. Prime-to-p rational torsion injects into E(F_p) at good reduction; 5-primary excluded by p7 count8, 7-primary excluded by p5 count2, others divide gcd(2,8)=2. Thus torsion order exactly2, E(Q)={O,(0,0)}. No numerical rank computation or unproved assertion of rational points. This auxiliary result is an elementary isogeny descent using standard established elliptic-curve theorems; those external standard algebraic theorems are an additional dependency of THIS exclusion (not of G43/G44).

Now any nonzero p,q with q^4−3p^4=z² would give E rational point
    x=q²/p² nonzero,\quad y=q z/p³.
Check y²=(q²/p^6)(q^4−3p^4)=x³−3x. Contradiction. Therefore the first norm alternative is impossible for all λ≠0. This removes G39's parity restriction fully, and proves G45. For H=±ζ^Z preserving and rank-one mixed, including all four E7 rows, no rational multiple c=λ a works. For extra torsion preserving case we cannot infer s∈Q(c) merely from G38, so do not apply G45 there unless i∈Q(ζ) separately known. Rank-two mixed case not covered by G45 alone. The older δ22 partial angular system is not refuted as a partial system; only its completion to actual T/S impossible. The proof now excludes c=λ a even if λ has even numerator, not merely the one example.

## 5. G46 — exact circular center and endpoint field tests

In all preserving candidates (G38), mixed rank-one candidates and all mixed i-absent candidates (G44), physical K(i) contains centered actual affine word coefficients. For any circular component, R5's argument applies: formal actual affine holonomy fixes the compatible root center, has nonidentity preserving rotation because actual ray has infinitely many distinct bounded root visits and group with at most one reflection otherwise finite. Its center d0/(1−μ) lies in K(i), all other compatible centers by actual transport also in K(i). Here K is physical real motion field. No claim root center from linear field alone if actual offset not field-valued in remaining i-present rank2 subcase.

New exact endpoint orbit test: let p be an actual endpoint on a core circle, with center c0∈K(i). Use any finite actual point transports (including boundary-circuit tracking A39 through endpoints, not assumed admissible open-arc loops). Suppose one such transported point A p+b lies on a field-defined line n·x=d, n∈K²,d∈K, n≠0. Pull back to
    (A^T n)·p=d−n·b
over K, since actual maps field-valued. If a second known actual transport/line constraint has independent pulled-back normal, solve two-by-two linear system over K to give p∈K² and squared radius |p−c0|²∈K. Conversely if p not field-valued, all such affine line constraints on the same root endpoint have normals of rank≤1 (and compatible constants). This test uses ACTUAL endpoints and their known equalities only; distinct unrelated boundary circuits do not give same p merely because each formal affine cap identity holds. In preserving ω∉H, all T support lines field-defined by G38 (T centroid field-valued), so actual endpoint paths reaching two nonparallel transported T support lines trigger the test. No claim all components must have such paths.

A second type of field-defined line comes from actual equal-radius circle intersections. If a point x lies on circles of distinct centers c1,c2∈K² with same radius, subtract squared norms:
    2(c2−c1)·x=||c2||²−||c1||².
This bisector is field-defined regardless of unknown common radius. Thus an endpoint orbit with two independent such constraints, or one bisector and one independent field-defined side line, has field-valued root point and squared radius as above. In particular if three distinct centers of the same-radius component meet at one actual point, they cannot be collinear (two parallel distinct bisectors would be inconsistent); hence the point is unique circumcenter of these centers, belongs to K², and squared radius in K. Once radius²∈K, intersection of that circle with any known field-defined line, or distinct same-radius circle with field-valued center, gives coordinates in an extension of K of degree at most2 (solve line plus quadratic). This does NOT put all points of a circle in K, nor all unconstrained endpoints in quadratic extension; only specified intersections.

In E7 geometry δ14/δ20, physical center triple up to translation is 0,d,ζ d, all field-valued in remaining E7 fields by G38/G44. If their three same-radius circles share an actual point x, equations in normalized coordinates w=x/d:
    Re w=1/2,\quad Re(conj ζ w)=1/2,
so w=1/2+i(1−c)/(2s), radius²=|d|²/(2(1+c)), c≠−1. If δ15 radius bound r≤a/√2 applies, necessity |d|²≤h(1+c). This gives an explicit field/center test for such proposed actual triple incidences; E7's recurrent triple *on one support circle* need not be a three-distinct-center intersection, so do not impose this formula on every E7 model. Additional geometry needed to force a suitable independent pair of line constraints or an actual triple-center intersection. This is a rigorous conditional reduction toward radius/endpoint algebraicity, not a new unconditional circular-topology contradiction.

## 6. Verification, scope, next targets

G43 and G44 are new actual necessary conditions with family exclusions, not mere suggestions for research. G43 closes all preserving generator fields missing h and excessive unit-circle conjugates even with arbitrary torsion. G44 yields actual 2∈V for every remaining mixed infinite group, full small field when i absent, rank-one mixed i constraint, explicit actual offset parameterization. G45 eliminates entire rational-multiple trace family in all four E7 rows and any H=±ζ^Z preserving or rank-one mixed candidate with those angles; full elliptic curve argument uses standard Mordell-Weil/isogenies/good reduction, exact local arithmetic and executed finite counts. G46 supplies conditional algebraic center/endpoint/radius tests for actual incidences, not automatic field for every endpoint.

No full preservation/circular torus exclusion, no bound on number of material arcs/centers, no proof every E7 field fails, no mixed N1,2 or N3 full closure. In particular explicit G41/R6 family is excluded only for rank-one mixed, not all mixed. With i absent all its actual offset/chords field-valued and 2 anchor, but rank-two compatible affine modules remain; all its recurrent components preserving torus by R6. With i present and rank2, D_s∈K0 or reflecting aligners may leave other offset parameters uncontrolled. No new Hall/semialgebraic search. No claim that group-module parameter conditions suffice for actual flags/geometry or fractional matching. R7/8 topological audit assigned α/δ; no new independent full surface proof or external polygon theorem verification. No web literature research, no Lean build, no priority/publication claim.

Audit priorities: (i) exact slant affine involution and matched S product ZERO over C/V, no use of domain there; (ii) unmatched square factor for all aligners in C/U and actual projection in no-aligner case; (iii) i-absent three-case field proof, especially rotated conjugation-stable U' and δ44 projective chord; (iv) Laurent ideal and actual 2 anchor parameter equivalence; (v) G43 embedding extension fixing unit multiplier/torsion, counts negative h embeddings; (vi) elliptic 2-isogeny descent square-class hom/ker, index and torsion computation; (vii) G46 only actual known common endpoint orbits. Future: use exact offset parameters and T base height in β's field-compatible infinite geometry, use actual circle intersection constraints in α/δ endpoint circuit compression, and try general trace-field arithmetic beyond rational multiple a.

Pinned inputs:
- round-11 synthesis header R5/R6 and assignment §11.
- γ R10 actual live branch blob b1115864e87890fdba93ade0d251dc11d8b47e0d, G38–41, previous Gaussian code replayed.
- δ R10 §§6–7 at e285f3b7868149654dd97f81b39430c50bb73d28 and α R10 §§6–7 at 94ad9ce8b2aa2e3b1eec8358e8f80285de093c4f, angular and actual endpoint/holonomy scope.
- δ R8 δ44–45 at f2bb9b9a874a78986e003cadf5f7901525669499; δ R7 δ39 at 9e98e75f2df2f8af369303699a08709db5fe49fb; δ R9 δ49–51 at 702d360d3b9b874a1329d78c265b706e43ae42c0, earlier actual source reads and integration.
- δ R4 δ20/22 at 7a4425e92067127a8643a79ead60a16546585385, E7 exact modules and partial model.
- γ R5 G17/G19 at 8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84, R6 G23 at 30577cdc303d1c82a3ba872a2709fe9dabff5d0f, actual sections fetched this round; A6/J1/A11/A12/G15 and J6 earlier pins.
- Standard algebra: number-field embeddings, finite-support torsion-free group rings, quadratic norms. Standard elliptic curve facts for G45 only: Mordell-Weil, rational group law, dual 2-isogeny composition, prime-to-p torsion injection at good reduction; explicit calculation given, no database rank reliance.
No worktree, dependency copies, other role/parent/main/CI or prior polygonal project modifications.
