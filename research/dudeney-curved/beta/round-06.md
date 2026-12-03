# β round 06 — an actual unit translation, quantitative torus separation, and a full formal-invariant counterfamily

2026-12-04 JST. Continue existing beta branch under [round-06-synthesis.md](https://github.com/tara-sooo/math/blob/1f182a0fd3e05a166fdaee4f92a3bc458e39644f/research/dudeney-curved/round-06-synthesis.md), §8. Independent ordinary mathematical proofs, no Lean verification. Main model: arbitrary closed Jordan disks, even positive-area boundaries, arbitrary rigid motions.

## 0. Results and scope

This round focuses on the mixed order-3 branch, not odd orders coprime to 3 (already excluded by G17).

**BETA22 (new exact integer-module theorem).** In mirror axes centered at the actual order-3 rotation, write A(z)=ωz or ω²z, B(z)=conj(z)+u+iv, h=√3, τ=ih, R=Z[ω], g=3v/h. The actual translations are exactly

    V=2u R+(g-τu) R.

Every hypothetical order-3 solution necessarily has unique integers α,β such that
    1=αu+βg,  α≡β (mod 2).
In particular the physical unit vector 1 along a triangle side belongs to the ACTUAL V, not just its rational span. This follows from G19's norm/determinant anchors by comparing coefficients and Eisenstein integer congruences modulo 4; no conjectured bound on α,β. We also determine V∩Q(ω) exactly as (1/L)R for an explicit positive integer L derived from gcd(α,β).

**BETA23 (new uniform fractional exclusion).** For every fixed positive rational lattice scale s, on the torus C/(sR) the dihedrally averaged periodized indicators of the side-2 triangle and equal-area square NEVER agree, for any allowed poses, even without reference to unknown pieces. Their L1 distance has a strictly positive minimum δ_s over all poses and square orientations. The nonnegative planar fractional equations imply
    dist(u+iv,sR) >= δ_s² / (48 h C0),
    C0=6(6+4a), a=3^(1/4).
This gives a uniform open exclusion neighborhood of every point of the rational triangular lattice, covering dense as well as discrete motions. δ_s has an exact finite algebraic optimization description; no global search or QE was run. The proof uses smoothing of the OUTER polygon indicators and f3≥0, not regularity or variation of f3.

**BETA24 (explicit quantitative region).** For the square direction D=x-ih/2, x=√(h-3/4), we give a direct bound uniform over EVERY T/S placement (T has horizontal base):
    dist(b,R) > 10^(-44), b=u+iv
is necessary for a planar fractional solution. This coarse but fully explicit bound uses finite lifted edge separation, an algebraic rational-approximation estimate, and a jump disk of radius 10^(-10). No numerical cutoff is assumed.

**BETA25 (exact counterfamily to sufficiency of formal invariants plus corner tests).** For every integer n>=10^44 construct actual dense mixed order-3 parameters with the same fixed square direction D, satisfying:
* full actual A11 support-line orbit and A12 determinant-twisted endpoint-flag equalities for T and S (each target sum separately zero);
* G18/G19 small-span quartic, actual D,Z∈V with |D|²=det(D,Z)=h, and BETA22 actual unit translation;
* all three assigned uniformly forced corner triangles of BETA15 contained in S with mutually disjoint interiors (thus also the earlier pairwise symmetry separation tests).
Nevertheless NO planar nonnegative fractional solution exists for any square placement of this orientation, by BETA24. This is an exact infinite family of parameter examples passing the listed necessary tests, NOT an actual dissection or a claim that full source/target support cover passes. T placement satisfying the corner tests is chosen by a proved terminating exact module approximation.

**BETA26.** Use A19's nonatomic full-support invariant measure on the finite-H recurrent support to derive necessary positive-definite second-moment balance matrices on each recurrent edge. Arbitrary state-dependent quadratic potentials (not only common radial quadratic part as BETA20) can exclude a candidate recurrent graph: nonnegative increments and one nonzero quadratic increment force a regular C1 recurrent subarc, impossible in finite H. Gives exact finite semialgebraic/SDP-type necessary tests for fixed parameters, not a global feasibility characterization.

BETA22–25 do not invoke J3, external polygonal impossibility, or any smoothness. BETA22 uses the already established finite selected straight skeleton, G18/19; BETA23–24 hold for the fractional relaxation alone. BETA26 is conditional on the actual ray and A14/A15/A19 when used to exclude a hypothetical T/S dissection (hence previous external polygon theorem scope). No complete exclusion of order 3, 4 or 6; no actual 3-piece counterexample.

## 1. Model and notational conventions

T has side 2, S side a=3^(1/4), common area h=√3=a². Normalize h1=id, h2=A a nonidentity preserving rotation, h3=B reversing. The canonical half weights I1 give
    f_i >= 0, sum f_i=1_T, sum U_hi f_i=1_S a.e.,
    U_h f(x)=f(h^-1 x).                                (73)
Here we can also work with any nonnegative measurable solution of (73), without assuming Jordan pieces or half-integral values. Each f_i<=1_T and its target density<=1_S a.e. Write D_i=T∩h_i^-1 S for compact admissible sets (not to be confused with a square edge D). BETA15: when (73) feasible, these cover T exactly; unique distinct triangle vertex owners; uniform corner region radius d0=2-√(2h), forced equilateral W_i of side d0, target images contained and pairwise interior-disjoint.

G actual affine group, H linear image, V actual pure translation subgroup, W0=span_Q V, N=closure(V). Order 3 has H={ω^k,ω^k C:k=0,1,2}, C(z)=conj z, after choice of mirror axes. T has a side parallel to mirror axis by J6: some T normal sent to its negative; no half-turn, so reflecting linear axis parallel to a side. Axes of different reflections differ by multiples of π/3, so B's own linear axis is parallel to a T side. Put rotation center at origin and choose that side horizontal, apex above (reverse both axes if necessary). No change of physical scale. A=ω or ω², B=C+b, b=u+iv. ω=(-1+ih)/2, τ=ih=1+2ω. Let R=Z[ω], K=Q(ω), K∩R_real=Q (R_real here denotes real numbers, not the ring R). In what follows use ℝ for real numbers when needed.

The only unresolved order-3 group case after I4/I9/K6 is dense translation closure, u≠0 and v/u notin h Q by G6c. Our algebraic arguments in that class use the actual small-span conditions; the torus estimates are valid for every b whether dense or discrete.

## BETA22. Exact unit anchor from norm and determinant

### 22.1 Cross-check of G17/G18/G19 in physical mirror axes

Read the actual gamma R5 §§2–6 at the pin in §8. G17 assumes odd order coprime to 3, and its independence of 1,h,h/β0 over the small real field does NOT hold for order 3. Thus one cannot transfer that contradiction to n=3. In its notation β0=Im ζ=±h/2. At n=3 small real field B=Q, small space X=Qu+Q(v/h)=Qu+Qg. This agrees with BETA18, including physical side length 2 and no similarity rescaling. G18's x'²=h/|γ|²-β0² k² is the same type of quartic radical after absorbing the factor ±1/2 into rational k.

The relevant endpoint extraction for a square whose directions are unmatched by T and not aligned by reflections has no nonidentity linear aligner in odd order 3: only identity can carry a square unoriented side direction to itself or its perpendicular among rotations. Reflections excluded by BETA18 (they force rational angle) or G18. In actual affine flag orbits, A12 then matches end flags with start flags by actual translations, not reversing stabilizers. One opposite pair yields an actual square edge D∈V. In the oriented support-line invariant A11 for either square normal, positive orbit has one actual outward side and its negative counterpart comes from the opposite side; equality of the separate S signed counts forces an actual translation with projection a along that normal. Thus for the square normal iD/a there is Z∈V with
    |D|²=h,   det(D,Z)=Im(conj(D)Z)=h.                 (74)
The sign of Z may be chosen to give positive det. This checks the G19 anchors without taking a group-ring domain on C/V (which may have torsion). We use exactly the following earlier results: 1∈X, g/u of degree four over Q from BETA18/G18, and (74). There is no inference that V is a lattice merely because D,Z span the plane.

For clarity on BETA18's reflection sign: opposite square sides in one direction contribute the product of two opposite half-edge differences with sign depending on chosen tangent; a perpendicular-swapping reflection swaps the factors with the appropriate orientation signs and its determinant factor makes the contributions reinforce. In surviving order3 cases the actual square slope is not totally real/rational-angle, so this complication is absent in (74). We do not reuse G17's coprime-3 proof to derive an order3 contradiction.

### 22.2 Actual integer module in two generators

The exact mixed module G6c/G15 is
    V=R(1-ζ^-1)b+R conjugate((1-ζ^-1)b)+2uR
for ζ=ω or ω². The first factor is associate in R to π=1-ω, as is its conjugate; conjugate b=2u-b. Hence V=2uR+π b R. Using τ=ih and
    (-ω)π=ω²-ω=-τ,  τπ=-3ω²,
we get (-ω)π b= -τ u+3v/h. Thus, putting g=3v/h,

    V={u(2r-τ k)+g k:r,k∈R}.                         (75)

This proof is exact in the ring, using the unit -ω. It does not allow arbitrary rational multiples of translations. u,g are K-linearly independent because g/u is real irrational and K's real subfield Q. Consequently the two ring coefficients in (75) are unique. By BETA18/G18 there exist unique rationals α,β such that

    1=αu+βg.                                         (76)

We now improve their integrality using (74).

### 22.3 Coefficient comparison and parity

For c,d∈R define the integer skew form
    [c,d]=(2/h) Im(conj(c)d).
In the Z-basis 1,ω this is the usual two-by-two integer determinant, since Im ω=h/2. In particular [1,ω]=1. It is bilinear over Z, and
    [τc,τd]=3[c,d],
    [τc,d]+[c,τd]=0,
    τ≡1 mod 2R.                                      (77)

Write D=u P+g k and Z=u Q+g k', where
    P=2r-τ k, Q=2r'-τ k', r,r',k,k'∈R.
The second equation in (74) reads
    u²[P,Q]+u g([P,k']+[k,Q])+g²[k,k']=2.
On the other hand 2=2(αu+βg)² by (76). Since g/u has degree four over Q, there is no nonzero rational polynomial of degree <=2 vanishing there. Divide by u² and compare coefficients:

    [P,Q]=2α²,
    [P,k']+[k,Q]=4αβ,
    [k,k']=2β².                                      (78)

Since 2α²,2β² are integers and α,β rational, both α,β are integers: a reduced rational denominator squared must divide 2. Next, by (77) the middle left hand expression equals 2([r,k']+[k,r']), so
    [r,k']+[k,r']=2αβ is even.
Expand the first expression:
    [P,Q]=4[r,r']-2([r,τk']+[τk,r'])+3[k,k'].
Since τ≡1 mod2R, the bracket sum in parentheses is even, hence
    2α²=[P,Q]≡3[k,k']=6β² mod 4.
Thus α≡β mod2.

This proves the claimed integral anchor:
    α,β∈Z, α≡β mod2, αu+βg=1.                       (79)
Set k=β and r=(α+τβ)/2∈R in (75), which is legitimate by parity and τ=1+2ω. Then

    1∈V, hence R⊂V.                                  (80)

The exact unit vector here is the physical horizontal side-direction vector of length ONE. It is not a unit created by scaling the center separation. In particular every T side vector of length two belongs to V. This proof uses G19's determinant (not just D's norm) together with small-span degree and the triangle anchor. No bound on the coefficients in (79) is assumed.

### 22.4 Exact intersection with the small cyclotomic field

Let d=gcd(|α|,|β|)>0, α=d A0, β=d B0 with relatively prime integers A0,B0 (one may be zero). Define

    L=d          if A0,B0 both odd,
    L=d/2        if A0,B0 have opposite parity.        (81)

In the latter case d even by (79), so L is a positive integer.

For any z∈K, multiply (76) by z and use K-independence of u,g. Membership z∈V is equivalent by (75) to
    β z∈R,  κ z∈R,  κ=(α+τβ)/2∈R.
We claim the ideal βR+κR=L R. If A0,B0 both odd, (A0+τB0)/2∈R and B0 is coprime to 2 as an integer. The ideal generated by B0 and (A0+τB0)/2 contains A0 by multiplying second generator by 2 and subtracting τB0. Since gcd(A0,B0)=1, it is R. Factoring out d gives dR. If opposite parity, factor out d/2 to obtain ideal generated by 2B0 and A0+τB0. The latter is 1 modulo 2R (as τ≡1 mod2R), and is coprime to B0 because gcd(A0,B0)=1. Explicitly a Bezout relation with 2 exists from A0+τB0≡1 mod2R, and one with B0 from the integer Bezout relation; multiplying the two relations gives one with 2B0. Thus that ideal is R, including zero-generator degeneracies. This proves the claim without needing a general ideal classification.

Since β,κ are multiples of L in R, their conditions on z are implied by Lz∈R; conversely L is an R-linear combination of β,κ, so they imply Lz∈R. Therefore

    V ∩ K = (1/L) R.                                 (82)

In particular the rational horizontal subgroup is exactly (1/L)Z. This identifies a full triangular lattice of actual translations and its precise rational-field intersection. L need not be bounded by this proof. The rank-four group remains potentially dense; we have NOT replaced it by its lattice part.

## BETA23. Uniform torus separation for the nonnegative planar relaxation

Here we no longer use any selected boundary graph, quartic parameter condition or actual group density. A=ω or ω² centered at zero, B=C+b as above, triangle horizontal base. Let s>0 rational, Λ=sR. Its fundamental parallelogram area is s² h/2. All L∈H preserve Λ; B need not have b∈Λ, and we do NOT periodize over the full nondiscrete group.

Let π:C→C/Λ, define periodization and dihedral sum
    Π f(x)=sum_(λ∈Λ) f(x+λ),
    P f=sum_(L∈H) Π U_L f.
All functions used are compactly supported and integrable; the sums are locally finite for bounded support (use representatives zero off support) and integrable on the torus. Norms/integrals on the torus are with unnormalized Lebesgue area, so ∫Π f=∫f. Set
    F=P 1_T-P 1_S.

### 23.1 No equality of averaged outer profiles on this rational lattice

We prove
    F≠0 in L1                                        (83)
for ALL T translations, S translations and S orientations. This is a statement about outer polygon distributions, not an assumption of an actual polygonal dissection or regularity of pieces.

Suppose F=0. Differentiate the periodized indicators distributionally. Polygon derivative is -outward unit normal times arclength on each straight edge. This can be verified by the planar divergence theorem or integration by parts on a polygon, and periodization commutes with it. In each compact plane region only finitely many copies meet. Segments of different unoriented directions intersect in a length-zero set; after projecting to the torus they still intersect in at most countably many points (lift and translate). Thus equality of the vector derivatives implies equality of the signed scalar length measures for each separate unoriented normal direction n, signs + for outward n, - for outward -n. This separation is legitimate even if the whole projected supporting line is dense: we are using the finitely many compact projected segment measures, with null transverse intersections, not invariant averages over lines.

For such a direction, group all eligible projected edges by support offset coset c+n·Λ, using reference n·x=c for their supporting line. These labels are measurable subsets for the signed length measures: on a bounded fundamental parallelogram each class is the countable union of its lifted parallel lines. Each eligible edge lies wholly in one class. Integrating the signed measure over a class gives 2 times an integer from the H-images of T and a times an integer from the H-images of S. Irrational 2/a forces each count zero separately.

Take the additive first moment of the resulting S formal offset sums in ℝ/(n·span_Q Λ). For an original S outward normal n_j with outward offset c_j, each eligible linear image with normal n contributes c_j with sign +; with normal -n it contributes offset -c_j with sign -, again c_j. The number of aligners is the common stabilizer size, doubled if n and -n lie in the same H-orbit. It is constant across all eligible original sides. The eligible sides are an unoriented direction orbit, including both members of each opposite pair. Thus their offset sum, either a or 2a, belongs to n·span_Q Λ, by rational division in that quotient. In particular
    a∈ n·span_Q Λ for every square unit normal n.     (84)
This argument extracts only finite sums, using outer boundaries themselves.

If the square has rational-angle orientation in mirror axes, its normal components lie in a totally real cyclotomic real subfield. Since span_Q Λ=K and K's coordinate components lie in Q(h), (84) would put a in a totally real field containing h. A real embedding sending h to -h extends to a real embedding of that totally real field, contradicting a²=h. Hence rational-angle square orientations impossible under F=0.

All other square directions are unmatched by T under H, and no reflecting linear element carries one square direction to either square direction: the first assertion follows because all T directions and H rotation/reflection axes rational angles, the second because an alignment gives t²=±ζ^k or ±iζ^k for unit square tangent t, making its angle rational. Also no nonidentity preserving rotation in order3 aligns the square direction to itself or its perpendicular. Therefore for reference square tangent d_s, the signed length measure of the two opposite S edges in that direction (identity image only) must vanish on torus, with no T contribution and no other H aligners.

Differentiate that scalar measure along d_s on the torus. Derivative of directed segment measure is endpoint difference (apply to periodic smooth test, use fundamental theorem of calculus along segment). For consecutive S vertices X,X+D,X+D+iD,X+iD we get equality of two-element multisets of endpoint cosets, for the two parallel edges with opposite orientation:
    {X+D, X+iD} = {X, X+D+iD} mod Λ.
For example the coset of X must match X+D or X+iD. Thus D∈Λ or iD∈Λ. But for any λ=s(p+qω)∈Λ, |λ|²=s²(p²-pq+q²) is rational, whereas |D|²=h irrational. Contradiction.

This proves (83), for every rational s, with both generic and rational-angle orientations covered. It uses only distributional outer polygon identities; no assumption that the unknown f_i have finite perimeter or boundary measures. The signed direction separation is precisely why we do not infer (83) just from nonidentical Fourier transforms of arbitrary polygons.

### 23.2 Positive minimum and exact finite algebraic computation description

Let
    δ_s=min ||P1_T-P1_S||_(L1(C/Λ))                   (85)
over T translations, S translations, S unit side direction, T horizontal base/apex above. Centroids may be reduced independently to a fixed closed fundamental parallelogram since H preserves Λ. The parameter set (two closed parallelograms and a unit circle) is compact; translating/rotating a fixed compact polygon continuously changes its indicator in L1 (dominated convergence off null boundary or thin boundary-strip bound). P is bounded in L1 by 6, so the norm is continuous. By (83) the attained minimum δ_s is strictly positive.

This constant has an exact finite algebraic optimization description, if one wants its value or a rational certified lower bound:
* In a bounded fundamental parallelogram, only finitely many lattice-translated H copies of the two polygons can intersect it, uniformly over the compact parameter domain. E.g. bound |λ| by the sum of the maximum norms of points of the parallelogram, rotated centroids and circumradii. In the rational lattice basis this gives an explicit finite integer box.
* On the finite Boolean membership cells of these polygons clipped to the fundamental parallelogram, F is an integer constant. The L1 integral is sum of absolute cell values times cell areas. To compute an atom's area, use finite inclusion-exclusion of convex polygon intersection areas. Every such intersection has vertices among input vertices and pairwise line intersections, with a finite sign/order case distinction, including parallel and coincident boundaries. Shoelace on the cyclically ordered vertices expresses its area by rational functions of coordinates on each case (lower-dimensional intersections area zero).
* All polygon vertices and supporting lines are polynomial/algebraic in centroid coordinates, square unit side components and the fixed algebraic constants a,h,s. Hence the integral graph is semialgebraic (finite branch descriptions); its minimum over this compact semialgebraic set is an algebraic real number, obtainable by real quantifier elimination, e.g. testing the existence of a pose with value <r and isolating the threshold. This is a finite exact reduction with parameter coverage, not a performed QE or an asserted numerical δ_s.

One could also get a terminating certified lower bound by progressively refining finite algebraic pose nets and using uniform L1 continuity with explicit perimeter translation/rotation bounds. We do not need such a numerical procedure for the following direct exclusion theorem. BETA24 provides a fully explicit crude bound in one orientation subfamily.

### 23.3 Smoothing estimate and uniform displacement exclusion

Assume (73), write f=f3 and b=u+iv. Since P is invariant under precomposition by linear H, P U_A=P and P U_C=P. From (73),
    F=P f-P U_B f.
Reindexing H, this is a sum of six differences between a periodized density Π U_L f and a translate of such density by Lb (possibly with C reindexing). More explicitly,
    P U_B f=sum_(L∈H) τ_(Lb) Π U_(LC) f,
where τ_v denotes translation by v on torus, τ_v g(x)=g(x-v).

Let ε=dist(b,Λ), choose λ∈Λ attaining it (lattice closed discrete). Lb≡L(b-λ) on torus, length ε for every L∈H. Let ρ_t be the periodization of the normalized indicator of a planar disk of radius t>0, a convolution kernel of integral 1. Elementary translation estimate for a normalized disk:
    ||ρ_t-τ_v ρ_t||_1 <= 2|v|/t.
Indeed the planar indicator's symmetric difference under a shift is at most perimeter times shift length (by slicing parallel to shift, or distributional derivative), then divide by disk area; periodization does not increase L1 norm. This is valid also for t beyond the torus injectivity radius. By convolution and triangle inequality, using ∫f<=h,

    ||F*ρ_t||_1 <= 12 h ε/t.                          (86)

On the other hand for any polygon K,
    ||1_K-τ_w 1_K||_1 <= perimeter(K)|w|.
This follows e.g. by slicing in direction w: each convex polygon section is an interval, change length <=2|w|, integrated over perpendicular projection length (twice projection width <= perimeter). Apply to every H copy, periodize and average over shifts in disk radius t. With T perimeter 6 and S perimeter 4a,

    ||F-F*ρ_t||_1 <= C0 t, C0=6(6+4a).                 (87)

No regularity or variation estimate for f is used in (87), which is solely an outer polygon estimate. Combining:
    δ_s <= ||F||_1 <= C0 t+12h ε/t   for every t>0.

If ε=0 let t→0, contradiction. For ε>0 choose t=sqrt(12h ε/C0), giving

    dist(b,sR) >= δ_s²/(48 h C0).                      (88)

Thus for EVERY fixed rational lattice scale s, the fractional equations are impossible uniformly in both placements and square orientation when b is sufficiently near sR. This includes neighborhoods of nonzero discrete parameters, not only common fixed points or nearly intrinsic symmetry motions. For a hypothetical actual order3 solution, (82) supplies an especially natural scale s=1/L; (88) also holds for s=1, which by (80) lies in V. The proof does not require Λ⊂V, only H-invariance of Λ. We do not claim a common positive lower bound as s→0; this cannot be inferred from compactness at fixed s.

## BETA24. A fully explicit uniform bound for a fixed genuine quartic square direction

Take
    x=sqrt(h-3/4), D=x-ih/2, |D|=a,
    Λ=R.
Here 19/20<x<1, 5/3<h<7/4, 13/10<a<3/2. The first follows from h>5/3 and h<7/4. The number x has degree four over Q: x²=h-3/4, and x∉Q(h) by the real conjugation h→-h. Its polynomial is
    P0(X)=16X^4+24X²-39.
Thus the normalized square slope -1/(2x) is a legitimate quartic slope of the signature in BETA18 (not an excluded rational angle). It is still impossible under (73) if b is sufficiently close to R, as we now prove with explicit constants.

### 24.1 Parallel edge separation, independent of pose

Choose S with adjacent vectors D,iD (any pose with this unoriented direction pair has this description), and one of its sides E=[X,X+D]. The only parallel segments with this direction among the H-transformed S sides are the two identity-image opposite sides. This also follows from the angle calculation in §24.2 below. No T edge is parallel to them.

We show the distance from E to any OTHER parallel lifted segment of P1_S is greater than 1/(200000000)=5·10^-9, provided it can come within distance 1 of E. It is enough to compare E translated to [0,D] with [0,D]+λ for λ≠0 and [0,D]+iD+λ for λ∈R. If |λ|>5, distance >1 by triangle inequality and a<3/2. We may over-enumerate λ=p+qω with |p|,|q|<=20, which contains all |λ|<=5. Supporting-line distances are respectively
    h/(2a) |p+q(x-1/2)|,
    h/(2a) |2+p+q(x-1/2)|.                            (89)
This is direct det(D,λ) and det(D,iD)=h divided by |D|. To bound a nonzero absolute value in (89), for q=0 it is an integer >=1. For q≠0 use y=1/2-p/q (or with p+2), so the value is |q| |x-y|. If <1, then |y|<2, and P0(y)≠0 for rational y because its equation implies y²=-3/4±h, not a rational nonnegative square. Its rational denominator divides (2|q|)^4, so |P0(y)| >= 1/(2|q|)^4. On [-2,2], |P0'|<=608. Mean value theorem yields
    |q| |x-y| >= 1/(9728 |q|³) >=1/77824000 >10^-8.
Since h/(2a)=a/2>1/2, every nonzero supporting-line distance in (89) is >5·10^-9.

If the first distance is zero, irrational x implies p=q=0, the very same E excluded from comparison. If the second is zero, q=0,p=-2; the segments [0,D] and [0,D]+iD-2 are on the same line, but their tangential displacement magnitude is 2x/a. This exceeds their length a, and the gap (2x-h)/a>1/10 using x>19/20,h<7/4,a<3/2. Thus they too have distance >5·10^-9. This handles the exact support-line translation Z=2; it does not incorrectly infer that distinct supports have positive distance on the whole dense projected infinite line. We use only compact lifted segments.

### 24.2 Uniform angle and finite copy bounds

Write arg D=-θ, with π/6<θ<π/4 since sin θ=a/2. Other possible nonparallel directions among all transformed S and T sides make angle with E whose sine in absolute value is greater than 1/10. Here is an exact check:
* T directions are multiples of π/3 as unoriented lines; nearest angle distance from -θ is at least π/12, so sine >1/10.
* Rotated S side directions differ from -θ by k 2π/3+jπ/2, j=0,1. Modulo π the nonzero differences have sine at least 1/2, and the only zero is k=j=0.
* Reflected S directions differ by 2θ+k2π/3+jπ/2, whose additive terms mod π are multiples of π/6. Now π/3<2θ<π/2. The closest such grid points are π/3,π/2. Using sin2θ=x and cos2θ=(h-3/2)/h, we have
      sin(2θ-π/3)=(x-h+3/2)/2 > 7/20,
      sin(π/2-2θ)=1-3/(2h)>1/10.
  (For the first, use x>19/20 and h<7/4, giving >.35.) All other grid directions are farther in unoriented angle. Hence no reflecting aligner and the stated bound.

Reduce T and S centroids independently to the closed fundamental parallelogram of R spanned by 1,ω (norm at most 2). The circumradii of both polygons are <2, and S's circumradius <1. All points of E have norm <=3. Any lifted polygon side within distance 1 of E has a point of norm <=4; its unshifted H-image point has norm <=4. Thus its lattice shift has norm <=8. In basis 1,ω both integer coefficients then have absolute value <=20 (imaginary gives |q|<=16/h<10; real gives |p|<=8+|q|/2<13). The number of possible sides of all such lifted copies is at most
    M0=6*(3+4)*41²=70602.
This overcount is independent of the two centroids; it includes degenerate intersections and repeated sides, which only make the bound safer.

### 24.3 An uncancelled jump disk and explicit exclusion

Put r0=10^-10. On E, exclude points within r0 of either endpoint (length <=2r0) and within r0 of the infinite supporting lines of each nonparallel side that could come within distance 1 of E. For each such line the excluded interval along E has length <=2r0/|sin angle|<20r0. Total excluded length <=(2+20 M0)r0<a (indeed <1/100, while a>1). Choose an interior point of E outside all those closed intervals.

Its plane disk of radius r0 meets no other parallel segment by §24.1 and no nonparallel side by the line exclusions (sides farther than 1 from E cannot enter). It meets E through its diameter without endpoints. On the two open half-disks the lifted F=P1_T-P1_S is constant integer, with jump of magnitude exactly ONE because the only boundary there is this identity S edge. Therefore at least one half-disk has |F|>=1. Projection of the disk to the torus is injective since 2r0<1, the shortest nonzero lattice length. Hence, uniformly over both placements,

    ||F||_1 >= π r0²/2 > r0²=10^-20.                  (90)

This is a direct quantified lower bound, without evaluation of δ_s or an experimental search. Use (86)–(87) with s=1, fixed D orientation, and C0<72,h<2. Then a planar fractional solution would imply
    dist(b,R) >= ||F||_1²/(48h C0)
                 > 10^-40/(48*2*72)
                 > 10^-44.                           (91)
Thus the explicit region dist(b,R)<=10^-44 is excluded, for EVERY T/S placement with the stated orientations. The very small constant reflects crude finite-copy and algebraic separation bounds; it is not claimed optimal. In particular this is not a statement that any arbitrarily small ratio or any quartic slope is impossible. BETA23 gives the general uniform positive, not numerically evaluated, bound for all orientations.

## BETA25. Exact infinite family passing full actual line/flag and forced corner tests, but not fractional feasibility

We exhibit the new obstruction within the exact arithmetic residual family, rather than merely at parameters already rejected by the field theorem. Let n be any integer >=10^44, and use the same x,D as in BETA24. Put

    u=1/2,
    w_n=1/2+(x-1/2)/(3n),
    v=h w_n,
    b_n=u+iv,
    A=ω, B=C+b_n.                                    (92)

Then b_n approaches 1+ω=1/2+ih/2. All quantities algebraic, u fixed nonzero, w_n irrational, and V from (75) is exactly
    V=R+R G_n, G_n=3w_n-ih/2.
The group has dense translation closure: it contains 1,τ and 2G_n+τ=6w_n real irrational. Integer combinations with 1 are dense horizontally; conjugation by ω supplies a nonparallel dense line, hence plane closure. This also verifies the G6c irrational-ratio criterion directly.

### 25.1 Exact square translations and fields

A direct integer-ring identity gives

    D=n G_n+(n-1)ω-n ∈V, Z=2∈V,
    |D|²=h, Im(conj(D)Z)=h.                           (93)

Indeed real part of nG_n is 3n/2+x-1/2; adding (n-1)ω-n leaves x, and imaginary part becomes -h/2. Thus G19 exact anchors hold. The normalized square slope -1/(2x) and v/(h u)=2w_n generate Q(x) of degree four, containing h; its two embeddings over positive h are real and over negative h nonreal. This verifies the BETA18/G18 field restrictions, not merely density. Enlarged G13 also passes its stated displacement-field restriction: for these rational-angle linear parts F_cyc is totally real, includes h, and x∉F_cyc because x²=h-3/4 negative at a negative-h embedding. F_cyc(x) is quadratic, with no real extension at any such embedding, and b_n's real/imag components generate the required space and ratio. The actual V contains 1 with α=2,β=0 in (79); in fact (82) gives L=1. No claim that a generic quartic parameter passes these arithmetic tests.

### 25.2 Full A11/A12 for the outer polygons

First choose a triangle T_n^0 with base midpoint (1/4,e), e=v/2, apex above, side 2. The three outward unit normals are -i and (±h/2,1/2). Denote their offsets in the form outward n·x=c by c0,c+,c-. They satisfy
    c0=-e,
    c±=(h/2)(1±1/4)+e/2.
A rotates each normal to reference -i by a suitable power, leaving its outward offset unchanged. B sends the negative of an oriented line at reference normal to normal -i with offset -c-v. Consequently the line can be self-reversed in the actual affine G if 2c+v belongs to the actual projection (-i)·V. These conditions hold:
    (2c0+v)/h=0,
    (2c±+v)/h=1±1/4+(3/2)w_n.
The last two are 5/4+3w_n/2 and 3/4+3w_n/2. Actual vectors G_n ω, ω∈V have Im/h values 3w_n/2+1/4 and 1/2 respectively. Adding one or two ω gives exactly the two required values; use their negatives if necessary because projection on -i is negative imaginary part. Thus for EACH actual T supporting line, rotation to reference, B and an actual translation, and inverse rotation provide a map carrying its oriented line to its negative (or the inverse, same condition). Hence every T A11 odd orbit contribution zero individually.

T endpoint-flag sum A12 zero as well: for each side its edge vector is of form 2ω^k or its negative, in R⊂V, so the actual translation carries its start flag to end flag preserving line and orientation. This is equality in the actual determinant-twisted flag quotient, not just in W0.

For S of any centroid with adjacent vectors D,iD, both opposite line pairs satisfy A11: D carries the support lines with normals ±D/a by the needed width a; Z of (93) has projection a on iD/a, giving the other pair's translation. Signs may be reversed. The A12 endpoint-flag contributions also cancel: for the two sides in direction D, translate each start to end along ±D; for the perpendicular pair, with square vertices X,X+D,X+D+iD,X+iD, use translations ±D to match the two end flags with the two start flags across the opposite parallel sides. These transports are actual translations, determinant +, so no twisted-sign ambiguity. Thus both polygon target formal orbit sums vanish separately for A11 and A12. We assert their FULL exterior equalities, not just the necessary existence of a self-reversing side. This still does not construct a matching straight skeleton of actual pieces.

If the whole triangle T_n^0 is translated by any t∈V, these exterior orbit properties persist: actual translation belongs to G and transports all labels equivariantly. This freedom permits the following strong corner check without changing A,B or their modules.

### 25.3 Forced corner triangles fit and are mutually disjoint

By density of V choose an actual t_n∈V so that the translated base midpoint of T_n=T_n^0+t_n is within Euclidean distance 1/1000 of the point (0,-2/5). The choice can be made exactly and deterministically: enumerate the integer coefficient quadruples of R+R G_n by increasing max norm and lexicographic tie-break, choose first with strict algebraic distance inequality. Density proves termination; no numerical search is needed for the existence argument. We do not claim to have executed this enumeration for the astronomically large n. All chosen shifts are algebraic actual translation vectors.

Take S centered at q=(3/4,-2/5) with fixed orientation D,iD. Assign right base vertex of T_n to id, left base vertex to A, and apex to B. To verify containment and nonoverlap, first use the limiting base midpoint (0,-2/5) and b=1+ω. Then the three assigned image vertices are exactly
    Y1=(1,-2/5),
    Y2=(1/2+h/5, 1/5-h/2),
    Y3=(1/2,2/5-h/2).
Their distances to q are all <3/10: first =1/4; for Y2 coordinate differences bounded by 1/10 and 11/40, whose squared sum <9/100; for Y3 coordinate differences <=1/4 and 3/40, also <9/100. Pairwise distances all >3/10: Y1,Y2 have x difference >3/20 and y difference >53/200, using 173/100<h<7/4 (squared inequalities); squared sum >9/100. Y2,Y3 x difference h/5>1/3; Y1,Y3 x difference 1/2. All bounds are strict.

For the actual parameters, the intrinsic vertex shift is <1/1000, and
    |b_n-(1+ω)|=h(x-1/2)/(3n)<1/(3n)<1/1000.
Thus each assigned image vertex differs from its limiting Y_i by <2/1000. Each lies within .302 of q, and pairwise distances >.296. The forced radius d0=2-√(2h) is <7/50=.14: h>173/100 implies √(2h)>93/50 by squaring. Each closed forced W_i and its image is contained in radius-d0 disk about the corresponding vertex. Therefore the three image W_i lie inside the disk of radius .442 about q, which is strictly inside S's incircle (a/2> .65); and they are mutually disjoint because pairwise image vertex distances >.296>2d0. This also ensures the assigned vertices are the unique admissible owners if a source support cover could hold, since D_i diameter <2. Thus all BETA15 forced-triangle containment/disjointness tests, and the pairwise symmetry separation consequences derived from them, pass.

This check uses no assumed shape or area of an unknown actual cut. It does not assert that the remaining source or target admissible sets cover, or that the entire fractional model is feasible.

### 25.4 Impossibility of even a nonnegative fractional partition

For n>=10^44,
    dist(b_n,R)<=h(x-1/2)/(3n)<10^-44.
BETA24 excludes every planar nonnegative fractional solution for these affine maps and this square orientation, regardless of either polygon placement. In particular it excludes the exact T_n,S just constructed, which pass ALL the preceding formal exterior orbit equalities, exact translation anchor, field conditions and forced corner tests.

This supplies a concrete infinite family demonstrating that even the combined small-field/integer and actual exterior line/flag invariants plus uniform forced corners do not suffice. The fractional exclusion uses torus distribution separation, not the already known polygon impossibility, and does not imply that a solution exists outside the excluded neighborhood. n's large threshold is a proved sufficient bound for this explicit family, not an arbitrary search truncation. There may be much stronger or simpler exclusions of some individual instances, e.g. full support masks; we do not assert these instances survive those other tests. This example is not an actual 3-piece Dudeney dissection.

## BETA26. Finite-H actual recurrence: second moments and general quadratic potential certificates

This section incorporates A19's genuine invariant measure rather than assuming an artificial vertex measure or ergodicity. It is complementary to the purely fractional BETA23. It applies to finite H, including all remaining mixed crystallographic cases. For impossibility of a T/S solution we use J3's necessary actual ray and A14/A15/A19, hence the earlier external polygon theorem through J3.

Fix a candidate recurrent phase/orientation state graph of an actual simple infinite fully nonlinear ordinary ray (the finite orientation unfolding of A19; states include phase, piece label and cumulative linear part). Discard finite uses of nonrecurrent edges. Branch affine maps F_e are known isometries x↦L_e x+t_e in intrinsic or unfolded coordinates; in unfolded coordinates L_e=I. For each edge e choose a compact polygonal over-domain K_e containing all actual input occurrences of that edge, as in BETA20: intersect source/target admissible sets pulled back by actual branch map, optionally remove interiors of uniformly forced triangles in both placements, then apply finite orientation-coordinate change. For simplicity use a single convex compact polygon over-domain, e.g. convex hull of any chosen union of cells; this only weakens tests. If it has no interior, the recurring nonlinear support in it impossible by A14. All states have compact support.

A19 supplies an invariant nonatomic measure μ of full support on the actual finite recurrent phase arcs (unfolded if needed). It gives positive measure to every nonempty relatively open arc. We need no arclength, ergodicity, or invariant probability on the whole dense group. At a recurrent edge, a late ordinary occurrence belongs to A14's finite omega-support; its true branch domain is relatively open near it and intersects support in a nondegenerate subarc (even at a support endpoint). Thus every recurrent edge has positive μ-mass, and its input support contains a nonflat subarc. Finite original/support cuts have measure zero by nonatomicity, so ordinary edge domains partition the full measure up to null sets. Actual map preserves μ on these domains.

### 26.1 Necessary exact moment balance

For each edge let
    λ_e=μ(domain e)>0,
    m_e=∫_(domain e) x dμ,
    Q_e=∫_(domain e) x x^T dμ.
For every state q, invariance gives the following equations with outgoing and incoming edge lists:

    Σ_out λ_e = Σ_in λ_e,
    Σ_out m_e = Σ_in (L_e m_e+t_e λ_e),
    Σ_out Q_e = Σ_in (L_e Q_e L_e^T
                       +L_e m_e t_e^T+t_e m_e^T L_e^T
                       +λ_e t_e t_e^T).                (94)

Normalize Σ_e λ_e=1. These are linear equations in the moment unknowns for fixed actual affine parameters. Moreover

    [ Q_e   m_e ]
    [ m_e^T λ_e ]  is positive DEFINITE.               (95)

Indeed its quadratic form for (c,c0) equals ∫(c·x+c0)² dμ. If zero for a nonzero affine form, continuity and full support on a nondegenerate nonflat branch subarc would place that whole arc in a line (or empty set for constant nonzero), impossible. This is stronger than a weak positive-semidefinite moment condition or artificial positive vertex weights with only global radial balance. Each edge's covariance matrix is strictly positive definite after normalization.

If ℓ_j(x)=a_j·x+b_j≥0 define the facets of K_e (nonzero affine forms), then
    a_j·m_e+b_j λ_e>0,
and for every pair of facets, ∫ℓ_j ℓ_k dμ>0, the latter expressed linearly via Q_e,m_e,λ_e. The strict inequalities follow because a branch subarc cannot lie in a line or finite union of lines (Baire or local regularity of line arcs); there exists a relatively open supported interval where both forms strictly positive. Full support gives positive integral. These moment inequalities and (94),(95) form a finite necessary semialgebraic system, equivalently an SDP-type feasibility test with strict constraints. Positive definiteness can be expressed by principal-minor inequalities. The conditions are NOT a sufficient characterization of actual measures or paths.

### 26.2 State-dependent quadratic potential test

Let φ_q(x) be ANY real quadratic polynomial for each state q, with its own symmetric matrix (not common radial coefficient). On a branch e:q→r form quadratic Δ_e(x)=φ_r(F_e x)-φ_q(x). If there is a choice with
    Δ_e>=0 on K_e for all recurrent edges,
    at least one Δ_e is not the zero polynomial,       (96)
then that recurrent graph cannot occur in a finite-H hypothetical solution.

Proof: conservation (94), or directly invariant μ, gives Σ_e∫ Δ_e dμ=0. Under (96) every summand nonnegative, so for an edge with nonzero polynomial its full-supported branch subarc lies in the quadratic zero locus by continuity. A nonzero real polynomial of degree <=2 cannot contain a nondegenerate Jordan arc without containing an open regular C1 subarc of that arc. To see this, classify its singular set by the affine equations ∇P=0. If the zero locus is contained in the singular affine set, this set is a proper line or point (unless P identically zero); a nondegenerate arc contained in a line has straight relative interior. If some nonsingular point lies on the arc, the implicit function theorem makes the local zero set a smooth embedded graph; an injective subarc in that graph contains a relatively open regular C1 portion. If all points were singular, the preceding line/point argument applies. Degree-one and nonzero constant cases included. Thus the branch arc would have a nonempty regular C1 subarc. This contradicts A15 for finite H (no recurrent open regular C1 interval). In contrast BETA20 used only affine increments with zero sets lines, and worked also for infinite H. This extension uses finite H essentially, not a claim that a general conic recurrent arc is impossible in arbitrary H.

For fixed parameters, checking Δ_e>=0 on a convex polygon can be done by finite real algebraic tests: minima occur at a vertex, on an edge at a stationary point of the univariate quadratic (or endpoint), or in interior with ∇Δ_e=0. If the interior critical set has positive dimension the quadratic is constant on it (gradient zero along connecting segment); existence and value can be checked by linear equations/inequalities on that polygon. Or use exact QE directly. Nonzero polynomial coefficients can be normalized by scaling potentials positively (one chosen coefficient ≥1 or ≤-1). Thus (96) is a finite exact semialgebraic exclusion test for each fixed finite candidate graph; no entire quartic parameter search has been performed. The LP BETA20 is a special case when matrices share the scalar radial part. The measure-moment system (94) is an additional way to seek dual obstructions with actual positive-definite covariance, rather than assuming topological dense orbit implies Lebesgue ergodicity.

## 8. Dependencies, verification status and next work

Pinned inputs:
- [Round 6 synthesis](https://github.com/tara-sooo/math/blob/1f182a0fd3e05a166fdaee4f92a3bc458e39644f/research/dudeney-curved/round-06-synthesis.md), M1–M3 and §8 assignment.
- [Own R5](https://github.com/tara-sooo/math/blob/4c4e792c388fbc6ef05d127c6c5b0b0c127f1d9f/research/dudeney-curved/beta/round-05.md), existing branch blob 24841f349cffb156322fd979ed5883663f6cce13 confirmed; BETA18 small rational span/quartic, BETA19/20 actual potentials.
- [Gamma R5](https://github.com/tara-sooo/math/blob/8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84/research/dudeney-curved/gamma/round-05.md), actual G17–19 read and n=3 anchor scope/sign checked. G6c/G15 exact V used and rewritten in (75). No purported extension of G17's independent 1,h,h/β0 argument to n=3.
- [Alpha R3](https://github.com/tara-sooo/math/blob/b732a93a2c5c99fd81260b203d30b4c165ff746c/research/dudeney-curved/alpha/round-03.md), A11/A12 actual affine orbit invariants; [Alpha R4](https://github.com/tara-sooo/math/blob/fe7dab781902060bb5eafc9e2d8073181503f5a4/research/dudeney-curved/alpha/round-04.md), A14/A15; [Alpha R5](https://github.com/tara-sooo/math/blob/94393f560e723e9ca3109179dc625983a10e54f1/research/dudeney-curved/alpha/round-05.md), A19 as integrated in M1. BETA26 uses A19 only for finite H and actual recurrent support. No claim of new independent proof of full A19, assigned α.
- [Own R4](https://github.com/tara-sooo/math/blob/8a70ad2844b59d62a3e6d1ebbfd7b22f13f0d188/research/dudeney-curved/beta/round-04.md), BETA15 uniform corner and symmetry tests.
- Standard elementary Eisenstein arithmetic, finite polygon distribution derivatives, torus periodization/convolution, convex geometry, rational polynomial bounds, weak invariant-measure moment equations and quadratic zero loci. Exploratory local Python linear programming was used to identify a convenient limiting corner assignment and angle calculation; the final family and every claimed bound have exact independent proofs above. No floating-point result is used as a proof, no global search, no execution of the huge-n module enumeration or semialgebraic minimum/QE, no Lean build, no external literature search/priority claim. BETA22–25 independent of external polygon theorem; BETA26 conditional on J3/A14/A15/A19. Main problem remains open.

Audit priorities: (i) exact R-module rewrite and sign of det in (74), coefficient comparison and mod4 parity (77)–(80), exact rational-field intersection (82); (ii) direction-resolved torus derivatives, countable line cosets and rational-angle projection contradiction, endpoint multiset; (iii) smoothing constants and uniformity over poses; (iv) explicit rational polynomial separation, angle/copy counts and jump disk; (v) exact full A11/A12 verification in constructed family, independent dense translation choice for corner checks, scope limited to listed necessary tests; (vi) positive-definite covariance and arbitrary quadratic certificate under finite H.

Remaining: mixed order3 now has ACTUAL lattice anchor R⊂V and precise (82); b must uniformly avoid each rational lattice by (88), in addition to norm/determinant quartic and all actual geometry. α,β and L may be unbounded; no finite denominator cutoff or full order3 closure. The quantitative torus obstruction is effective for fixed rational scale and explicit in one square orientation; cannot assume its separation constant uniform over all scales. Order4/6 not settled here. Next: use the exact lattice part (82) and full-support finite-H recurrence, quotient by that lattice to exploit actual coefficient paths (without conflating dense torus translations with actual orbit), or combine finite cyclic Hall/forced masks with (88) to exclude larger arithmetic families. BETA26 may yield exact graph-specific certificates with quadratic rather than affine increments. The overall curved minimum is still in {3,4}.
