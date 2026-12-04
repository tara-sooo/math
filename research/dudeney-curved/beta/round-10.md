# β round 10 — uniform infinite-angle exclusions by projected moments and approximate crystallographic invariance

2026-12-04 JST. Continue existing beta branch under [round-10-synthesis.md](https://github.com/tara-sooo/math/blob/9f5bff4f438697d285e0332874b411fe800a19af/research/dudeney-curved/round-10-synthesis.md), §9. Exact paper proofs and executed rational constant checks, not Lean-checked.

## 0. Main results and scope

This round no longer searches finite linear groups, which the integrated δ50 theorem excludes in the actual Jordan problem. The new results instead concern **uniform open angular and affine parameter regions, containing genuine algebraic infinite-order motions**, and rule them out already at the planar nonnegative fractional level. The bounds do not assume a negative-h embedding, circularity or the binary-core obstruction.

**BETA41.** Cross-check the P6/BETA40 continuity tools, and the new Q6 rank cases and Q7(a) preserving circularity deduction at their algebraic scope. No gap found in these deductions given their finite-system and even-rank premises. The new fractional proofs below do not depend on δ49–50 or Q6–7.

**BETA42 (explicit global theorem).** In T-centroid coordinates:
(a) If there is a common approximately fixed oriented projection, i.e. a unit n with
    sup_(x∈T,i) |n·(h_i x−x)| ≤ 81/10000,
then the maximum matched mass satisfies M_*≤h−10^(-4), for EVERY translation and square pose subject to this projection condition. In particular for mixed signs, one rotation of angle |θ|≤1/250 radians and a reversing map with fixed-axis unit n, if the two offsets along n have absolute values ≤1/400 and ≤1/200 respectively, the entire class is excluded. No restrictions on perpendicular offsets.
(b) If each actual move is within 10^(-26) of some translation on the whole source triangle, then M_*≤h−10^(-17), uniformly over ALL translations and BOTH polygon poses. In particular all-preserving relative rotations with both |θ_i|≤10^(-27) radians are excluded for every placement and offset, not merely a perturbation of one finite example. The explicit angle constant is extremely conservative; its positivity and uniformity are the point.
Proof: a quantitative corner reachability bound for any near-optimal partial solution; nearly collinear translations use (a); noncollinear translations give a comparison lattice of uniform shortest-vector bound, and an uncancelled triangle-edge jump on a small disk. A periodic Lipschitz tent function yields a strict deficit directly, even for nontranslation actual motions. No actual lattice subgroup assumption. All constants checked with executed Python Fraction arithmetic.

**BETA43.** General approximate torus-invariance inequality for partial fractional partitions. If each actual motion is within ε on T of a map whose linear part belongs to a finite lattice-preserving H0 and whose offset is in the comparison lattice, then
    d=h−M_* ≥ δ/(2|H0|)−sqrt(2h(6+4a) ε),
where δ is the positive outer profile discrepancy on that torus. This is a partial-mass, approximate-motion strengthening of BETA29 (not just closeness of the reversing offset). It applies whether the actual rotation is finite, infinite, algebraic or transcendental.

**BETA44 (all-preserving uniform angular neighborhoods).** For m=4 or 6, there is a positive κ_m and a positive d_m, defined explicitly in terms of the established BETA28 positive torus minima on compact scale intervals, such that for every pair of m-th roots ζ0,η0, not both 1, if the two actual preserving multipliers are within κ_m of them then M_*≤h−d_m for ALL offsets and T/S poses. Together with BETA42 this excludes a full uniform angular neighborhood of every crystallographic pair of preserving linear parts (orders 1,2,3,4,6 as appropriate). Unlike finite-H δ50, these are exclusions at infinite-order angles. The lattice scale varies with the centered offset; small offset is handled separately at fixed scale one. The constants are exact positive algebraic optimization quantities, not numerically evaluated.

**BETA45 (mixed uniform angular/directional neighborhoods).** For m=4 or6 and EVERY fixed nonzero ring vector λ0 in the square/triangular ring, there exist positive κ_(m,λ0), ρ_(m,λ0), d_(m,λ0) such that if the actual preserving multiplier is within κ of any nonidentity m-th root and the centered reversing offset b (in mirror eigenaxes) is within ρ of the line R λ0, then M_*≤h−d. Uniform over ALL triangle/square orientations, positions and offsets satisfying the tube condition. This extends BETA29 from exact finite rotations to actual infinite rotations. No common positive width over all rational directions is asserted. Small offset is included. Explicit compatible algebraic infinite-order examples are given for BETA42/44/45, including rank-one even-torsion preserving H and mixed c-field satisfying the h and negative-conjugate requirements.

These are uniform full-parameter-family exclusions for specified angular regions, not a claim all remaining infinite motion classes are covered. In particular we do not infer full support cover or all actual exterior flag identities from field compatibility. No actual three-piece construction or full solution. The new fractional results use I1 but not the external polygonal theorem. The code checks exact rational margins for the explicit theorem and the general centered bounds; the proof provides the continuous coverage, not a grid computation of all poses. No global QE, numerical evaluation of BETA28 minima, or Lean build.

## 1. Model, notation and BETA41 audit

Let h=√3, a=√h, T a side-2 equilateral triangle, S a side-a square. Arbitrary closed Jordan pieces under three actual isometries h1=id,h2=A,h3=B imply the nonnegative measurable fractional equations by I1, even with positive-area boundaries. We use the partial optimum
    f_i≥0, Σ f_i≤1_T, Σ U_(h_i)f_i≤1_S a.e.,
    M_* = max Σ_i ∫ f_i,
    U_g f(x)=f(g^-1 x), d=h−M_*.
The maximum exists by weak-* compactness in L∞(T)^3 (BETA33); f_i supported in T, both capacity inequalities closed under testing against nonnegative L1 functions. Both deficits have area d. Full fractional feasibility iff d=0. Every proof of a positive d therefore also excludes an actual Jordan dissection.

Write P0=6+4a for sum of polygon perimeters. Circumradii R_T=2/h<6/5 and R_S=a/√2<1. Diameter of S is √(2h)<19/10. Use 5/3<h<7/4 throughout explicit estimates.

### 1.1 P6/BETA40 cross-check

P6 was independently reconstructed in BETA37. Its formal group action may have a kernel; finite Hall labels are counted consistently. Inverse left shifts change coefficients within the original Laurent exponent box. The upper bound J_F/|F| comes from restricting a partial fractional matching to finite labeled graphs; the lower bound J_F/|E_F| from averaging lexicographic finite matchings over source labels at their inverse basepoints. Target reindex g=g_i k uses a common basepoint g^-1 x, so capacity is at most |F|/|E_F|≤1. Thus the uniform Følner error and all-angle continuity concern the FULL planar fractional optimum, not a measurable integral partition. No actual group discreteness is required.

BETA40 was checked again for perturbation across rotation orders: disk smoothing f_i*ρ_R commutes with every orthogonal linear map and translations in the pushforward sense. New target sum differs from old in L1 by ≤2h ε/R, measuring motion displacement on original source T before smoothing. Trimming outside the new T' and then proportional target overflow yields a partial solution with loss ≤Δ+P0 R+2h ε/R. Reverse roles, optimize R; |M_*'−M_*|≤Δ+2√(2hP0 ε). The symmetric displacement bound uses T∪T'. It is valid for both signs and need not use a shared group presentation. No positive global gap follows from continuity alone. Below we instead prove a gap using an invariant comparison test, more direct than relying on continuity at a single finite example.

### 1.2 Q6 and Q7(a) scope check

Read the actual δ50 argument and integrated Q6–7. Given δ49's two-variable finite signed system, fix permissible F-valued nonzero exterior normals, independent rational size bases, and defect columns C=[c_T c_S]. Then for every pair (w,z) satisfying Cz+D(w)=0 the quadratic identity is Q(w)=B(z), B a nondegenerate indefinite binary form. If rank C=2 solve z for every w; rank Q≤2. If C=0, w=0 and arbitrary z impossible. If rank C=1, choose u≠0 in ker C, so B(u)=0. Whenever D(w)∈im C, solutions z+t u all close, forcing polar B(z,u)=0, hence z∈ker C and D(w)=0. Thus im D∩im C=0, rank D≤1; Q vanishes on ker D, and in rank1 D case is a product of a linear coordinate and another linear form. Even rank δ47 excludes rank1 Q. In both cases rank2 Q has rad Q⊂ker D. This uses the universal conditional signed identity, not an unjustified closure solution for all w when C singular.

All preserving: J commutes with all material transports, D(Jw)=J D(w), Q(Jw)=Q(w). Nonzero D has rank2, hence C rank2, and the pulled-back Q is indefinite rank2. But its J-invariant quotient has v,Jv independent, polar-orthogonal, equal nonzero form values, impossible signature(1,1). Thus D=Q=0, and the earlier affine holonomy translation exclusion δ52/A32 gives circular material components. The algebraic deduction uses no anisotropy or negative-h assumption. This confirms the scope of the reallocation: all-preserving remaining branch is circular-only, but is NOT already excluded. The mixed split rank2 alternative also remains, and Q6 does not imply Q=0⇒D=0 there. I have not independently rebuilt the full δ47 surface/even-rank proof or the other Q7 cap classifications in this round; those are assigned α/δ. None of BETA42–45 uses the finite-system premises or the polygonal theorem.

## BETA42. Explicit uniform projection and near-translation exclusions

### 42.1 Quantitative corner bound for partial optimum

This is a small modification of BETA15 suitable for partial solutions, not an assumption of exact covers. Put T centroid at 0 by common translation of the coordinate frame. At each of its three vertices v_j choose closed homothetic equilateral triangle
    W_j=v_j+(ell/2)(T−v_j), ell=1/40.
Each has radius at most ell around v_j and area h ell²/4>10^(-4). Any two points of distinct W_j have distance at least 2−2ell=39/20>diam S. Therefore the admissibility set D_i=T∩h_i^-1 S of each move (diameter≤diam S) meets at most one W_j.

Suppose d<10^(-4), using an optimal partial solution. If some W_j meets no D_i, source deficit on W_j alone is its entire area, contradiction. Hence each W_j meets one distinct D_i, and because three moves/three W_j, all three moves are represented. We need only choose some x_i∈T with h_i x_i∈S for each i, not a fixed owner assignment or disjoint images; the stronger corner conclusion supplies them. In particular x1∈T∩S and square centroid q satisfies
    |q|≤R_T+R_S<11/5,
    |y|<16/5 for every y∈S.
Also in this T-centered frame the affine offset t_i of any h_i has norm ≤|h_i x_i|+|x_i|<22/5. The bound on offsets is not needed in the lattice proof; it is useful for compact parameter ranges. If d≥10^(-4) already, all desired small-deficit exclusions below hold. This avoids assuming that BETA15's exact forced ownership applies to a partial solution.

### 42.2 A uniformly approximately invariant oriented projection

Let n be ANY unit vector and suppose all three moves satisfy
    |n·(h_i x−x)|≤η1=81/10000 for every x∈T.          (122)
This condition is invariant under common coordinate translation (with conjugated affine maps). We prove d≥10^(-4) by assuming d<10^(-4) and using §42.1.

For uniform probability on centered equilateral triangle, projection has mean 0 and variance 1/6 in EVERY direction. Indeed barycentric coordinate moments E λ_i²=1/6 and E λ_i λ_j=1/12 for i≠j follow by integrating on the standard simplex. Since the centroid is zero, E xx^T=(1/12)Σ v_i v_i^T; the three vectors have radius 2/h and angles 2π/3, so the matrix is I/6. For the square, uniform probability has mean q and covariance (a²/12)I=(h/12)I, by elementary product integration and orthogonal invariance. Write μ=n·q. Its full first projected moment is h μ, its full second projected moment h(μ²+h/12), vs source 0 and h/6.

For an optimal partial solution, let r_T,r_S be the nonnegative deficits, each of integral d. Subtract transported first moments. On T the projection absolute bound is R=6/5, on S Y=16/5, and (122) bounds the transported pointwise difference by η1. Thus
    |μ| ≤ η1+(R+Y)d/h.
Subtract second moments: for x∈T and s=n·(h_i x−x),
    |(n·h_i x)²−(n·x)²|≤2R η1+η1².
The two deficits contribute at most (R²+Y²)d. Therefore
    |μ²−(2−h)/12| ≤ 2R η1+η1²+(R²+Y²)d/h.
Together these require
    (2−h)/12
      ≤ [η1+(R+Y)d/h]²+2R η1+η1²+(R²+Y²)d/h.
But using h>5/3, h<7/4, d<1/10000, the right side is strictly less than (2−7/4)/12=1/48 by the exact rational inequality in the companion program. Contradiction.

Hence

    M_* ≤ h−10^(-4)                                   (123)

for ALL motions/poses satisfying (122). The source and target orientations need not be aligned, and the actual maps need not preserve orientation. This is a quantitative version of the invariant-coordinate obstruction: the different isotropic variances of the outer shapes provide a uniform margin independent of n. It is stronger than just asserting no common exact invariant coordinate.

**Explicit mixed infinite-angle band.** Use T-centroid coordinates and let n be the +1 unit eigenaxis of the reversing linear part M (so n·Mx=n·x). Let A=R_θ x+t, B=Mx+b, and choose principal angle with
    |θ|≤1/250, |n·t|≤1/400, |n·b|≤1/200.             (124)
Since ||R_θ−I||≤|θ|, for x∈T we have |n·(Ax−x)|≤(6/5)/250+1/400=73/10000<η1; for B the projection change is n·b. Thus (123) holds for every perpendicular offset, every mirror direction and square pose. Angle width is 0.004 radians, not just infinitesimal. This covers genuine compatible mixed infinite angles (see §7). It is a sufficient exclusion condition, not asserted necessary for actual noncircular cores.

### 42.3 Near translations, reduction to either projection or a well-separated comparison lattice

Suppose there exist translations t1=0,t2,t3 such that
    sup_(x∈T) |h_i x−(x+t_i)|≤ε0=10^(-26).            (125)
We prove the uniform d≥10^(-17). These translations are comparison maps, not assumed to belong to the actual group. In T-centroid coordinates property (125) unchanged by common shift; again assume d<10^(-4) as otherwise done.

Choose the longer of t2,t3 as t_l, the other t_s; if both zero choose any unit n, otherwise take n perpendicular to t_l. Set η=1/125. If |n·t_s|≤η, then every actual projection change ≤η+ε0<η1, so §42.2 contradicts d<10^(-4).

Otherwise t_l,t_s are real-linearly independent. Let Λ=Z t_l+Z t_s, a full discrete lattice in the physical plane. Its shortest nonzero vector has length >η: for any nonzero λ∈Λ, at least one of det(λ,t_l),det(λ,t_s) is a nonzero integer multiple of det(t_l,t_s). Thus
    |λ| |t_l|≥ |det(t_l,t_s)|=|t_l||n·t_s| >η |t_l|.
Here the longer-vector choice is essential, no bound on the actual translation coefficients or on the size of the fundamental domain required. We only use this discrete comparison lattice, never sum over the actual possibly dense V.

### 42.4 A uniform uncancelled jump disk for the comparison lattice

Periodize the outer difference:
    F=Π_Λ(1_T−1_S) on R²/Λ,
    Π_Λ f(x)=Σ_(λ∈Λ) f(x+λ).
On any bounded region the sum is finite because compact polygon supports and discrete lattice.

Choose an original T edge E whose unoriented line direction has angular distance at least π/6 from BOTH S edge directions. Such an edge exists for every S orientation: three T line directions are equally spaced by π/3 modulo π; an open angular neighborhood of radius π/6 of a fixed S line can contain at most one T line. The two S lines therefore cannot cover all three T lines by their open neighborhoods. Other T side lines have angular separation π/3 from E. Consequently every nonparallel boundary segment among all copies of T and S has angle sine relative to E at least 1/2, and all segments parallel to E are T copies with the SAME outward unit normal. The latter is crucial: parallel T copies may coincide or be arbitrarily close, but their signed jumps reinforce.

Bound the number of relevant boundary segments. If a side of T+λ or S+λ can come within distance1 of E, its translated point has norm <R+1 and its unshifted point norm <Y by §42.1. Thus |λ|<R+1+Y<6. Lattice points in disk radius6 are η-separated, so disks of radius η/2 about them have disjoint interiors and fit in disk radius6+η/2. Area comparison bounds their count by
    (12/η+1)²=(1501)².
There are at most M=7(1501)²=15,771,007 relevant sides (3+4 per translate; overcount harmless). No lattice basis with controlled angle assumed beyond shortest-vector estimate.

Put r_d=2·10^(-8). Along E exclude points within r_d of either endpoint and within distance r_d of the infinite supporting lines of all relevant NONPARALLEL sides. Each such line removes an interval of length ≤2 r_d/|sin angle|≤4 r_d. Total excluded length ≤(2+4M)r_d<2=length E (exact code checks). Thus an interior point p of E exists outside these closed intervals. Disk B(p,r_d) meets E through its diameter with no endpoints; no nonparallel side can meet it. Sides farther than1 from E cannot enter. Any parallel T side in the disk has no endpoint there, since its adjacent nonparallel side would enter; its intersection is the full chord of its supporting line. Its polygon's indicator inside the disk is therefore a halfplane indicator of the same orientation as E's, or constant if no boundary. Because all such normal jumps have the same sign, the lifted F in this disk is a monotone integer-valued step function of the normal coordinate, with jump at the central E line of magnitude at least one. If the two values adjacent to the central line are integers differing by at least one, either the entire half-disk on one side has F≥1 a.e. or the entire opposite half-disk has F≤−1 a.e., by monotonicity. Other parallel copies arbitrarily close do not invalidate this conclusion.

Since 2r_d<η, the disk projects injectively into the torus. Choose a ball of radius ρ=r_d/4=5·10^(-9) inside that half-disk, centered at p plus or minus (r_d/2) times the E unit normal. The periodic tent function on the torus
    φ(z)=max(0,ρ−dist_torus(z,π(center)))
has sup norm ρ, is 1-Lipschitz, and has support in the chosen projected ball (up to boundary). Its lift is periodic and 1-Lipschitz in Euclidean distance. Multiply it by −1 if F≤−1 on that ball. We then have
    ∫_(torus) F φ ≥ π ρ³/3,
by integration of the radial tent in the injective ball. This is a direct quantitative dual witness; unlike a global BV estimate it does not require any smoothness of the unknown densities. It works at all lattice scales compatible with the shortest-vector lower bound. No claim that one fixed direction E or one fixed center works for every parameter; their existence has uniform constants and covers all parameters by the preceding packing argument.

### 42.5 Uniform mass deficit even when the actual motions are not translations

Evaluate φ via its periodic lift on the plane. For every i, φ(x+t_i)=φ(x), and (125) gives
    |φ(h_i x)−φ(x)|≤ε0.
Use the actual partial solution and its deficits:
    ∫_(torus) Fφ = ∫_plane (1_T−1_S)φ
      = Σ_i ∫_T f_i(x)[φ(x)−φ(h_i x)]dx + ∫(r_T−r_S)φ.
Thus
    π ρ³/3 ≤ h ε0+2 ρ d.
Since π>3, h<2, the exact constant check ρ³−2ε0>2ρ·10^(-17) proves d>10^(-17). Together with the collinear and large-deficit cases,

    M_* ≤ h−10^(-17) for every instance of (125).       (126)

This is a global explicit near-translation theorem including arbitrary translation offsets, all target poses and actual angles/fields, not a perturbation of one chosen finite configuration. In particular in the T-centroid frame an all-preserving relative pair with principal angles
    |θ_2|, |θ_3| ≤10^(-27) radians
satisfies (125), since sup_(T)|(R_θ−I)x|≤(6/5)|θ|<ε0. All such pairs, including those generating infinite cyclic linear groups with even torsion and compatible fields, are fractionally impossible for all placements and offsets. The width is deliberately very small because of the conservative packing bound, not claimed sharp. The theorem is useful as a uniform boundary exclusion near the translation class; it is not a large-angle global exclusion. See §7 for explicit infinite-order compatible examples.

The program [round-10-certificate.py](https://github.com/tara-sooo/math/blob/1335892aca30269203ecd2e48dd5f8b7dda2a778/research/dudeney-curved/beta/round-10-certificate.py) checks the inequalities in §§42.1–42.5 using exact rational arithmetic only. Its successful execution is reported in §8. The angular covering, moment formulas and monotone jump argument are mathematical proofs, not claims checked by enumerating poses.

## BETA43. Partial-mass approximate torus invariance

This theorem extends BETA29 to perturbed linear parts and partial solutions; it avoids assuming actual H is finite or lattice-preserving.

Take ANY full lattice Λ and finite orthogonal group H0 preserving Λ; write N=|H0|. Choose a common coordinate origin. Define
    P f=Σ_(L∈H0) Π_Λ U_L f,
    F=P(1_T−1_S).
All sums are on compactly supported integrable functions and finite linear H0. Integral/norm on torus use unnormalized Lebesgue area. Suppose for each actual move h_i there is a comparison k_i(x)=L_i x+λ_i, L_i∈H0, λ_i∈Λ, with
    sup_(x∈T)|h_i x−k_i x|≤ε.
Since Λ is H0-invariant, periodization and group reindexing give P U_(k_i)=P exactly. There is no requirement that k_i be in actual G, or that h_i preserve Λ.

Let ρ_t be the periodization of normalized Euclidean disk radius t>0, a torus convolution kernel of integral 1. Its translation difference in L1 is ≤2|w|/t by planar perimeter/area bound and contraction of periodization. For a nonnegative partial f_i, smoothed P U_(h_i) f_i is the finite sum over L of integrals f_i(y)ρ_t(x−L h_i y) dy on the source plane, by Fubini and isometry change of variables. Comparing with k_i gives
    ||[P U_(h_i)f_i−P U_(k_i)f_i]*ρ_t||_1
        ≤2N ε ∫f_i/t.
The two outer deficits have integral d, so their P images have total norm at most 2N d. Using the partial equations and P U_(k_i)=P gives
    ||F*ρ_t||_1 ≤2N d+2N h ε/t.
For either outer polygon K, ||1_K−τ_w 1_K||_1≤perimeter(K)|w| (slice or polygon distribution derivative). Sum over H0, periodize and smooth to get
    ||F−F*ρ_t||_1≤N P0 t.
Thus for every t>0,
    ||F||_1≤2N d+N P0 t+2N h ε/t.
Optimize t (ε=0 take t↓0):
    d ≥ ||F||_1/(2N)−sqrt(2h P0 ε).                  (127)
In particular if ||F||_1≥δ>0 and
    ε≤E(δ)=δ²/(32 N² h P0),
then d≥δ/(4N). This proof is uniform over actual parameters even at collisions of motion words. It uses only comparison invariance and outer perimeters, not the derivative or variation of f_i. It gives the needed joint angle/offset estimate directly; BETA40 could also yield a positive neighborhood from a strict comparison deficit, but (127) is sharper for these comparisons.

## BETA44. Uniform exclusion neighborhoods of all-preserving crystallographic linear pairs

### 44.1 Positive torus constants from BETA28/29

For m∈{4,6}, put ζ_m=exp(2πi/m), R_m=Z[i] or Z[ω] respectively, H_m=<ζ_m,C> dihedral with C complex conjugation, N_m=2m. BETA28 proves: for every real s>0, on Λ=sR_m, the H_m-summed periodized triangle/square outer indicators never agree, for EVERY orientation and centroid of both polygons. The proof covers even half-turn/quarter-turn aligners and shared direction orbits. BETA29 proves the attained minimum δ_m(s) of their L1 difference is positive, and
    δ_m([s_-,s_+])=min_(s∈[s_-,s_+]) δ_m(s)>0
for any compact positive scale interval. These constants use unnormalized sum, same convention as (127). Re-read BETA29 §29.1 at pin; its compactness via fixed scale-normalized torus and L1 polygon continuity is valid for arbitrary scale and orientation. No uniform lower bound as s→0 is assumed.

In an arbitrary proper rotated frame, replace both lattice and dihedral H_m by their rotated images; the same minima apply because both polygon orientations are free in the minimization. This flexibility is useful for preserving motions, where we may freely choose a comparison reflection axis, not necessarily an actual reflection. At algebraic interval endpoints these minima have the finite semialgebraic optimization description of BETA29 (compact parameters, finitely many lifted polygon copies, exact sign cells and shoelace areas), hence are algebraic real numbers. We use their proved positivity and exact definitions; NO numerical evaluation or QE is performed.

Define (for fixed m, N=N_m)
    E_m(δ)=δ²/(32 N² h P0),
    δ1=δ_m(1)>0, E1=E_m(δ1),
    τ=min(1,E1/2)>0.                                (128)

### 44.2 Centered bounds valid for any near-optimal partial solution

Suppose a preserving relative map A has multiplier ζ within 1/4 of a nonidentity m-th root ζ0 (m=4 or6). Then |ζ−1|≥|ζ0−1|−1/4≥3/4. In particular A is a genuine rotation with unique center. Center coordinates there; T centroid now o. If d<10^(-4), §42.1 in translated coordinates gives x1,x2,x3∈T with x1,Ax2,Bx3∈S. Hence
    |(A_lin−I)o|≤|Ax2−x1|+|A_lin(x2−o)|+|x1−o|
        <19/10+2(6/5).
For a plane rotation, ||(A_lin−I)v||=|ζ−1||v||, so |o|<6 and
    |x|<8 for every x∈T.
Write B(x)=L_3 x+b with any orthogonal L_3 (either sign). Then
    |b|≤|Bx3−x1|+|x1|+|x3|<18.                      (129)
The code verifies the constants. These bounds are derived from partial near-optimality, not from assumed full coverage at all parameters. If d≥10^(-4) already we need no bounds on centers. This is why the theorem below holds for ALL offsets/poses, even if their uncentered coordinates are unbounded.

### 44.3 Uniform positive angular neighborhoods, all offsets

Let both h2,h3 preserve orientation, with multipliers ζ,η. Choose ANY m-th roots ζ0,η0 not both 1. If necessary exchange h2,h3 so ζ0≠1. Define
    δ2=δ_m([τ,18])>0,
    E2=E_m(δ2),
    κ_m=min(1/4,E1/16,E2/8)>0,
    d_m=min(10^(-4),δ1/(4N),δ2/(4N))>0.             (130)
We claim

    |ζ−ζ0|, |η−η0| ≤κ_m   ⇒   M_*≤h−d_m             (131)

for EVERY affine offset, square orientation and pair of polygon positions. Here complex difference equals the operator norm difference of the rotation matrices. It is an angular neighborhood in the two-multiplier torus, not a bound on actual rotation order.

Proof. If d≥10^(-4), done. Else center at actual A, write A=ζ z, B=η z+b. Bounds (129) apply. If |b|≤τ, use Λ=R_m and H_m; comparison moves k2=ζ0 z, k3=η0 z (zero offsets). Actual displacement errors on T at most 8κ_m and 8κ_m+τ respectively, hence ≤E1. Since ||F||_1≥δ1, (127) gives d≥δ1/(4N).

If |b|≥τ, use Λ=b R_m (complex multiplication, scale s=|b|∈[τ,18]). Rotate comparison dihedral axes to align b with positive real axis; the two rotation multipliers ζ0,η0 still belong to the comparison H, and b∈Λ. Set k2=ζ0 z, k3=η0 z+b. Both actual errors on T at most 8κ_m≤E2. By scale-uniform δ2, (127) gives d≥δ2/(4N). This exhausts b including zero (overlap at τ harmless). No comparison-lattice collapse at b→0 and no actual lattice group assumption. QED.

Combining (131) for m=4,6 and (126) for both roots equal1 gives a positive uniform neighborhood around every pair of linear parts in a common crystallographic cyclic group of orders 1,2,3,4 or6. In particular one relative rotation may be near a translation (identity linear) while the other is near a nonzero crystallographic angle; the nonidentity one is the map centered in the proof. For the normalized h1=id choice one may also renormalize by any other piece motion (apply its inverse to target, permute the moves) to obtain the same exclusion in relative angle coordinates. This is valid for all actual preserving infinite groups in those neighborhoods, independent of circularity and field embeddings. Pairs approximating roots of order12 not lying together in μ4 or μ6 are NOT covered by this argument.

The angular widths in (130) are strictly positive, with exact algebraic definitions inherited from BETA28/29 compact semialgebraic minima; they have not been numerically evaluated. This is a uniform theorem on whole angular neighborhoods (including all offsets), not an algorithm that assumes a previously unproved global fractional deficit. For explicit numeric width use (126) near (1,1).

## BETA45. Mixed infinite angular neighborhoods of any fixed crystallographic direction

Let actual A be a preserving rotation with multiplier ζ, and B reversing. Choose origin at A's actual center, and orthonormal mirror eigenaxes for B so B(z)=conj z+b. For a nonidentity m-th root ζ0 and fixed λ0∈R_m\{0}, put k=|λ0|. Use δ1,E1,τ from (128), and define
    δ2λ=δ_m([τ/(2k),18/k])>0,
    E2λ=E_m(δ2λ),
    κ_(m,λ0)=min(1/4,E1/8,E2λ/8)>0,
    ρ_(m,λ0)=min(τ/2,E2λ)>0,
    d_(m,λ0)=min(10^(-4),δ1/(4N),δ2λ/(4N))>0.       (132)

The theorem is

    |ζ−ζ0|≤κ_(m,λ0), dist(b,R λ0)≤ρ_(m,λ0)
           ⇒ M_*≤h−d_(m,λ0).                        (133)

Here R λ0 denotes the real line through λ0 in the mirror-axis coordinate plane (not the ring R_m); no restriction on the triangle's relative direction to the mirror. As before if d≥10^(-4), done. Otherwise the near-optimal partial corner argument and |ζ−1|≥3/4 yield (129).

If |b|≤τ, use Λ=R_m,H_m and comparisons ζ0 z,Cz. Errors ≤8κ and |b|, hence ≤E1; (127) yields d≥δ1/(4N). If |b|≥τ, let b0 be the orthogonal projection of b onto the fixed line. Since dist≤ρ≤τ/2, its length at least |b|−ρ≥τ/2 and at most18. Thus b0=±s λ0 with s∈[τ/(2k),18/k]. The full comparison lattice Λ=sR_m is H_m-invariant in the actual mirror axes, and b0∈Λ. Choose k2=ζ0 z, k3=Cz+b0. Errors ≤8κ and dist(b,line), hence ≤E2λ. Apply (127) with δ2λ. QED.

This extends the fixed-direction exclusion BETA29 to actual infinite rotation multipliers, arbitrary algebraic/no-negative-h mirror fields and all poses. It covers the full interval of rotations in a specified neighborhood of each nonidentity m-th root, combined with a uniform positive-width offset-direction tube; not just pointwise continuity at a chosen finite configuration. For each finite set of fixed λ0 one may take minima of the positive widths/deficits. There is no claim of common positive width over all rational directions (they are dense, and the scale intervals can approach zero). No restriction that actual offset be commensurable: in fact the theorem excludes noncommensurable offsets near each fixed line too. In contrast BETA29's original theorem only used exact finite rotation angles. All constants in (132) have the same exact finite semialgebraic descriptions as (130) and are not numerically computed.

## 7. Actual infinite algebraic families within the exclusion regions

The following examples certify that the new angular statements intersect genuine remaining arithmetic types, rather than being empty on those types. They verify the specified linear fields, torsion and actual dense translations. They do NOT claim all actual A11/A12, square support or finite material conditions hold. The fractional exclusions themselves are independent of those additional conditions and of Q7's circularity. In particular these are not dissection counterexamples.

### 7.1 All-preserving, rank one and even torsion near identity

For any rational r∈(0,10^(-30)], put
    ζ_r=(1−h r²+2 i a r)/(1+h r²),
    α=arg ζ_r=2 arctan(a r)>0.
It is unit. Its real part c_r∈Q(h) has negative-h conjugate (1+h r²)/(1−h r²)>1. Therefore ζ_r is not a root of unity (the conjugates of a root-of-unity real part are all real in [-1,1]). Also h=(1−c_r)/(r²(1+c_r)), so c_r generates Q(h); the imaginary part is a times a nonzero rational expression in h. Physical real rotation field Q(h,Re ζ_r,Im ζ_r)=Q(a).

Choose integer k nearest π/α, and set η_r=−ζ_r^k. Then |ζ_r−1|≤α≤2a r<4r and |η_r−1|≤|kα−π|≤α/2<2r, both <10^(-27). The group generated by ζ_r,η_r is exactly <ζ_r,−1>≅Z⊕C2, satisfying the rank-one/even-torsion necessary pattern K3. Both matrices have entries in Q(a), h=a² there (compatible with δ44). Any rotations A=ζ_r z and B=η_r z+b with b≠0 have dense-plane actual translations: commutator translation is (ζ_r−1)b≠0; conjugating by A supplies all ζ_r^j multiples, dense on a positive-radius circle. Closed translation subgroup containing this circle contains its differences (the entire disk of radius twice that radius), hence all R². This does not confuse group closure with exact words. The proof of infinite order is exact, not a numerical angle approximation. No huge exponent is enumerated; existence of k is elementary integer rounding, all bounds verified for the whole rational r interval.

Thus for arbitrary b≠0 and all T/S placements this infinite algebraic family is excluded by (126), with uniform positive mass gap. Although the angle window is tiny, the theorem covers all offsets/poses, not a small ball near one finite dissection candidate. The example has no h-negative real embedding because h=a². No full actual line/flag invariant verification claimed.

### 7.2 All-preserving rank-one/even torsion near nonzero crystallographic roots

Let ζ=i ζ_r and η=−ζ for positive rational r sufficiently small. Then ζ infinite (otherwise ζ_r=i^-1 ζ root of unity), η/ζ=−1 and H=<ζ,−1> rank one with even torsion. Field is again Q(a) because multiplying by i permutes signed real/imag components. Multipliers approach the pair (i,−i); for all rational 0<r≤min(10^(-30),κ_4/4) they are in (131). The same commutator density proof holds for centered A and B offset b≠0. Every such pair, all offsets and poses, is fractionally excluded with the uniform gap d_4. The threshold using κ_4 is exact positive but not numerically evaluated.

### 7.3 Mixed explicit projection band, compatible field and side alignment

Take the same ζ_r with rational 0<r≤1/1000. Then α<4r≤1/250. Use horizontal T side in physical triangle-side axes, with T centered at its centroid, B's linear part C=conjugation. This satisfies the necessary mixed infinite reflection-direction relation m_ref=ω^j ζ^(-k) by j=k=0; h∈Q(c_r) as computed above, the h-negative conjugate of c_r exceeds1, and the physical real field is Q(a) with h=a². The mixed infinite necessary field restriction from δ39/δ45 is therefore satisfied. If needed take square horizontal (unit normals and actual side vectors in K); no assumption of actual noncircularity.

Choose t,b with |Re t|≤1/400 and 0<|Re b|≤1/200, other coordinates entirely arbitrary. A=ζ_r z+t, B=Cz+b. B² is nonzero horizontal translation 2 Re b, and conjugating by A yields its dense rotated orbit, hence dense actual translation closure. By (124) every such instance is excluded with d≥10^(-4) uniformly over all vertical offsets and square poses. This explicit mixed angle window is much larger than the all-preserving near-identity packing constant. It is not a proof that the excluded instances pass corner support or actual exterior flags; it is an exclusion of the ENTIRE parameter band, including every instance that might meet those further necessary constraints.

### 7.4 Mixed near order6, compatible c-field

Use m=6, λ0=1 and ζ0=exp(iπ/3) in (133). Choose a rational q0 close to a−1/2 so that c=a−q0∈(−1,1) is sufficiently close to 1/2, and take ζ=c+i√(1−c²) with positive imaginary part. Because a has degree four and nonreal conjugates, c has nonreal conjugates, cannot be a root-of-unity real part, and h∈Q(c)=Q(a). Every h-negative embedding of Q(c) is nonreal; the actual real K=Q(h,c,sinθ) contains a. Thus the necessary h-field/negative-h conjugate conditions for mixed infinite hold. In particular no physical negative-h real embedding is possible. The set of rational q0 in the positive-radius neighborhood giving |ζ−ζ0|≤κ_(6,1) is infinite by continuity (an actual interval, not assumed rational rotation angles). Choose horizontal T side and B linear C as in §7.3, center A at origin. For arbitrary offsets b with Re b≠0 and |Im b|≤ρ_(6,1), B² and conjugation by A give dense actual V, including irrational ratios if desired. All T/S positions are excluded by (133). The offset line width and angular bound are proved positive, not numerically instantiated. No full A11/A12 or actual dissection geometry claim.

## 8. Executed checks, sources and remaining cases

### 8.1 Exact code and coverage

Companion [round-10-certificate.py](https://github.com/tara-sooo/math/blob/1335892aca30269203ecd2e48dd5f8b7dda2a778/research/dudeney-curved/beta/round-10-certificate.py) executed locally with Python 3, using standard-library Fraction only; exit 0. Output:

    Corner coverage and uniform nearly collinear moment contradiction: PASS
    Explicit mixed infinite-angle projection band: PASS
    Noncollinear lattice packing, jump disk and strict mass gap: PASS
    Centered pose and affine offset bounds: PASS
    Compatible infinite-angle example inequalities: PASS
    ALL EXACT RATIONAL CONSTANT CHECKS PASSED

Executed file 2614 bytes, SHA256 e44dd5becc18551356358492fecbb2aa623113083d66a87645a7c1b03fed682f, Git blob 54f60cd65473f9af127229019f8d6cf3489455ba. It is the exact file committed to beta branch at 1335892aca30269203ecd2e48dd5f8b7dda2a778; remote readback text and executed blob both match. Reproduce with "python3 round-10-certificate.py" (without -O).

The code checks the rational constant inequalities, not symbolic verification of the paper lemmas, and does not sample polygon poses. The universal coverage is by the mathematical corner argument, moment formula and exhaustive geometric dichotomy (nearly parallel vs full lattice), and for (131)/(133) by the small/large centered offset split and compact-scale BETA28 minima. All inequalities apply on their entire explicitly specified continuous parameter classes. No computation of δ_m minima or global Hall enumeration claimed. The prior BETA38 full-cover example was not used or rerun this round; unlike a perturbation of that single example, BETA42/44/45 give uniform regions over all admissible positions/offsets (or all within specified projection/tube restrictions). We intentionally switched to analytic uniform certificates, rather than blind finite-order sampling after δ50.

### 8.2 Pinned dependencies

- [Round 10 synthesis](https://github.com/tara-sooo/math/blob/9f5bff4f438697d285e0332874b411fe800a19af/research/dudeney-curved/round-10-synthesis.md), Q2/Q4/Q6/Q7, §9 assignment. Finite group exclusion retained from δ50, not re-proved here.
- [Own R9](https://github.com/tara-sooo/math/blob/116cca2245f77b49adaf811609d6c3e2bc92013c/research/dudeney-curved/beta/round-09.md), existing branch blob a4e3ddc1aa2b128dd1c50a9275d1b52a42ebc07d confirmed; BETA37 P6 audit, BETA39 finite Hall and BETA40 stability. Own R8 BETA33/34 [f3d69fdf8d2770bd6ef801365e283bd2426d04e4](https://github.com/tara-sooo/math/blob/f3d69fdf8d2770bd6ef801365e283bd2426d04e4/research/dudeney-curved/beta/round-08.md) full partial optimum and Hall characterization.
- [Own R7](https://github.com/tara-sooo/math/blob/07e3afbe3b03e7b39ca9698d2628b830f000b08d/research/dudeney-curved/beta/round-07.md), BETA28 arbitrary-scale dihedral torus noncoincidence and BETA29 compact-scale positivity/semialgebraic minima. BETA43–45 use these theorems as stated; BETA42 independent of BETA28 (simple unaveraged lattice jump).
- [Own R4](https://github.com/tara-sooo/math/blob/8a70ad2844b59d62a3e6d1ebbfd7b22f13f0d188/research/dudeney-curved/beta/round-04.md), BETA15 forced corner setup; new §42.1 quantitative partial variant proved here, no use of exact ownership for partial densities. I1 canonical half-weight identity retained. K3/G16 preserving rank-one even torsion and δ39/45 mixed cosine-field constraints used only to identify compatible examples, not for the fractional contradictions.
- [Delta R9](https://github.com/tara-sooo/math/blob/702d360d3b9b874a1329d78c265b706e43ae42c0/research/dudeney-curved/delta/round-09.md), actual δ50 and δ51 relevant sections read. Q6/7(a) algebra checked conditional on earlier finite-system/even-rank statements, not independent reconstruction of entire surface theorem. No other R10 role results used.
- Elementary covariance computation, determinant lower bound for shortest lattice vector, packing, polygon direction geometry, periodic tent dual test, disk smoothing, positive compact torus minima and root-of-unity elementary conjugation. No external literature search/priority claim, no Lean or new external polygon theorem build. All BETA42–45 fractional proofs independent of external polygonal impossibility and Jordan topology; J3/external I6 relevant to the prior integrated actual finite-H theorem, not to new exclusions.

### 8.3 Audit points and residual work

Audit (i) partial corner bounds with diameter and exact wedge area; (ii) projection variance comparison including means and both deficits; (iii) lattice shortest-vector proof for arbitrary comparison offsets, direction selection at angular distance exactly π/6, packing count and same-normal parallel jump (no assertion of separation of all parallel copies); (iv) tent torus integral and periodic dual deficit under approximate translations; (v) approximate group invariance with comparison maps, smoothed target difference and normalization N; (vi) scale intervals and rotation-centering bounds, small b treated separately; (vii) infinite algebraic unit/conjugation and exact even torsion, actual dense translations. Numerical inequalities have executed exact rational checks. New widths near nonzero crystallographic roots are positive algebraic definitions, not evaluated numbers.

All finite H actual cases remain closed by δ50 as integrated. The new results exclude specified whole angular/projection/direction regions in both preserving and mixed algebraic infinite families, but do NOT cover all angles or offsets. The explicit all-preserving near-identity angular constant is very small; no claim it is optimal or that it substantially reduces the entire global parameter space by measure. The mixed projection band has an explicit larger angular width; all-preserving near finite crystallographic pairs and mixed near finite angles/fixed offset lines give additional exact positive neighborhoods. General infinite linear groups outside them, circular center networks and the unique possible split rank2 noncircular component remain. No progress claiming full exclusion of circular-only groups or all compatible fields. Further work: combine these uniform boundary exclusions with γ's actual module and circle-angle restrictions, or prove a large-angle fractional obstruction using actual material center networks. A finite Hall search is still valid by P6, but compactness alone does not guarantee all its instances fail. Main minimum remains in {3,4}. No other role/parent/main branch changes.
