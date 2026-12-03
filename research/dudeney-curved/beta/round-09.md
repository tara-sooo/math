# β round 09 — exact full-cover counterfamily, minimal orbit Hall witnesses, and quantitative stability

2026-12-04 JST. Continue existing beta branch under [round-09-synthesis.md](https://github.com/tara-sooo/math/blob/949e9b93f213624929513047abe586869ebe1aea/research/dudeney-curved/round-09-synthesis.md), §8. Exact mathematical proofs and an executed algebraic certificate. No Lean check.

## 0. Results and scope

**BETA37.** Independent audit of P6 universal all-angle/both-sign finite orbit matching approximation. The formal Laurent-polynomial action, inverse left multiplications, boundary fractions, label multiplicities, and matching normalization check out. In particular no fixed-order, physical lattice, or injective evaluation is required. This audit is independent of δ42–44; it does not reprove the surface theorem.

**BETA38 (main new computational/geometric result).** Construct a six-real-parameter compact family of mixed order-6 motions and square poses with the following properties:
* BOTH full closed support covers hold, not merely the vertex availability conditions:
  T ⊂ S ∪ A^-1 S ∪ B^-1 S and S ⊂ T ∪ AT ∪ BT.
* The three uniformly forced corner triangles of BETA15 are all contained in their assigned target square and mutually disjoint.
* Nevertheless every instance in the family violates a four-target Hall condition with exactly three eligible source neighbors. Each proper subset of this witness passes its own Hall test. On a disk of radius 1/50 the same incidence pattern holds; the four target image disks are disjoint. Thus the exact partial optimum obeys
      M_* ≤ h − π/2500
  throughout the compact family.
* For every rational mirror parameter in the interval, the physical linear field is exactly Q(a), where a=3^(1/4), so it satisfies the δ44 norm and projective square direction conditions and has no negative-h real embedding. For rational translation parameters in the stated balls, the actual pure translations have dense plane closure; the whole family is fractionally excluded even at nonrational parameters. The rational-mirror family is unaligned, hence not an already closed N6 class.

This is a strict advance beyond the R8 BETA35 example, which did not meet the full support covers. All cover claims are checked by 64+27 exact halfplane clipping cases in Q(a) with a distinguished real embedding, INCLUDING equality on boundary lines; no numerical coverage tolerance. The entire parameter region is covered by the same conservative halfplane inequalities, not by finite sampling. The executed Python standard-library certificate is [round-09-certificate.py](https://github.com/tara-sooo/math/blob/d056c4072ffa5b0a476037a96e1f9c5a6f4184fb/research/dudeney-curved/beta/round-09-certificate.py), blob 31695c919484f9feea3a518b6193db7f6a7dd321, identical to the file actually executed (exit 0; all assertions pass). We do NOT assert exact A11/A12 exterior orbit identities or all earlier algebraic invariants for this family. We do NOT claim all smaller Hall sets in the entire orbit graph pass, only all proper subsets of the particular four-target witness. No full order-6 exclusion or actual dissection.

**BETA39.** Structural reduction of finite Hall certificates: an inclusion-minimal deficient target set is connected through its active neighbors, has deficiency exactly one, every neighbor has degree at least two, and its cycle rank equals the number of degree-three source neighbors. In the acyclic case it is a finite tree obstruction detectable by forced-leaf peeling, of which BETA38 is a path example. Strict generic-point witnesses can be thickened into disks, and disjoint target images yield the full local area deficit rather than the weaker deficit divided by the number of labels. This supplies an exact reduced adaptive test family, no bound on the size of minimal witnesses.

**BETA40.** Direct quantitative stability of the full fractional optimum, for arbitrary plane isometries, both signs, all angles and poses, independent of any group/amenability argument. If all three motions move each point of the source supports by at most ε when perturbed, and the source/target polygons change by total symmetric-difference area Δ, then
      |M_*'−M_*| ≤ Δ + 2 sqrt(2 h (6+4a) ε).
Proof smooth an optimal fractional density by an isotropic disk kernel, then explicitly trim source and target capacities. This gives an elementary certified radius around ANY exact finite matching deficit (or other mass gap), even across rotation orders or group collisions. It improves P6's qualitative continuity to a usable uniform modulus, without the enormous universal Følner boxes. It does not show a positive global deficit.

BETA37–40 concern the nonnegative fractional relaxation; no boundary smoothness, actual recurrent arc assumptions, external polygon impossibility or δ44 proof used in their contradictions. δ44 only motivates the choice of compatible linear fields. Main minimum still in {3,4}.

## 1. Model and prior results

Set h=√3, a=√h, T the side-2 equilateral triangle and S the side-a square. Arbitrary Jordan pieces with exact covers and disjoint interiors under three motions h_i. Canonical half-boundary weights I1 imply the planar fractional equations, even with positive-area boundaries,

    f_i ≥ 0, Σ f_i = 1_T, Σ U_(h_i) f_i = 1_S a.e.,
    U_g f(x)=f(g^-1 x).

Normalize h1=id. The partial optimum M_* is maximum Σ∫f_i with both equalities replaced by ≤. Weak-* compactness of the bounded L∞ order constraints on T and continuity of the integral ensure attainment. Since both outer areas equal h, M_*=h iff the full fractional equations are feasible.

BETA15: for any full fractional solution, T must be covered by the three h_i^-1 S, S by the three h_i T, and each T vertex has a distinct unique eligible owner because diam S<2. Forced closed corner triangles W_i=v_i+(d0/2)(T−v_i), d0=2−√(2h), must have images in S with pairwise disjoint interiors. These conditions do not imply full fractional feasibility, as the new exact family will show.

BETA33: for a countable group action Γ containing the moves, finite target labels F, source labels E_F=∪ h_i^-1 F, maximum finite active bipartite matching M_F(x), J_F=∫M_F:
    J_F/|E_F| ≤ M_* ≤ J_F/|F|.
With left Følner boxes for the three moves this gives exact full fractional Hall characterization. BETA34 gives small fixed finite-order formal boxes. P6 extends this to all angles and both determinant patterns.

## BETA37. Independent audit of P6

Read P6 in the pinned R9 synthesis and rechecked BETA33–34 in own R8. We use the same affine convention (v,L) acts by Lx+v. Every formal element is uniquely L t_w with intrinsic translation w BEFORE linear L. Left multiplying by g_i^-1=(v_i,L_i)^-1 gives
    g_i^-1 L t_w = L_i^-1 L t_(w−L^-1 v_i).
The intrinsic translation update is the only shift to a lamp coefficient. This verifies the sign and position of the shift in both P6 constructions.

Both preserving: R=Z[X^±1,Y^±1], Γ=R²⋊Z², formal rotations X,Y, offsets e1,e2. Evaluation of w=(p,q) as p(ζ,η)b2+q(ζ,η)b3 is equivariant under all monomial rotations, and evaluation is a homomorphism even if some ζ,η or offsets are dependent. On F_(N,M), L=X^kY^l with |k|,|l|≤N, coefficients of both polynomials in exponent box [-N,N]^2 have independent range [-M,M]. For g2^-1, k decreases by1 (linear boundary fraction 1/(2N+1)); in w exactly one coefficient in first polynomial at exponent (-k,-l) decreases by1 (conditional fraction 1/(2M+1)). Same for g3^-1 with second polynomial and l shift. Exponents of modified coefficient lie in the existing support box because the ORIGINAL L determines them; no need enlarge the support as the new L changes. Taking union bound and injectivity gives |E_F|/|F|≤1+2/(2N+1)+2/(2M+1).

Mixed: choose orthonormal axes where reversing linear part C is conjugation. R=Z[X^±1], Γ=R^4⋊(Z⋊{I,C}), C X C=X^-1. Evaluate coordinates p2,q2,p3,q3 by Σ(u_j p_j(ζ)+i v_j q_j(ζ)). C acts by formal X↦X^-1 and changes signs on q coordinates, exactly commuting with evaluation. Formal moves offsets e_pj+e_qj with linear X for g2, C for g3. L=X^k C^s, |k|≤N. Inverse left rotation shifts k by−1; reflection flips k and toggles s, remaining inside box. Each inverse changes exactly two signed coefficients in distinct component polynomials, exponents ±k inside support. For each fixed L the conditional probability of coefficient-boundary escape is at most 2/(2M+1) per move. Hence |E_F|/|F|≤1+1/(2N+1)+4/(2M+1). The stated cardinalities include all zero coefficients and all L, not actual distinct geometric maps.

The BETA33 finite graph uses LABELS g∈F and k∈E_F. Fractional weights f_i(kx) are assigned to edges g=g_i k, so even nonfaithful specialization is consistent. Restriction of a global partial solution gives J_F/|F| upper bound by finite matching integrality. For lower bound, select a measurable lexicographic maximum matching at each x. Average over k∈E_F evaluated at k^-1 y. Source capacity ≤1; target reindex g=g_i k uses common basepoint g^-1 y for all incoming edges, hence capacity ≤|F|/|E_F|≤1. Integral mass exactly J_F/|E_F|. The normalization is correct. Thus gap ≤h(1−|F|/|E_F|)≤h ε/(1+ε). Both P6 explicit ε tend to zero with N,M, uniformly over ALL geometric parameters. Hall necessity, finite-subset Hall theorem and weak-* attainment give sufficiency. No infinite measurable matching is selected. Membership-bit variation gives L1 continuity of each J_F for finite F; uniform error gives continuity of M_*.

The all-angle statement is valid even if A's angle passes through zero or another rational angle, because no centered frame is necessary. At fixed reflection parity a continuous local choice of eigenaxis is sufficient for continuity in physical parameters. P6 passes this independent audit; fixed-order BETA34 boxes are still much smaller. This is not an independent audit of δ42–44 or the entire historical theorem ledger.

## BETA38. A full-support-cover family in a compatible field, excluded by four-target Hall

### 38.1 Exact affine parameters and family

Use triangle-side Cartesian axes:
    L=(-1,0), R=(1,0), C=(0,h), T=conv(L,R,C).
Write
    A0 = [[1/2,−h/2],[h/2,1/2]],
    p(r)=(1−h r²)/(1+h r²),
    s(r)=2a r/(1+h r²),
    M(r)=[[p(r),s(r)],[s(r),−p(r)]].
Then p²+s²=1, M orthogonal reflection matrix. Let A(x)=A0 x+t, B(x)=M(r)x+b. Square axis-aligned with bottom on y=0 and center (q_x,a/2).

Central values (all terminating decimals exact rationals):
    r0=.31,
    t0=(-.2766,.3325),
    b0=(-1.1087,1.3326),
    q_x0=−.4243.

Set e=1/10000. Consider the following entire compact family, including nonalgebraic parameter choices:
    |r−r0|≤e/100,
    ||t−t0||≤e/2,
    ||b−b0||≤e/2,
    |q_x−q_x0|≤e.                                    (118)
Dimension six over the real numbers (two t, two b, one r, one q_x), with square angle and height fixed. The latter is intentional: bottom-edge coincidence with the T base is used in exact cover. No claim of a full open ball in the unconstrained rotation/pose space satisfying cover. The Hall failure itself is strict and persists more generally in a small full parameter neighborhood, but we certify all conditions only on (118).

For rational r in this interval, the actual REAL linear field K=Q(h,entries A0,M(r)) is Q(a), since s(r)=a times a nonzero rational expression in h, and all entries lie in Q(a). Thus h=a² a sum of K-squares, and actual unit square normals belong to K² with actual edge vectors in K², satisfying δ44's field conclusions. No real embedding sends h to −h. Also s(r)∉ the field of totally real algebraic numbers: if it were, dividing by the nonzero totally real factor 2r/(1+h r²) would put a there, impossible by irreducible X^4−3. Every rational-angle mirror matrix has totally real entries, so this mirror is not rational-angle relative to T. Since order6 rotations have reflection-axis shifts multiples of π/6, no linear reflection is parallel or perpendicular to a T side. This is genuinely unaligned, and outside the formerly excluded negative-h class, without requiring any claim that it passes actual A11/A12. P7/G32 address quarter-turn orders, not these order6 examples; no transfer of their formulas is assumed.

### 38.2 A finite exact full-cover criterion

For full-dimensional compact convex polygon P and finitely many closed convex polygons P_j described by halfplanes n·x≤c, one has
    P⊂∪_j P_j
iff for every selection of ONE inequality (n_j,c_j) from each P_j the intersection
    P ∩ ∩_j {x:n_j·x≥c_j}
has area zero, PROVIDED the forward implication is interpreted with nondegenerate defining normals and P full-dimensional.
We only need the sufficiency direction, proved as follows: if x∈P outside every closed P_j, choose one strictly violated inequality for each. The strict violations persist in a relatively open neighborhood in P, which has positive area because P is a full-dimensional convex polygon. This contradicts that choice's closed intersection area zero. Conversely if P covered, any point in such closed intersection has equality in at least one selected inequality, else it lies outside all P_j; a finite union of lines has area zero. Degenerate clip outputs (segment or point) are permitted. This avoids the false inference that every target vertex individually in the union ensures cover of interior.

We execute this criterion on conservative polygons that work simultaneously for every instance (118). Let l=q_x0−a/2, R_s=q_x0+a/2 (R_s not triangle vertex R). Let
    S0_inner=[l+e,R_s−e]×[0,a],
    S1_inner=[l+2e,R_s−2e]×[e,a−e],
    S_outer =[l−e,R_s+e]×[0,a].
Use central affine maps A_c,B_c.

Perturbation bounds: M(r) is the reflection with multiplier exp(2i arctan(a r)), hence ||M(r)−M(r0)||≤2a|r−r0|<3|r−r0|. Equivalently differentiate the rational parametrization and integrate its matrix norm. On x∈T, |x|≤h<2, so
    |A(x)−A_c(x)|≤e/2,
    |B(x)−B_c(x)|<e/2+6e/100<e.
Thus the central cover by S0_inner, A_c^-1 S1_inner, B_c^-1 S1_inner is sufficient for T⊂S∪A^-1 S∪B^-1 S at every parameter choice. Indeed horizontal q shift ≤e, and each coordinate of moving image changes ≤e. For target cover let T_A^−,T_B^− be the central images A_c T,B_c T with each of their three outward UNIT-normal support offsets reduced by e. For y in either eroded polygon, the central preimage x belongs to T with all three normalized slacks ≥e. Inverse perturbations: for A, ||A^-1 y−x||≤e/2; for B, B^-1 y−x=M(r)^T((M(r0)−M(r))x+b0−b), norm<e. Thus T_A^−⊂AT and T_B^−⊂BT for all (118). It suffices to verify
    T ⊂ S0_inner ∪ A_c^-1 S1_inner ∪ B_c^-1 S1_inner,
    S_outer ⊂ T ∪ T_A^− ∪ T_B^−.                      (119)

### 38.3 Exact executed clipping proof of (119)

The companion program [round-09-certificate.py](https://github.com/tara-sooo/math/blob/d056c4072ffa5b0a476037a96e1f9c5a6f4184fb/research/dudeney-curved/beta/round-09-certificate.py) verifies (119) in Q(a), using only Python standard library Fraction, isqrt, and product. It represents elements by their four rational coefficients modulo a^4=3 (irreducible over Q by Eisenstein); multiplication and addition exact, inverse by rational Gaussian elimination of the multiplication matrix. Zero iff all coefficients zero. For nonzero p(a) sign, use enclosing a between consecutive rationals n/D,(n+1)/D where n=floor((3D^4)^(1/4)) computed by nested integer square roots, increase D by factors 10 until the interval evaluation lies strictly on one side of zero. Since a>0 and p(a)≠0, this terminates and gives exact sign. No floating-point use in the certificate, including all equality checks.

For each choice of an outside halfplane from each of three polygons, start from the domain T or S_outer and sequentially intersect with those CLOSED halfplanes. Convex clipping uses exact affine slack values u,v at each successive endpoint and intersection point x+[u/(u−v)](y−x) if signs opposite. Boundary endpoints kept, no perturbation of exact zero. The resulting polygon is cyclically ordered convex or degenerate/empty, with double signed area by shoelace. Verify area exactly zero by coefficient equality. 4^3=64 source choices; 3^3=27 target choices; all 91 passed. This is an exhaustive check of the cover criterion, not a grid of sample points. It implies both exact closed set covers for all (118), even the bottom coincidence. No claim of any density solution from cover.

The program's execution result (actual local run, exit 0):
    Robust full source and target covers: 64 + 27 exact clipping cases PASS
    Four-target Hall deficiency: exact slacks and three shared sources PASS
    Forced corner triangles and robust separation PASS
    Exact irrational centered displacement ratio and density PASS
    ALL CERTIFICATES PASSED

Actual executed local code: 6030 bytes, SHA256 3590e6fed706b568b836bace5190260f3e5c22d23107e74551573825e87e99f6, Git blob 31695c919484f9feea3a518b6193db7f6a7dd321. GitHub readback of the companion at its commit d056c4072ffa5b0a476037a96e1f9c5a6f4184fb exactly matched the submitted text AND its blob matched that of the executed code. Thus the preserved artifact is the actually executed version, not an untested transcription. Reproduce with "python3 round-09-certificate.py" in the beta directory (do not run Python with -O, since the checks use assert).

The candidate was found by exploratory floating-point support-area minimization, sample-point max-min slack optimization and local orbit-graph matching. Floating discovery is not used as proof. No exhaustive floating or exact all-order parameter search was performed.

### 38.4 Four-target Hall violation, with full local mass gap

Let y0=(.1881,.4856). Use actual words
    g0=id, g1=A, g2=A B^-1 A, g3=A B^-1 A B^-1 A
and target-label set F={g0,g1,g2,g3}. Products act from right to left. The code computes the four central target positions g_j y0, and tests all three preimages under id,A,B of each. Membership tested by normalized triangle inward slacks
    l0=x_2,
    l+=(h/2)(1−x_1)−x_2/2,
    l−=(h/2)(1+x_1)−x_2/2,
and square side slacks (distance to supporting lines, positive inside). Every slack is 1-Lipschitz.

The exact algebraic assertions prove:
    every target has all four S slacks > .04;
    every eligible source has all three T slacks > .25;
    every ineligible source has at least one T slack < −.025;
    all pairs of central target positions have squared distance > .1.

The actual neighbor table (columns label the preimage move):

    target       id preimage      A^-1 preimage      B^-1 preimage
    g0           k0               --                --
    g1           --               k0                k1
    g2           --               k1                k2
    g3           --               k2                --

where k0=id,k1=B^-1 A,k2=B^-1 A B^-1 A, and "--" means outside T. These equalities are exact word identities, not numerical near-coincidences; the code also verifies distinct active source positions at the central instance. For every member of (118) the word identities remain true. The Hall set is a path graph with 4 target and 3 source vertices. Every proper target subset passes: removing any one target splits the path, match targets on its left successively to the sources on their right, and targets on its right to sources on their left. Thus this particular Hall witness is inclusion-minimal. No assertion that all target sets of size≤3 elsewhere on the orbit pass.

For parameter perturbation, evaluate the words at fixed y0. All CENTRAL target positions lie in S_c, hence have norm<2 (center norm<1, circumradius<1); |b0|<2. Every central A/B word calculation in g_j y0 is an A application to a central intermediate B^-1 target (or y0), or a B^-1 application to a central target; A output perturbation at same point ≤e/2, and inverse B perturbation at such target ≤e/2+3(e/100)|z−b0|<e. Since all maps isometries, errors in a composition add, not multiply. Word length at most five, so target centers move ≤5e; inverse A/B preimages ≤6e, and square horizontal shift adds at most e. All central membership margins remain strict on the entire disk
    D={x:|x−y0|<1/50}
for all (118), because .02+6e<.025. All four target image disks g_j D are pairwise disjoint: center separation ≥sqrt(.1)−10e>.04. All lie in S, while their eligible source preimages belong to k0 D∪k1 D∪k2 D. Word identity ensures that there are only these three active source disks, even if some physical labels could collide for unusual parameters. Their union has area at most 3|D| (disjointness not required for upper bound).

Let E=∪ g_j D, |E|=4|D|. For any partial fractional solution,
    ∫_E Σ_i U_(h_i) f_i
    = Σ_i ∫_(h_i^-1 E ∩ T) f_i
    ≤ ∫_(∪_i(h_i^-1 E ∩ T)) Σ_i f_i
    ≤ 3|D|.
Thus target deficit on E at least |D| and total deficit at least that. We have the UNIFORM bound

    M_* ≤ h−π/2500.                                  (120)

Unlike a bound J_F/|F| based solely on one base disk, there is no factor 1/4 here: the physical image disks are distinct and disjoint. This is a full planar measurable Hall witness and excludes every partial optimum h. No external polygon theorem, torus periodization, embedding obstruction, or group-density theorem is used in (120). In particular it applies equally if the nearby parameters are not rational.

### 38.5 Forced triangles pass throughout the family

Assign L to id, R to A, C to B. The code verifies d0<.14 by (1.86)^2<2h. The slightly larger corner triangles v_i+.07(T−v_i) contain the required W_i. At all three vertices of each larger triangle, after its assigned central motion, the square slacks exceed 2e, except bottom slacks for owner id which may be exactly zero. This exception persists because S bottom remains y=0 and the identity image triangle lies in y≥0. Perturbation of square slack is at most 2e by previous bounds; convexity now gives image containment of every larger triangle for all (118).

The pairwise squared distances of assigned central image vertices are >1, verified exactly. Each moves by <e, so pairwise distance >1−2e>2d0. Each forced image triangle lies in a radius-d0 disk about its assigned vertex, hence images mutually disjoint. Every T vertex is eligible for its assigned map; because all three distinct vertices are assigned to different maps and diam S<2, no other map can contain that vertex. The complete support covers (119) already ensure all S vertices are individually reachable.

Thus this family satisfies BOTH full support covers, the complete BETA15 forced corner containment and nonoverlap tests, and for rational r the δ44 field/projective-normal conclusions. Its infeasibility is not a trivial failure of cover or corner fitting. It is not asserted to satisfy every A11/A12 actual exterior orbit sum, nor any finite material core realization. The three-piece problem requires all of those plus much more.

### 38.6 Density for the rational subfamily, using exact conjugation

In physical coordinates center A at c=(I−A0)^-1 t=A0 t. (The identity (I−A0)A0=I follows from order6 rotation.) The centered reversing displacement is z=b+(M−I)c. Its squared components in the reflection eigenaxes are
    u²=(z·z+z·Mz)/2, v²=(z·z−z·Mz)/2.
For rational r,t,b, these lie in Q(a) and the automorphism a↦−a fixes h and all rational parameters, sends s to −s, hence acts by replacing the off-diagonal entries of M with their negatives. This is a field automorphism because X^4−3 is irreducible and the opposite real root also belongs to Q(a).

The exact central certificate verifies both images:
    physical .27<u²<.28, 2.14<v²<2.16, 7<v²/u²<9;
    conjugate 2.33<σ(u²)<2.35, 1.61<σ(v²)<1.63, 0<σ(v²/u²)<1.
These intervals persist sufficiently to separate the ratios throughout the rational subfamily. Here are explicit conservative estimates. Central |c|<1 from t0, central |z|<4 in both images by the checked squared component bounds. Under (118), |δc|≤e/2, ||δM||<3e/100 (also for conjugate, by the same parametrization with −s), so
    |δz| ≤ |δb| + ||M'−I|| |δc| + ||δM|| |c|
         < e/2+e+3e/100<2e.
Change of z·z bounded by (8+2e)2e<17e; change of z·Mz by the same estimate plus ||δM|| |z|²<.48e, hence <18e. Thus each squared component changes by <18e<.002. Both positive, physical ratio still >7, conjugate <1. Consequently v²/u² is irrational, and v/(h u) irrational (if rational, its square times h²=3 rational). G6c gives dense actual pure-translation closure for order6. This uses the exact centered displacement criterion, not merely irrational mirror angle. For arbitrary real t,b in (118) irrationality is not guaranteed, but (120) holds independently. Since rational points are dense in these parameter balls/intervals, there is a dense collection of actual dense-plane motions with no-negative-h physical field inside the certified region. q_x need not be rational for the affine group.

## BETA39. Inclusion-minimal orbit Hall witnesses

For a fixed point x and finite target-label graph from BETA33, drop inactive right vertices. Suppose there is a deficient active target subset F and choose an inclusion-minimal nonempty deficient subset J. Write k=|J| and N(J) its active eligible source neighbors. All graph edges are the three actual move labels. The following statements hold for abstract labels even if evaluation collisions occur; degree counts here count DISTINCT neighbor vertices. If two moves are identical as formal group labels, use the simple underlying graph (parallel duplicate edges do not change finite matchings).

1. |N(J)|=k−1. For k=1 deficiency means zero neighbors. If k≥2, for any target j∈J the proper subset J\{j} satisfies Hall, so |N(J)|≥|N(J\{j})|≥k−1; deficiency gives ≤k−1.
2. Every active source neighbor of J has degree at least two within this induced bipartite graph. If a source were adjacent only to j, removing j would lose at least one source, leaving k−1 targets and ≤k−2 neighbors, contradicting minimality.
3. The bipartite graph J∪N(J) is connected. Otherwise each component with its own target subset is proper; all satisfy Hall, and summing over disjoint neighbor sets contradicts deficiency. The singleton with no neighbors is connected by convention.
4. Each source has degree at most three because source k can reach at most g1 k,g2 k,g3 k. Thus all source degrees are two or three (for k=1 no sources). If b_graph=E−V+1 is its undirected cycle rank, V=2k−1, E=Σ_sources degree =2(k−1)+n3, so
       b_graph=n3,
   where n3 is number of degree-three source neighbors.

Therefore it is sufficient to search connected active target sets of deficiency1 with all source degrees≥2; not every such set is inclusion-minimal, but EVERY minimal obstruction has this structure. This reduces the adaptive search space: generate from a seed target through shared source neighbors, include all eligible neighbors of each candidate target, and trim target subsets while maintaining deficiency. One may restrict exact positive-area certificates to generic sign cells of pulled-back outer polygon boundaries. At a point where the finite inequality holds strictly and no relevant boundary is met, it holds on a neighborhood by stability of finitely many membership bits. If using actual G, distinct relevant group elements have distinct evaluations a.e.: fixed locus of a nonidentity Euclidean isometry has planar area zero, countably many such loci. Thus one can choose x in the positive-area witness cell outside coincidence sets and then a small disk D whose target images are disjoint. For such a finite witness with k targets and k−1 possible source labels, the direct physical measurable Hall argument of §38.4 yields M_*≤h−|D|. This disk can be specified by distances to all relevant polygon supporting lines and half the minimum target-center separation, with exact algebraic bounds at an algebraic chosen x when parameters are algebraic. The previous general finite matching bound is still valid when labels specialize nonfaithfully, without assuming disjoint target images. For finite H, BETA33 actual-group Følner proof guarantees a finite actual-group witness whenever fractionally infeasible.

Acyclic case: all source degrees two, graph a tree. If k≥2, sum of target degrees 2k−2, so at least one target has degree one (all targets active with neighbor, connected). That target demands all unit capacity of its unique source, forcing that source's edge to the other target unavailable. Removing the first target and its adjacent degree-two source leaves a tree with one fewer target and source. Repeat until a final target has no source. Thus finite tree minimal witnesses are precisely of the type detectable by successive degree-one target forcing, with final contradiction; BETA38 is an explicit four-target path. This reasoning is a finite graph capacity argument, not actual piece connectedness or boundary dynamics. No bound on k or the occurrence of cycles is implied. In particular passing all path/tree tests need not imply full fractional feasibility.

This is an exact practical refinement of the BETA33 search, not a claim that finite small box sizes suffice globally. For fixed F and algebraic parameter region one may certify all membership patterns by exact convex clipping / interval margins; generic point disks supply explicit robust mass gap. BETA38 demonstrates such a certificate on an entire compact family whose full support cover passes.

## BETA40. Quantitative continuity of the full fractional optimum (no group assumption)

### 40.1 Direct trimming argument

Let T,S and T',S' be two pairs of outer polygon poses of our shapes, all equal area h. Let h_i,h_i' be any respective plane isometries, both signs allowed. No fixed finite linear group, common rotation center, algebraicity, or formal group needed. Define
    Δ_T=|T △ T'|, Δ_S=|S △ S'|, Δ=Δ_T+Δ_S,
    ε=max_i sup_(x∈T∪T') |h_i'(x)−h_i(x)|,
    P0=perim T+perim S=6+4a.
Let M,M' be the corresponding partial matching optima (110). We show

    |M'−M| ≤ Δ + 2 sqrt(2h P0 ε).                    (121)

Take an optimal partial density f=(f_i) for first instance. Let ρ_R be uniform probability density on a Euclidean disk of radius R>0. Smooth each by convolution:
    F_i=f_i*ρ_R.
Isotropy of ρ_R implies U_g F_i=(U_g f_i)*ρ_R for every plane isometry, including reversing (change variables, unit Jacobian). Nonnegative source sum ∑ F_i≤1_T*ρ_R≤1. Old target sum ∑ U_(h_i) F_i≤1_S*ρ_R. Total smoothed mass M unchanged.

The new target sum Q'=Σ U_(h_i') F_i differs in L1 from old Q by at most 2M ε/R. Indeed,
    U_(h_i) F_i(x)=∫ f_i(y) ρ_R(x−h_i(y)) dy.
The normalized disk translation difference has L1 norm ≤2|v|/R, by perimeter times shift length divided by disk area (or direct slicing). Thus Fubini/Tonelli and triangle inequality yield
    ||Q'−Q||_1 ≤ Σ_i ∫ f_i(y) (2|h_i'(y)−h_i(y)|/R) dy
                 ≤2h ε/R.
Crucially the displacement is tested on y∈T, the support BEFORE smoothing; no bound on the derivative or variation of f_i, nor on h_i'−h_i at arbitrarily distant points.

Now explicitly restore the new capacities. First cut smoothed source outside T': let G_i=1_T' F_i. These obey source constraint, and removed total mass ≤∫_(T'^c) 1_T*ρ_R. Since both sets area h and polygon translation estimate
    ||1_T−τ_v 1_T||_1 ≤ perim(T)|v|
gives ||1_T*ρ_R−1_T||_1≤perim(T)R, the removed mass ≤Δ_T+perim(T)R. The source-cut target sum Q_G=Σ U_(h_i') G_i≤Q'. At each target point y retain fraction
    λ(y)=min(1,1_S'(y)/Q_G(y)) if Q_G(y)>0,
    λ(y)=1 otherwise.
Define f_i'(x)=G_i(x)λ(h_i'(x)). Source remains ≤1_T', target sum exactly min(Q_G,1_S'), so a feasible partial solution. Mass lost in second cut is ∫ (Q_G−1_S')_+ ≤ ∫(Q'−1_S')_+. Since Q≤1_S*ρ_R,
    ∫(Q'−1_S')_+ ≤ ||Q'−Q||_1+||1_S*ρ_R−1_S'||_1
                    ≤2h ε/R+perim(S)R+Δ_S.
Therefore M'≥M−Δ−P0 R−2h ε/R for every R>0.

If ε=0 let R↓0. Else take R=sqrt(2h ε/P0) to minimize the last two terms. Reverse the roles (the definition uses T∪T' and shapes have same perimeters) to obtain (121). This proof of an explicit global modulus is independent of BETA33/P6, and all estimates remain valid for arbitrary rotations, reflections, and degenerate group specializations. Constants conservative, no optimality claim.

### 40.2 Certified continuation from any strict mass gap

Suppose an exact test gives M≤h−d with d>0, e.g. BETA38 or a finite J_F/|F| upper bound. For any second instance satisfying
    Δ + 2 sqrt(2h P0 ε)<d,
(121) certifies M'<h. For fixed outer shapes/poses (Δ=0), it suffices that
    ε<d²/(8h P0).
No abstract group comparison or shared finite order is necessary. On a bounded physical domain, changing a motion's linear matrix by operator norm κ and offset by ν changes each point by ≤κ sup|x|+ν. Polygon pose changes can likewise be bounded by perimeter times translation plus rotation displacement bound, or compute Δ exactly by polygon clipping. This gives explicit safe radii for extending exact certificates across parameter space. If one knows a uniform positive gap on a compact region, a finite set of tests suffices (also from P6); (121) gives a usable local quantitative coverage criterion rather than the enormous formal boxes.

We emphasize that (121) does NOT establish that the gap is positive at every parameter; nor does it imply all nearby perturbations retain the full support covers. In BETA38 the stronger direct Hall margin and explicit conservative geometry give the certified family with full covers. (121) is valuable for other finite Hall witnesses, including future order4/12 or variable infinite-angle parameter tests.

## 6. Sources, execution and residual work

Pinned inputs:
- [Round 9 synthesis](https://github.com/tara-sooo/math/blob/949e9b93f213624929513047abe586869ebe1aea/research/dudeney-curved/round-09-synthesis.md), P2/P3/P4/P6/P7 and §8 assignment. P6 independently audited; P7/G30/G32 read at integrated scope, not rederived; chosen n6 family outside their quarter-turn-specific scope. δ44 used only to identify a compatible field, not to prove fractional infeasibility.
- [Own R8](https://github.com/tara-sooo/math/blob/f3d69fdf8d2770bd6ef801365e283bd2426d04e4/research/dudeney-curved/beta/round-08.md), existing branch blob 58ec24e1c93327017de8164cd44c2a80608e47d1 confirmed. BETA33/34 matching framework used/audited. BETA35 prior example NOT assumed full cover and not rerun; replaced by new actually executed exact field/clipping certificate. BETA36 retained but not needed in this round.
- [Own R7](https://github.com/tara-sooo/math/blob/07e3afbe3b03e7b39ca9698d2628b830f000b08d/research/dudeney-curved/beta/round-07.md), BETA28–30 torus and smoothing estimates; BETA40 smoothing uses planar densities directly, no torus.
- [Own R4](https://github.com/tara-sooo/math/blob/8a70ad2844b59d62a3e6d1ebbfd7b22f13f0d188/research/dudeney-curved/beta/round-04.md), BETA15 corner forcing. G6c exact mixed order6 density criterion and I1 half-weight model retained from established integration.
- Elementary finite Hall, Fubini, exact convex halfplane clipping, rational arithmetic in the quartic number field, Euclidean disk convolution. No external literature search/priority claim. No new proof of L6/δ42–44, external polygonal theorem build or Lean formalization.

Execution evidence: new certificate code at commit d056c4072ffa5b0a476037a96e1f9c5a6f4184fb, matching executed Git blob 31695c919484f9feea3a518b6193db7f6a7dd321, all assertions passed. Full compact region (118) certified by conservative halfplanes and proven perturbation inequalities; no grid-only claim or global QE. Earlier local float discovery not saved as proof and not needed to reproduce theorem. No other role/parent/main changes.

Audit priorities: (i) strict vs non-strict halfplane outside criterion, degenerate clip area and exact algebraic sign termination; (ii) perturbation bounds with square bottom retained, inverse B and arbitrary r perturbation; (iii) actual four-target word order, complete neighbor list and disjoint disk area bound (not divide by 4); (iv) field/density automorphism and perturbation of both embeddings; (v) minimal deficient-set degree/cycle reduction; (vi) smoothing isotropy, loss from both capacity trims and symmetric modulus in (121). The certificate intentionally uses conservative margins and is small enough to rerun. It is not an exact certification of all exterior line/flag invariants or a full order-6 search.

Remaining: even n6 compatible fields are not universally excluded, neither are n4/12 or algebraic infinite groups. The new family conclusively shows that full support covers + forced corner triangles + field compatibility do not imply fractional feasibility, unlike R8's incomplete-cover example. Next use connected minimal Hall search with exact algebraic parameters from G30/G32/P7, and (121) for certified enlargement/coverage of strict-deficit regions. No claim that all small sets or all actual affine parameters are covered, and no actual three-piece construction. Main minimum remains in {3,4}.
