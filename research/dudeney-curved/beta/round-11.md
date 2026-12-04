# β round 11 — rectangular folded-profile obstruction and uniform half-turn neighborhoods of the torus-only infinite family

2026-12-04 JST. Continue existing β branch under [round-11-synthesis.md](https://github.com/tara-sooo/math/blob/5d7a1804445fdaa1b92b592ae8c9dd9ca66341c3/research/dudeney-curved/round-11-synthesis.md), §11. Mathematical proofs and executed exact rational certificate, not Lean-checked.

## 0. Results and scope

**BETA46.** Recheck BETA42–43, the old folded-profile classification BETA5–6 in the special projections needed below, and G41/R6's explicit even-integer torus-only angle family. Independently execute the BETA42 rational margin inequalities in the new companion file. No gap found within the checked scope. No independent full review of R7/8 or the historical material surface theorem.

**BETA47 (main new theorem).** A triangular side parallel to one coordinate axis and ANY equal-area square, with ANY placements/orientation of the square, cannot have simultaneous equality of both reflected periodized projection profiles on two coordinate circles of arbitrary positive, INDEPENDENT periods p and q. In particular no equality of H0-summed planar outer profiles on ANY rectangular lattice pZ×qZ with H0={I,−I,C,−C}, C horizontal-axis reflection. This does NOT follow from BETA28 (which used similar square/triangular lattices and orders4/6). New incompatibility: equality forces the horizontal period rational, vertical period a rational multiple of h, and nonzero square projected lengths in the respective half-period modules. Whether the same or different square length is selected in the two axes, h=a²=√3 is contradicted.

Moreover there are **uniform strictly positive angle and mass-deficit constants κ*,d*** such that if the preserving relative linear map is within κ* of the half-turn and the reversing relative linear map is within κ* of reflection parallel OR perpendicular to ANY triangle side, then M_*≤h−d* for ALL offsets, ALL triangle and square poses, and ALL square orientations. This includes actual infinite rotation groups. No fixed rational offset direction, nor bound on slope or ratio of its components. Proof handles a small component with a fixed-period one-dimensional obstruction and otherwise uses compact independent period ranges; extends BETA43 to individual signed projection circles. Constants for arbitrary square orientation are exact positive algebraic minimization definitions, not evaluated numerically.

**BETA48.** Explicit quantitative version for square axes parallel/perpendicular to the chosen T side. Without minimizing any profile discrepancy, prove by clustered Dirac/Dirac-derivative tests that
    ||A_lin+I||, ||B_lin−C0|| ≤ 10^(-166)
    ⇒ M_* ≤ h−10^(-110)
uniformly over ALL offsets and positions, where C0 is either coordinate-axis reflection and T,S both have a horizontal side. The same holds with half the deficit when square tilt from this alignment is at most 10^(-112) radians. The constants are extremely conservative, but fully explicit; the proof includes every period, including arbitrarily small and large offset components. Use a periodic C² cutoff with Lipschitz second derivative, approximate cluster cancellation, and elementary algebraic integer separation of 2m from a n. No numerical profile samples or unexecuted global QE needed for this explicit subfamily. All rational inequalities and the residue checks were actually executed in the [companion certificate](https://github.com/tara-sooo/math/blob/04bcd0e9f8c7e761e338eb469ab96fcb6ab29dff/research/dudeney-curved/beta/round-11-certificate.py).

**BETA49.** Apply BETA47 to the precise G41/R6 torus-only family t=λ√(h−1), nonzero even integer λ, with actual mixed infinite linear parts ζ=(1+it)/(1−it), m_ref=ω^j ζ^(-k), j∈{0,1,2}, k∈Z. Every fixed bounded alignment-exponent class |k|≤L is entirely excluded for sufficiently large |λ|, uniformly all offsets and square orientations. More strongly, once |λ|≥4/κ*, any possible actual solution must satisfy
    |k| > κ* |λ|/4,   dist(ζ^k, μ6)>κ*.
For the aligned-square subclass the explicit threshold is |λ|≥4 max(1,|k|)·10^166 (with side alignment relative to the corresponding comparison axis); no unknown optimization constant. This excludes complete infinite-angle subfamilies inside the compatible torus-only case, not an easy perturbation of one finite affine example. It does not exclude the whole λ family when k grows without restriction, nor all mixed infinite cases. The R6 premise is independently checked at the four-square arithmetic level; R6's structural consequence is inherited, not needed in the fractional contradictions.

BETA47–48 and the fractional application BETA49 require I1 only to infer actual Jordan impossibility from fractional infeasibility. They do not use external polygon impossibility, recurrence, smoothness, circularity or surface rank in their proofs. No actual three-piece construction, no full solution. BETA49 does not assert all candidate affine parameters pass actual A11/A12 or support cover; its exclusion covers all that might pass those extra tests. Main minimum still in {3,4}.

## 1. Model, quantitative setup, and BETA46 audit

Let h=√3, a=√h. T is a side-2 equilateral triangle and S a side-a square. Normalize the moves h1=id, h2=A preserving, h3=B reversing. A_lin is a proper rotation, B_lin is a linear reflection M. BETA33 partial optimum
    f_i≥0, Σ_i f_i≤1_T, Σ_i U_(h_i)f_i≤1_S a.e.,
    U_g f(x)=f(g^-1 x),
    M_* = max Σ_i ∫f_i, d=h−M_*.
The maximum exists by weak-* compactness; both deficits r_T=1_T−Σ f_i and r_S=1_S−Σ U_(h_i)f_i are nonnegative of integral d. Equal outer areas imply full fractional feasibility iff d=0. I1 canonical weights of actual Jordan pieces supply full fractional feasibility even for positive-area boundaries. All new exclusion proofs work directly with arbitrary measurable partial densities.

### 1.1 BETA42 reachability and centering, verified for partial solutions

In any frame, take three homothetic corner triangles of side ell=1/40 at T vertices. Each area h ell²/4>10^(-4). Their pairwise point distances ≥2−2ell>diam S=√(2h). For d<10^(-4), every corner triangle must meet at least one admissibility set T∩h_i^-1 S, or its whole area is source deficit. Each such set has diameter≤diam S and meets at most one of the three corner triangles. Thus each move has a point x_i∈T with h_i x_i∈S, including x1∈T∩S. This partial version, not exact corner ownership, is all we require.

If ||A_lin+I||≤1/4, A is a nonidentity rotation with actual center. Center the common coordinates there; write A(x)=A_lin x, B(x)=Mx+b, T centroid o. Since ||A_lin−I|| as a rotation's least singular value is |ζ−1|≥3/4, use x1,Ax2∈S to obtain
    |o| ≤ (diam S+2R_T)/(3/4) < 6,
    |x|<8 for x∈T,
    |b|≤|Bx3−x1|+|x1|+|x3|<18.                      (134)
Here R_T=2/h<6/5 and diam S<19/10. These bounds hold for every near-optimal partial instance; no need to assume full support covers for the family to be excluded. The companion code rechecks these and all the principal BETA42 rational margins. When d≥10^(-4), all the new much smaller desired mass deficits already hold.

BETA42's projection covariance calculation (T covariance I/6, S covariance hI/12), estimates of both partial deficits and mean, and its noncollinear lattice jump argument check out. In the lattice argument the determinant bound uses the longer comparison translation; projected edge chosen outside both OPEN angular neighborhoods of radius π/6; parallel copies of that T side all have same outward normal, so their jumps reinforce even if very close. Packing bound and tent integral πρ³/3 checked. We do not use the tiny near-translation bound in the new theorem. BETA43 approximate torus smoothing has correct unnormalized |H0| factors, but below we rederive the necessary one-dimensional version, not assume a square/triangular torus result for a rectangle.

### 1.2 Projection-circle notation and exact derivative formulas

Fix a coordinate axis unit vector n. For a plane polygon K let L_K(y)=∫_(n⊥)1_K(yn+z) dz be its area projection density. Its integral is h for T or S. For p>0 write Π_p f(y)=Σ_{j∈Z} f(y+jp) on C_p=R/pZ, with ordinary unnormalized length measure. Put E_p f(y)=Π_p f(y)+Π_p f(−y). These locally finite sums and Fubini apply to compact integrable densities, not to an actual dense orbit. Define
    F_(n,p)=E_p(L_T−L_S).
For z mod p let J(z)=δ_z+δ_(-z) and K(z)=δ'_z−δ'_(-z), respectively the even atom and folded derivative atom; use notation K(z) here only for the distribution, not a coefficient field or polygon. J(z) depends only on dihedral orbit <z>={z,−z} mod p. Distinct J orbits linearly independent even at fixed residues (then J=2δ_z). Derivative atoms and ordinary atoms independent at every residue. On circle, D²F=0 implies F constant by Fourier coefficients, and its mean zero implies F=0. Thus equality of folded profiles equivalent to equality of second derivatives.

Use axes with a T side horizontal, apex upward (downward changes the sign of vertical jump only). Horizontal vertex projections t,t+1,t+2. Vertical base height e, apex v=e±h. Direct slice integration gives:
    D²E_p L_T(horizontal)=h[J(t)−2J(t+1)+J(t+2)],
    D²E_q L_T(vertical)=±2 K(e)+(2/h)[J(v)−J(e)].   (135)
The horizontal formula follows from symmetric tent of width2, height h; vertical profile affine on interval of length h with jump of magnitude2 at base.

For a non-axis-aligned square let r,s>0 be absolute projections of its two adjacent side vectors on the horizontal axis. Then r²+s²=h and the vertical absolute projection lengths are the SAME unordered pair {r,s}, since adjacent sides perpendicular. For either axis (with appropriate lowest coordinate z),
    D²E_p L_S = c[J(z)−J(z+r)−J(z+s)+J(z+r+s)],
    c=h/(rs)≥2.                                     (136)
This is convolution of uniform interval probabilities of lengths r,s times total mass h, differentiated twice. If square axis-aligned, density equals a times interval indicator on [z,z+a] and
    D²E_p L_S = a[K(z)−K(z+a)].                     (137)
These are BETA5 formulas specialized and independently reconstructed. We use exact orbit counts and positive quantities, not a generic-angle argument that drops repeated residues or folded derivative atoms.

## BETA47. Independent periods: exact rectangular separation and uniform near-half-turn theorem

### 47.1 Vertical projection forces constant profiles and q a rational multiple of h

Suppose vertical folded profiles equal at any q>0. If S non-axis-aligned, RHS of (136) has only ordinary atoms; derivative atom in (135) must vanish, i.e. 2e∈qZ. If <v> differs from <e>, ordinary coefficients of T are ±2/h, while square coefficients are integer multiples of c≥2. Since 0<2/h<2 this is impossible in independent J basis. Hence v~e and both derivatives zero. If S axis-aligned, ordinary atom equality already gives v~e. Derivative coefficients are integer multiples of 2 and a, respectively; 2/a irrational, so each side's derivative measure zero separately. Again K(e)=0 and 2e∈qZ. In either case v≡±e and e≡−e, so

    h ∈ q Z,  q=h/N with positive integer N,       (138)
and both vertical folded profiles constant. This includes e,v themselves on reflection-fixed residues.

### 47.2 Horizontal projection forces constant profiles and p rational

Suppose horizontal folded profiles equal at p>0. If square axis-aligned, the ordinary and derivative measures vanish separately, so the T derivative in (135) is zero. If square not axis-aligned and the three T projections are in three distinct orbits, the two T positive J coefficients h are smaller than c≥2, impossible. If all three in one orbit derivative zero. The only other possibility is exactly two orbits with a nonzero derivative. The singleton cannot be an endpoint (coefficient h<c). Hence t,t+2 lie in positive orbit P, t+1 in negative orbit N0, distinct. Triangle net coefficients ±2h. Square has two positive and two negative atoms of equal c, so equality requires 2h=k c with k=1 or2. Equivalently rs=k/2; rs≤h/2<1 implies k=1, rs=1/2. Since net positive coefficient is c, precisely one cancellation of a positive with a negative square atom has occurred. By exchanging r,s or reversing the projection coordinate for both polygons, arrange canceled pair z and z+r. This uses only rectangle vertex adjacency in formula (136): any of its positives adjacent to either negative, reversal swaps lowest/highest. Because r∈pZ would cancel both pairs, we have
    2z+r∈pZ,
    P0=z+r+s ~ t,
    N1=z+s ~ t+1.
In particular P0−N1=r and P0+N1≡2s mod p.

The three reals 1,r,s are rationally independent under rs=1/2 and r²+s²=h. Proof: any rational linear relation, multiplied by r, would be a nontrivial polynomial of degree≤2 for r. Then h=r²+1/(4r²)∈Q(r) forces Q(r)=Q(h), also s∈Q(h). Applying the nontrivial real embedding h↦−h to r²+s²=h is impossible. This proves the independence, including irrationality of r,s.

As t~t+2, either 2∈pZ or 2t+2∈pZ. First case p rational; the orbit congruences of P0,N1 imply either their difference or their sum is congruent to ±1 (if the two orbit representative signs agree, difference; otherwise sum). Then r or 2s rational, contradiction. Second case, if first did not already apply, t+1 is reflection-fixed; hence BOTH P0−N1 and P0+N1 congruent to ±1 (possibly different signs), giving
    r=ε+j p, 2s=η+l p, j,l∈Z, ε,η∈{±1}.
If j=l=0 r,s rational; else eliminating p gives nontrivial rational relation l r−2j s=l ε−j η, again impossible. Thus nonconstant horizontal equality impossible. This is the precise symmetric tent case of BETA6.4, rederived here.

Consequently all three T heights t,t+1,t+2 belong to ONE dihedral orbit (necessary for derivative zero by positive/negative weights). An orbit has at most two distinct residues. At least two of the three heights equal mod p, so 1 or2∈pZ, and

    p ∈ Q_(>0).                                    (139)

Both horizontal folded profiles must be constant. Note the exact conclusion is stronger than T endpoints sharing a dihedral orbit, which alone would not imply p rational.

### 47.3 Square constant profile and the two-coordinate contradiction

For any period p, if r,s>0 and the square folded profile constant, its positive and negative multisets of J orbits in (136) coincide. Match z to z+r or z+s. In the first match either r∈pZ, or 2z+r∈pZ. Remaining pair z+r+s to z+s then either r∈pZ or 2z+r+2s∈pZ. Thus either r∈pZ or 2s∈pZ; other match interchanges r,s. In particular at least ONE nonzero member of {r,s} belongs to (p/2)Z. For axis-aligned square, equality K(z)=K(z+a) means both zero (both fixed residues) or same nonfixed atom with same sign, hence 2a∈pZ. These are necessary facts only; we do not equate the weaker membership to full constant-profile condition.

Suppose both horizontal equality at p and vertical equality at q. By §§47.1–2, p positive rational, q positive rational multiple of h; both square folded profiles constant. If square axis-aligned, 2a∈pZ would imply a rational, impossible. Else by preceding paragraph select nonzero horizontal member R_x∈{r,s}∩(p/2)Z, vertical member R_y∈{r,s}∩(q/2)Z. If R_x,R_y are the same number, it is both rational and nonzero rational multiple of h, impossible. (This includes r=s.) Otherwise one of r,s rational and other rational multiple of h; then r²+s² rational since h²=3. But r²+s²=h irrational. Contradiction.

**Rectangular folded-profile theorem.** For a T with horizontal side and any S (arbitrary orientation, centroid, and T centroid), for ALL independent periods p,q>0,
    (F_(x,p),F_(y,q)) ≠ (0,0) in L1(C_p)×L1(C_q).   (140)

For rectangular Λ=pZ×qZ and H0={I,−I,C,−C}, sum the periodized images of each polygon under H0. The horizontal and vertical marginals of this difference are respectively 2F_(x,p) and 2F_(y,q): each linear projection sign occurs twice, and integration along the other coordinate period unfolds the other lattice sum. Hence their joint 2D profile cannot vanish. This is an arbitrary-aspect-ratio extension for AXIS-ALIGNED T, not a theorem for all relative T/mirror orientations. It is not the square/triangular dihedral torus BETA28, whose allowed lattice scales were similar and whose direction orbits differed. We have not proved rectangular noncoincidence when no T side parallel to a rectangle axis.

### 47.4 Approximate projection invariance for partial mass

We prove the quantitative 1D variant of BETA43. Fix n,p and suppose for every move there exist sign s_i∈{±1} and integer k_i such that for all x∈T
    |n·h_i(x)−(s_i n·x+k_i p)| ≤ ε.                 (141)
No common comparison group in the plane needed, and separate axes may use separate periods and signs. For every Lipschitz periodic real test φ on C_p put Ψ(y)=φ([y])+φ([-y]); Ψ is even, periodic, sup≤2||φ||∞ and Lipschitz constant ≤2 Lip(φ) in plane coordinate. Then from the actual partial equations and deficits
    ∫_(C_p) F_(n,p) φ
      = Σ_i∫_T f_i(x)(Ψ(n·x)−Ψ(n·h_i x)) dx
        +∫ (r_T−r_S) Ψ(n·x) dx,
and consequently
    |∫ F_(n,p) φ| ≤ 2h ε Lip(φ)+4d ||φ||∞.          (142)
This dual test estimate will also be used directly for BETA48.

For a norm estimate smooth by periodization of the uniform interval [-t,t] probability density. Translation difference of kernel in L1 at most 2|w|/t (a loose bound), so direct convolution of the pushed-forward partial densities and folded signs gives ||F_(n,p)*ρ_t||_1≤4d+4h ε/t. Here the comparison shifts/signs preserve the folded projected densities exactly; use integration of kernels at s_i n·x+k_i p and n·h_i x, not invariance of a planar kernel under an approximate rotation. The outer projection translation estimate
    ||L_K−τ_w L_K||_1≤||1_K−τ_(w n)1_K||_1≤perim(K)|w|
follows by Fubini contraction and polygon perimeter bound. Periodization contraction and the two folded signs give ||F−F*ρ_t||_1≤2P0 t, P0=6+4a. Optimize t (ε=0 use limit t↓0) to obtain

    d ≥ ||F_(n,p)||_1/4 − sqrt(2h P0 ε).             (143)

For a profile lower bound δ>0, write E(δ)=δ²/(128 h P0). If ε≤E(δ), then d≥δ/8. All measures here unnormalized circle lengths; folded factor two included. The argument applies to arbitrary actual angles, and is independent of any hypothesis on the unknown pieces' boundary.

### 47.5 Positive uniform constants for all offsets and square directions

Define δ_1>0 as the smaller of the two minima of ||F_(x,8)||_1 and ||F_(y,8)||_1 over all centroids of T,S in the projection coordinate and all square orientations. In vertical projection §47.1 would require h∈8Z for equality; horizontal §47.2 would require 1 or2∈8Z. Both impossible. Compactness: reduce each centroid mod8 to a closed fundamental interval, square unit side direction on unit circle, T horizontal base and apex up or down (two choices). Projection L1 continuity follows from plane indicator L1 continuity and Fubini/periodization contraction, also as r or s tends zero; hence minima attained strictly positive. If using an apex-down T the vertical jump sign changes but previous proof unchanged.

Set
    E1=E(δ_1),
    τ=min(1,E1/2)>0.
Let δ_2 be minimum of
    max(||F_(x,p)||_1, ||F_(y,q)||_1)
over p,q∈[τ,18], all T/S centroids reduced mod the respective periods, and all square orientations. Include either vertical apex sign. Compactness as before, with variable periods: normalize each projection variable y by its own period, transforming density into p L_K(py) (or q L_K(qy)) on unit circle, preserving the L1 norm. This is L1 continuous by isotropic scaling of plane polygon indicators and projection contraction; centroids can be represented in normalized bounded intervals. The two coordinate normalizations need not be one common similarity, because we only minimize the two marginals. Both densities come from the SAME square orientation, with phases in each coordinate free. By (140) the maximum is always positive, hence δ_2>0. No assertion of positive common lower bound as either period→0.

Define
    E2=E(δ_2),
    κ*=min(1/4,E1/16,E2/8),
    d*=min(10^(-4),δ_1/8,δ_2/8).                    (144)
All strictly positive.

**Uniform theorem.** Suppose T horizontal side in chosen axes, and
    ||A_lin+I|| ≤ κ*,
    min(||M−C||,||M+C||) ≤ κ*, C(x,y)=(x,−y).
Then M_*≤h−d* for every position of both polygons, every S orientation, and every actual affine offset. To prove, if d≥10^(-4) done. Otherwise center A and use (134). Write b=(b_x,b_y). Choose comparison reflection C0=C or −C satisfying the stated distance. For any x∈T differences between actual and comparison linear parts have norm ≤8κ*. In each coordinate A comparison is sign −, B comparison one of ± (depending on C0 and axis) plus corresponding b component.

If at least one |b_j|≤τ, use that coordinate alone, period8, and compare B component with zero shift (A also zero offset). Error ≤8κ*+τ≤E1. Apply (143) with δ_1 to that profile. If both |b_x|,|b_y|≥τ, use independent periods p=|b_x|,q=|b_y|, both in [τ,18] by (134). B's projected shifts are integer periods exactly; A offset zero. Each coordinate's error ≤8κ*≤E2. At least one profile has norm≥δ_2, so apply (143) on that coordinate. All cases yield d≥d*. This proves uniformity even when offsets approach either coordinate axis or grow unbounded in an uncentered frame. It does NOT require b near a fixed ring-direction line; all ratios covered in the specified linear-part neighborhood. No assumption actual B aligned exactly: the error covers both its angle and A's angle independently.

Rotating axes to any other T side does not change A's rotation multiplier. In physical triangle-side complex coordinates the comparison mirrors are exactly multipliers in {±ω^j:j=0,1,2}=μ6, since an axis parallel to a T side has multiplier ω^j and perpendicular axis has −ω^j. Reflection multiplier difference equals operator norm difference. Thus (144) gives a common forbidden neighborhood of half-turn paired with any of six comparison reflections relative to T.

### 47.6 Exact definitions of constants and limits of computation

The constants δ_1,δ_2 have finite exact semialgebraic minimization descriptions with algebraic data. For fixed or compactly bounded positive periods, reduce centroids and all projected endpoints to bounded real ranges. The folded profiles are finite sums of affine pieces (interval jumps allowed) with breakpoint coordinates affine in projection lengths, phases and integer periods; uniform bound on the number of relevant integer shifts follows from lower bound on periods and bounded supports. Square projected lengths r,s≥0 satisfy r²+s²=h, either can be zero handled separately via interval profile. T projection formulas fixed. Subdivide at all these finite breakpoints, order by sign cases; on each interval profile difference affine with rational-function coefficients in the parameters (nonzero lengths in nondegenerate cases). Compute absolute integral by sign at endpoints and, if needed, unique affine zero. Thus finite piecewise semialgebraic objective, including exact coincidences/degeneracies. Unit orientation may be represented by (r,s) in the first quadrant; both coordinates share same unordered pair, and centroid phases arbitrary. Attained minimum over these compact semialgebraic sets is an algebraic real number; standard real quantifier elimination specifies it exactly. First δ_1, then τ,δ_2,κ*,d* have algebraic definitions. We have NOT run QE or numerically minimized these objectives; their positivity proved analytically by (138)–(140). No numeric κ* claimed. The next theorem provides explicit numeric constants on a narrower complete subclass by a separate proof, with executed rational inequalities.

## BETA48. Explicit all-offset near-half-turn theorem for axis-aligned square

Here T has horizontal side, S axis-aligned in same axes. Use only vertical folded profiles, with any period p>0. Unlike §47.5, we derive numeric lower bound uniformly without evaluating minima. The following robust cluster lemma isolates the two distinct irrational edge lengths. We distinguish small period by replacing it with a fixed period, and for the remaining periods use an algebraic lower bound with integer coefficients.

### 48.1 Cluster cancellation lemma under approximate invariance

Let F=F_(y,p) of (135),(137), e base, v=e±h, z lowest S height. Its second derivative is
    D²F = ±2 K(e)+(2/h)(J(v)−J(e))
           − a(K(z)−K(z+a)).                       (145)
This distribution has at most eight distinct residue positions, from labels ±e,±v,±z,±(z+a). Coincident labels counted with multiplicity. Suppose 0<σ≤1/100 and p>8σ. Partition distinct residues into circular clusters by joining consecutive points whose positive oriented gap ≤σ; at least one gap >σ exists because at most eight points. Cut circle there. Every cluster interval from its first to last point has length ≤7σ and separated from adjacent clusters by gaps >σ. Isolated point intervals permitted. On any chosen cluster choose cutoff ψ equal1 on its closed interval, zero outside interval extended by σ/3 at both ends, using quintic transition
    g(t)=1−10t³+15t⁴−6t⁵, 0≤t≤1,
decreasing from1 to0 on each transition. g',g'' vanish at both endpoints, so ψ periodic C² and ψ'' Lipschitz. Derivatives:
    g'=-30t²(1−t)²,  |g'|≤30/16,
    g''=-60t(1−t)(1−2t),  |g''|≤15,
    g'''=-60(1−6t+6t²),  |g'''|≤60.
Scale transition by σ/3. Then
    ||ψ'||∞≤6/σ, ||ψ''||∞≤135/σ²,
    Lip(ψ'')≤1620/σ³.
Let c0 be first point of chosen cluster in its local unwrapped arc, χ(y)=(y−c0)ψ(y) there, extended periodically by zero outside support (support length <p, glues C²). At cluster atoms χ'=1, elsewhere χ'=0; |χ|≤7σ at cluster atoms, |y−c0|<8σ on support. Thus
    ||χ''||∞≤1092/σ, Lip(χ'')≤13365/σ².
These derivative bounds follow from product rule, e.g. 2·6+8·135=1092 and 3·135+8·1620=13365. Lipschitz bounds across transition joins follow from bounded piecewise derivatives and continuity. Can integrate distribution identities against ψ,χ of this regularity either directly on piecewise affine F or by smooth periodic approximation in C².

Assume partial solution satisfies (141) for this coordinate, with error and deficit
    ε ≤ σ³/100000,   d ≤ σ²/10000.                 (146)
Let A_C be sum of ordinary δ coefficients at cluster, B_C sum of δ' coefficients. Since ψ=1 and ψ'=0 at its atoms and both zero at other atoms, (142) applied to φ=ψ'' gives
    |A_C| = |∫ F ψ''| ≤ 2h ε·1620/σ³ +4d·135/σ²
                       < 4·1620/100000+4·135/10000 <1.
Every A_C integer multiple of 2/h>1, hence A_C=0.

Apply (142) to φ=χ''. Distribution pairing ⟨δ'_z,χ⟩=−χ'(z) gives
    |B_C| ≤ Σ_(ordinary atoms in C)|coef|·|χ|
             +2h ε·13365/σ²+4d·1092/σ
          < [35+4·13365/100000+4·1092/10000] σ
          <36σ ≤ .36.
Total absolute ordinary coefficient ≤8/h<5, and |χ|≤7σ at atoms, yielding 35σ. The derivative sum has form B_C=2k+a l with integers |k|≤1, |l|≤2 (base jump sign absorbed). If not zero its absolute value is >3/5: use 13/10<a<4/3, cases k=0 or l=0 trivial, opposite signs with |l|=1 gives 2−a>2/3, with |l|=2 gives 2a−2>3/5; same signs larger. Hence B_C=0. Since a irrational, k=l=0 separately. All comparisons just made are strict rational bounds; verified by the companion program.

It follows that each cluster balances ordinary atoms and separately both T and S derivative counts exactly, even though geometric residues may only be approximately coincident. In particular e and −e in same cluster by T derivative balance; ordinary balance in that cluster forces BOTH v and −v labels there. So |v−e−j p|≤7σ for some integer j (circle chart); v−e=±h implies
    |h−m p|≤7σ
for integer m. Square derivative balance gives cluster-multiset equality of positives z,−(z+a) and negatives −z,z+a. Match z with z+a in same cluster, then |a−j p|≤7σ ⇒ |2a−n p|≤14σ. Otherwise match z to −z and remaining pair −(z+a) to z+a, giving |2z−j p|≤7σ and |2(z+a)−l p|≤7σ, subtract ⇒ same |2a−n p|≤14σ. Thus (146) entails

    |h−m p|≤7σ,   |2a−n p|≤14σ,    m,n∈Z_(>0).    (147)

Positivity of m,n follows from σ≤.01 and h>5/3, a>13/10. This proof covers all coincidences and reflection-fixed residues, no assumption of a lower bound on separation of all individual atoms (only separation of clusters). It applies for any choices of vertical phases.

### 48.2 Fixed-period and large-period contradictions

First p=8, σ0=1/100. Then p>8σ0 and (147) impossible because h+7σ0<2<8 while m positive. Thus if (141) holds with ε≤σ0³/10^5, then necessarily d>σ0²/10^4.

For arbitrary p≥τ0=10^(-12), choose σ=τ0^4/10^5=10^(-53). Again p>8σ. Assume (146). From (147) and h+7σ<2, 2a+14σ<3, obtain 0<m≤2/τ0, 0<n≤3/τ0. Eliminate p:
    |2a m−h n| ≤ 14σ m+7σ n ≤ 49 σ/τ0.
But h=a², and (2m)^4−3 n^4 is a NONZERO integer since a irrational. Factor difference of fourth powers to obtain
    1 ≤ |(2m)^4−(a n)^4|
      ≤ 4 max(2m,a n)^3 |2m−a n|.
With max(2m,a n)≤4/τ0 and a>1, we get
    |2a m−h n|=a |2m−a n| > τ0³/256.
Contradiction, since 49 σ/τ0=(49/10^5)τ0³<τ0³/256. The integer separation argument does not require p algebraic; p can be arbitrary real. All constants certified by rational arithmetic. Thus for every p≥τ0, if ε≤σ³/10^5, then d>σ²/10^4. This avoids enumerating the extremely large possible denominators m,n.

### 48.3 Explicit all-offset angular bound

Set
    κ0=10^(-166), d0=10^(-110).
Assume T has horizontal base, S axis-aligned, ||A_lin+I||≤κ0, and ||M−C0||≤κ0 for C0=C or −C. If d≤d0, then d<10^(-4) and (134) applies. Center A. For vertical component b_y of actual B:
* If |b_y|≤τ0, use p=8 and compare its shift to0, error ε≤8κ0+τ0≤σ0³/10^5 (σ0=.01). Also d≤σ0²/10^4. Fixed-period contradiction.
* Otherwise take p=|b_y|≥τ0 and retain B shift exactly as integer period. Error ε≤8κ0≤σ³/10^5, and d≤d0=σ²/10^4, σ=10^(-53). Large-period contradiction.

Hence uniformly ALL offsets, T/S positions,

    M_* ≤ h−10^(-110)                              (148)

whenever the stated two operator distances are at most 10^(-166). Strict inequality in fact follows from proof; display weak bound. Square axes may be parallel/perpendicular to the chosen T side, and either mirror orientation parallel or perpendicular to that side allowed. There is no restriction on horizontal offset, and no finite affine group assumption. The constant is not an estimate of the optimal width; it is a proved conservative explicit positive number, very much smaller than a practically useful numeric angle. The proofs of (140),(144) for all S orientations give a more general, but not numerically evaluated, positive width.

For a small non-axis-aligned square S' with same centroid and tilt angle ≤α0=d0/100=10^(-112) radians from this axis alignment, every point moves by at most R_S α0<α0. S' lies within the axis-aligned rectangle expanded by α0 on each side, so |S'\S|≤4a α0+4α0²<d0/2. For fixed T and moves any partial solution to S' trimmed by 1_S at each image loses mass at most |S'\S|, retains source capacities and fits S. Thus M_*'≤M_*+|S'\S|≤h−d0/2. This supplies an explicit square-angle interval too, without relying on a Lipschitz estimate of unknown densities. Companion code verifies the numerical tilt inequality.

### 48.4 Execution evidence

[round-11-certificate.py](https://github.com/tara-sooo/math/blob/04bcd0e9f8c7e761e338eb469ab96fcb6ab29dff/research/dudeney-curved/beta/round-11-certificate.py) actually executed with Python 3 using standard library Fraction only (and integer mod8). No floating-point arithmetic in file. Output:

    Cluster derivative margins and fixed-period obstruction: PASS
    All offsets, explicit angle and mass gap constants: PASS
    Square tilt band and even-lambda threshold: PASS
    BETA42 independent rational margin replay: PASS
    ALL EXACT RATIONAL CHECKS PASSED

Exit 0. Executed file 2724 bytes; SHA256 3f021ca070898559647de0c225c5864a9f884a2b1056e58817a291e7682939a0, Git blob 3acad071fca9f83832103c9537d879f2fe321ed7. Remote file at commit 04bcd0e9f8c7e761e338eb469ab96fcb6ab29dff read back with exact content equality and blob equality to the actual executed file. Run "python3 round-11-certificate.py" without -O. It verifies numerical rational margins and modular residues, not the symbolic cluster lemma or a finite grid of geometric poses. Complete continuous coverage of (148) follows from the mathematical projection identity, cluster construction and integer lower bound; the code checks the constants in those implications. No claim that δ_1,δ_2 from (144) have been numerically computed or that P6 finite matching enumeration executed this round. This analytic projection certificate substitutes for a prohibitively large uniform Hall enumeration and supplies an explicit strict deficit directly.

## BETA49. Consequences for the actual R6 torus-only infinite angle family

### 49.1 G41/R6 arithmetic cross-check

Use physical T-side axes, h=√3, let z=√(h−1), t=λ z for nonzero even integer λ, and
    ζ=(1+it)/(1−it)=c+i s,
    c=(1−t²)/(1+t²), s=2t/(1+t²).
This is G41's family in R6. Because t²=λ²(h−1), Q(c)=Q(h) (nonconstant rational fractional-linear relation invertible for c≠−1). Under h↦−h, c↦(1+λ²(h+1))/(1−λ²(h+1))<−1, since λ²≥4. A root-of-unity real part has all its conjugates in [-1,1]; hence ζ has infinite order. Also s gives t=s/(1+c), so Q(c,s)=Q(h,z)=K. This is a real number field with h=1+z², precluding negative-h real embedding. Its mixed infinite necessary cosine field/conjugate conditions are satisfied.

Recheck four square tests in K: h, h/2, h(1+c)/2, h(1−s)/2. Put F_b=Q(h), L=1+t². Last two square classes equivalent to h/L and h/(2L), since 1+c=2/L and 1−s=(1−t)²/L with t≠1. F_b(z)/F_b quadratic, z²=h−1 nonsquare because norm N_(F_b/Q)(h−1)=−2. For nonzero x∈F_b, square in K iff x or x/(h−1) square in F_b, by expanding (u+v z)^2 and 2uv=0. Norm h and h/2 are −3,−3/4; divided by h−1 give 3/2,3/8 nonsquares in Q. For the other two, N(L)=1−2λ²−2λ⁴=−Dλ, Dλ=2λ⁴+2λ²−1>0 and Dλ≡7 mod8. Norm h/L=3/Dλ and h/(2L)=3/(4Dλ) are not rational squares: otherwise 3Dλ integer square, but 3Dλ≡5 mod8. Their divided norms by h−1 negative. Thus all four square tests fail exactly for every nonzero even λ. The code checks all even λ residues modulo8 and the other numeric inequalities. This independently confirms the arithmetic input to R6. The structural inference D=Q=0 and all capped preserving torus material components is the integrated R6 theorem; we do not independently reconstruct its δ49/51/44 and circular-cap prerequisites. The new contradictions are fractional and do not require R6, but this identifies a concrete remaining circular-only family to which they apply.

### 49.2 Actual mixed mirror orientation and uniform forbidden range

In physical T-side complex axes, the necessary actual linear alignment from A11/J6 for infinite mixed rotations is
    m_ref=ω^j ζ^(-k), j∈{0,1,2}, k∈Z, ω=e^(2πi/3).
Indeed some actual H reflection axis parallel to a T side, so its multiplier one of ω^j, and preserving subgroup <ζ>. We use this as an inherited necessary condition, not assume B itself has aligned axis. For infinite ζ, the pair (j,k) is unique if it exists (a nonzero difference in powers giving torsion would imply ζ root of unity). Offsets not restricted. For all λ in above family the physical linear field remains K since m_ref generated by ζ and ω with h in K. If b≠0 in A-centered frame, actual pure translations are dense: B A B^-1 A is translation (1−ζ^-1)b, nonzero, because conjugation reverses rotation. Its conjugates under A supply a dense circle of rotated vectors; closed additive subgroup containing the circle contains its differences (full disk of positive radius), hence R². This verifies actual infinite/dense group property on nonzero b, independent of fractionally excluded geometry.

The elementary unit estimate
    |ζ+1|=2/sqrt(1+t²)<4/|λ|
uses sqrt(h−1)>1/2. Also for any integer k,
    |m_ref−ω^j(−1)^k|=|ζ^(-k)−(−1)^k|≤|k| |ζ+1|
by telescoping unit powers (negative exponents use inverse/conjugation). Comparison mirror ω^j(−1)^k lies in μ6, hence parallel or perpendicular to some T side. The theorem (144) now applies if
    |λ| ≥ 4 max(1,|k|)/κ*.                          (149)
This excludes every such parameter, for ALL b, all T/S centroids and square orientations. In particular for any fixed integer L0≥0 the compact angular region (144) gives exclusion of the ENTIRE infinite tail of the even-λ family with |k|≤L0 once |λ|≥4 max(1,L0)/κ*. The threshold is strictly finite by the proof of κ*>0, not evaluated numerically. Both positive and negative λ included. This is not perturbation of a single finite affine example: the proof eliminates all affine offsets and placements uniformly on a continuous angular neighborhood intersecting this infinite family.

In necessary-condition form, for any actual solution in this family with |λ|≥4/κ*,
    |k| > κ* |λ|/4
must hold (else (149)). More exactly such a solution must satisfy
    dist(ζ^k, μ6)>κ*                                (150)
because dist(m_ref,μ6)=dist(ζ^k,μ6) and |ζ+1|≤κ*. For fixed such λ this excludes infinitely many other k too by density of the irrational rotation powers, even beyond the simple linear lower bound (149). We do not claim |k| bounded a priori from actual alignment. The unrestricted k case is NOT settled by these exclusions; large k can give mirror angles away from every comparison axis. In particular near-half-turn ζ alone does not guarantee B near an aligned mirror.

For the subclass with S side parallel to the chosen comparison T side (or tilt at most 10^(-112) radians from it), use explicit κ0 from (148). Then the completely numeric threshold
    |λ| ≥ 4 max(1,|k|)·10^166
suffices, with respective mass gap d0 or d0/2. This bound is coarse, but proof valid for each such λ,k and every b and centroid. No assertion of full support or A11/A12 flags for specific allowed parameters is made; excluding the entire region automatically excludes any that satisfy these additional conditions. The four-square-failure premise distinguishes the R6 torus-only family, but is not required for (144),(148).

## 6. Source ledger and status

- [Round 11 synthesis](https://github.com/tara-sooo/math/blob/5d7a1804445fdaa1b92b592ae8c9dd9ca66341c3/research/dudeney-curved/round-11-synthesis.md), R6 and §11 assignment. The R7/8 original topology and material gap budgets remain orthogonal to the new fractional proof; no claimed independent audit of them.
- [Own R10](https://github.com/tara-sooo/math/blob/9271e288891e6eb001853c6ad0cfc475a6782c09/research/dudeney-curved/beta/round-10.md), live β branch blob 111906ae938022b35cf715030e52a2836cbd8b21 verified. BETA42 partial corner/center estimates, main projection and lattice geometry and rational margins rechecked. BETA43 adapted to projected circles with explicit normalization. BETA44/45 prior crystallographic neighborhoods remain; new rectangular near-half-turn theorem doesn't require BETA28/29 positive minima or rational offset-direction tube.
- [Own R2](https://github.com/tara-sooo/math/blob/1a1061c8ae22bd7c8fef50b3418522da5ca62599/research/dudeney-curved/beta/round-02.md), BETA5–6 actual profile derivative formulas, constant criterion and symmetric tent nonconstant exclusion read, principal needed cases rederived in §§1.2,47.1–3. The new use of TWO independent periods is not the earlier one-dimensional rank-one family classification.
- [Own R8](https://github.com/tara-sooo/math/blob/f3d69fdf8d2770bd6ef801365e283bd2426d04e4/research/dudeney-curved/beta/round-08.md), BETA33 weak-* partial optimum; [own R9](https://github.com/tara-sooo/math/blob/116cca2245f77b49adaf811609d6c3e2bc92013c/research/dudeney-curved/beta/round-09.md) P6 audit/BETA40 continuity and target trimming. New (142),(143) direct projection proof, not a P6 finite matching execution.
- [Gamma R10](https://github.com/tara-sooo/math/blob/9f8a953e799fa118e733fa326cbba518acc4a16a/research/dudeney-curved/gamma/round-10.md), actual G41 explicit family and square classes read with R6 integrated scope; arithmetic independently checked in §49.1. A11/J6 reflection alignment and I1 canonical half weights inherited. No independent audit of G38–40 enumeration.
- [Companion exact checks](https://github.com/tara-sooo/math/blob/04bcd0e9f8c7e761e338eb469ab96fcb6ab29dff/research/dudeney-curved/beta/round-11-certificate.py), executed exit0; exact remote content and executed blob verified (details §48.4).
- Elementary distributional derivatives, Fubini, compactness, quintic C² cutoff, integer fourth-power separation, quadratic-field norms. No external literature search or novelty/publication claim, no Lean, no external polygon theorem rebuild, no global Hall search or QE. The mathematical arguments give full continuous coverage of the stated regions, not empirical predictions. All new exclusion results independent of external I6/J3 and the Jordan topology; R6 only identifies torus-only arithmetic types.

Audit priorities: (i) repeated/symmetric projections and independence of J and derivative atoms including fixed residues; (ii) nonconstant horizontal matching and rational independence; (iii) simultaneous rectangular periods and shared unordered square projections; (iv) projected comparison smoothing/dual normalization and compact small-component/large-component dichotomy; (v) cluster partition for coincident atoms, derivative bounds and exact balance of integer coefficients; (vi) number-theoretic lower bound and explicit margins; (vii) even-λ arithmetic, actual reflection multiplier and exponent restriction. The numeric margins were actually executed, not merely proposed.

Remaining cases: no exclusion of entire mixed infinite family with arbitrary mirror direction near half-turn, no bound on alignment exponent from actual exterior flags or torus geometry, no elimination of all torus components or noncircular rank2 components, no full preserving algebraic exclusion. R6 even-λ family with |k| beyond forbidden range and ζ^k away from μ6 remains; other mixed algebraic angles remain, as do preserving circular-only groups. BETA47 provides exact positive algebraic definitions for arbitrary-square-angle exclusion width, not computed numerical values; BETA48 explicit width extremely conservative. Next promising goal combine actual A11/A12 translation conditions with (150), or derive rectangular separation without T alignment; use actual material center/endpoint geometry to constrain k. No blind finite-order global search (finite H actual cases already closed δ50). No other role/parent/main branch changes. Main minimum still in {3,4}.
