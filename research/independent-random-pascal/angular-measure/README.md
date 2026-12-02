# Angular-measure hierarchy and exact exponent exclusions — 2026-12-02 JST

Independent research branch based on 9e6895f009846184939b31e16089468236741727. No Lean sources, existing research files, workflows or other branches were modified. The new theorems are paper proofs plus exact-arithmetic certificates, not Lean kernel proofs. No literature-priority claim.

## 1. Model and result

Write q=1-p, rho=1-2p, and Y_i=X_i+X_(i+1) with probability p, |X_i-X_(i+1)| otherwise, independently over i and time. The ambient space is Omega=[0,infinity)^Z minus the identically zero profile. We consider a shift- and time-invariant sigma-finite Borel measure M with M(cE)=c^(-s)M(E), s>0, and M(X_i>1)=1. This normalization (finite positive coordinate-tail intensity) is part of the class: the result is not a statement about arbitrary sigma-finite homogeneous measures with infinite coordinate-tail intensity.

The 13 lower-exponent and 21 higher-exponent certificates here are all actually accepted by exact arithmetic on their entire closed (p,s) rectangles, not merely on sample grids. Combining them with the two-step amplification bound gives the following necessary ranges of the critical exponent of a nonzero finite-mean stationary integer law. The upper endpoints of each p row can be assigned to the next row to obtain its stronger bound; the last p endpoint is included.

| p range | necessary s (assuming a finite-mean stationary integer law) |
|---|---|
| 0.125 <= p < 0.15 | 1 <= s < 3.2 |
| 0.15 <= p < 0.175 | 1 <= s < 2.6 |
| 0.175 <= p < 0.1794 | 1 <= s < 1.99 |
| 0.1794 <= p < 0.185 | 1 <= s < 1.92 |
| 0.185 <= p < 0.19 | 1 <= s < 1.845 |
| 0.19 <= p < 0.195 | 1 <= s < 1.79 |
| 0.195 <= p < 0.198 | 1 <= s < 1.74 |
| 0.198 <= p <= 0.19805 | 1 <= s < 1.69 |

The actual computation excludes normalized homogeneous M on [0.175,0.19805] x [2,4.2], [0.15,0.175] x [2.6,4.6], [0.125,0.15] x [3.2,4.6], and the lower boxes in certificates.json and extra.json. The tail bound itself also obstructs normalized homogeneous M above the upper cutoff. In particular the previously established quadratic obstruction p_star=0.17940063661184... is reproduced and improved (s=2 at p=0.175 is excluded). There is no improved p-only divergence boundary: s=1 is not excluded at any new p. The existing p>=0.19805 original-divergence certificate is separate and was not re-run here. No stationary integer law or global homogeneous counterexample for p>0 has been constructed.

## 2. Complete angular hierarchy

For any finite consecutive interval I of size r, define D_I(X)=sum_(i in I) X_i^s. On D_I>0 let u_i=X_i^s/D_I. Define alpha_I(B)=M(D_I>1,u in B). It is finite since D_I>1 implies some X_i>r^(-1/s). Homogeneity implies the joint law on D_I>0 is alpha_I(du) D^(-2)dD: the tail on every angular B scales exactly as 1/D, which determines the measure on radial intervals and hence on their products. In particular integral u_i d alpha_I=M(X_i>1)=1 and alpha_I(Delta_r)=r. Shift invariance identifies alpha_I for equally sized intervals.

For J contained in I, let b=sum_(i in J)u_i. For continuous f on Delta_|J| define P_J f(u)=b f(u_J/b) when b>0 and zero when b=0. Then integral f d alpha_J=integral P_J f d alpha_I, by the substitution D_J=bD_I. For r output sites and r+1 input sites, given each coin word e let z_i=|u_i^(1/s) +/- u_(i+1)^(1/s)|^s, Z=sum z_i. Define T_(p,s) f(u)=E_e[Z f(z/Z)], with the zero-output term defined as zero. Then stationarity is integral f d alpha_r=integral T_(p,s) f d alpha_(r+1). Both P and T are continuous even at the faces where their weight vanishes: boundedness of f controls the product. T is jointly continuous in (p,s,u) on compact parameter sets bounded away from s=0. All equations are linear in the finite measures. Prefix and suffix projections suffice, since arbitrary subinterval projections are their compositions. Imposing all continuous tests is equivalent to equality of finite Borel measures; rational polynomials in u form a countable dense test family by Stone-Weierstrass.

### Theorem A (extension and completeness)

For fixed p>0, s>0, the following are equivalent:
(i) a normalized homogeneous M as above exists;
(ii) there is a family (alpha_r) for every r satisfying the displayed normalization, projection and time identities;
(iii) for every finite R there is a family of widths 1,...,R satisfying all identities whose windows fit in R.

(i) => (ii) is the radial construction; (ii) => (iii) is restriction.

(iii) => (ii): for every r the positive measures of mass r on compact Delta_r form a weakly compact space. The coordinate integral conditions are closed. Take the product of these spaces. Each identity involves finitely many widths and continuous integrands, hence is closed. The assumption gives the finite intersection property; extend a finite feasible family arbitrarily on unused widths. Compactness gives a simultaneous solution.

(ii) => (i): first define finite-window radial measures M_I on [0,infinity)^I minus zero by alpha_I(du) D^(-2)dD and X_i=(D u_i)^(1/s). These have the correct weighted projections on nonzero subwindows; they need not be ordinary sigma-finite projective marginals at the all-zero window. Avoid that obstruction by localizing to the patches C_j={X_j>0}. For every interval I containing j define a root probability nu_(I,j) on R_j=1 by taking u with law u_j alpha_I(du) and R_k=(u_k/u_j)^(1/s) on u_j>0. Its mass is exactly 1. Under a restriction J containing j, u_j=b*(u_J/b)_j and the projection identity gives consistency. Hence the countable-product Kolmogorov extension theorem gives a probability nu_j on root-normalized profiles with all coordinates finite. On C_j set M_j equal to the law of X=t R with nu_j(dR) s t^(-s-1)dt. Its finite-window projections on C_j agree with M_I: substitute t=(D u_j)^(1/s), whose density is u_j D^(-2)dD. For any two roots j,k the restrictions of M_j and M_k to C_j intersect C_k coincide. Indeed on finite windows containing both roots they are restrictions of the same M_I; restrict further to X_j>1/n (finite mass n^s) to invoke uniqueness from cylinders, then increase n. The measures glue on the countable cover C_j by disjointifying the cover in an enumeration of Z. The resulting M is sigma-finite since M(X_j>1/n)=n^s, and shift invariant and homogeneous by the same finite-window uniqueness. It is normalized.

For time invariance, a test on a nonzero output interval J depends on its input ancestor interval I=J plus the right neighbor. Zero input on I makes zero output on J, so it contributes nothing on the nonzero output patch. On nonzero input I, use the radial law and D_out=D_in Z; the T identity gives exactly the output radial measure M_J on the nonzero patch. This determines MP=M by cylinders on X_j>1/n, for all j,n, hence on Omega. A nonzero profile remains nonzero almost surely: finite positive support has a nonzero boundary child, while infinitely many positive sites provide infinitely many independent opportunities for a plus coin to retain a positive child. Thus there is no lost mass to the omitted all-zero profile for p>0. This finishes the extension.

In particular, if no M exists then some finite width is already infeasible. This argument does not assume tightness of unweighted coordinate ratios or an ordinary probability law on the whole profile.

### Theorem B (finite strict continuous dual certificates)

It is convenient to use the alternative simplex S_R={x_i>=0,sum x_i=1}. A continuous test f on Delta_k is lifted to the degree-s homogeneous function H(x)=D_k(x) f(x_i^s/D_k(x)), H(0)=0. For each k<R and each position i=0,...,R-k-1, take the residuals
S_(i,H)=H(x_(i+1),...,x_(i+k))-H(x_i,...,x_(i+k-1)),
T_(i,H)=E H(Y_i,...,Y_(i+k-1))-H(x_i,...,x_(i+k-1)).
They are continuous and homogeneous. A probability beta on S_R with all residual integrals zero exists iff the finite angular hierarchy through width R is feasible. To see the conversion from alpha_R to beta, map u to x=u^(1/s)/sum u^(1/s), weighting by (sum u^(1/s))^s, then normalize. Conversely, let I(H)=integral H(x)d beta; the one-site shift residual gives common I(x_i^s)>0 (because sum x_i^s is everywhere positive). Rescale beta by its reciprocal. Map x to u=x^s/D_R, weighting by D_R; this produces alpha_R of mass R and the correct coordinate moments. Obtain every smaller angular measure by projection. All projection-location identifications and time identities follow from the S and T residuals. Conversely they imply zero integrals.

If the finite-width hierarchy is infeasible, the closed equalities on the compact probability space of S_R have a finite infeasible subsystem, even using only rational-polynomial angular tests. For its finitely many residuals g_1,...,g_m, the possible expectation vectors form the compact convex hull of {g(x):x in S_R}. It excludes zero, so strict separation gives a real coefficient vector c and epsilon>0 with sum c_l g_l(x)>=epsilon for every x in S_R. Compactness bounds the g_l; approximate c by rationals while retaining strict positivity. Homogeneous extension gives sum c_l g_l(x)>=epsilon (sum x)^s for every nonnegative input. Conversely integrating any such certificate contradicts the residual equalities. No sign assumption on individual H is required.

This gives a complete hierarchy of *finite* dual certificates, in the mathematical sense. It does not guarantee a useful bound on R, degree, coefficient size or running time. If a fixed compact parameter set is entirely infeasible, each strict certificate extends to a neighborhood by joint continuity in (p,s,x); a finite subcover exists. Rational parameter boxes and valid interval checks can exploit that fact. An arbitrary set containing feasible points cannot be covered this way.

## 3. General outer LP and rigorous discretization

Use monomials f(u)=product u_i^m_i. The lift is H_m(x)=product (x_i^s)^m_i / (sum x_i^s)^(sum m_i-1), with the zero convention. A cell is the intersection of S_R with a coordinate box of mesh 1/n. Tighten its coordinate endpoints using sum x=1. For rational s>0, exact rational enclosures of powers give enclosures of each H; where the denominator lower bound is zero, use 0<=H<=D. For fixed finite test families these bounds converge uniformly as the mesh and power enclosure error go to zero: away from D=0 this is ordinary interval continuity, and near D=0 H<=D. Apply to the input and every independent coin choice. This gives certified bounds L_(lj)<=g_l<=U_(lj) on every cell j. An actual beta induces a nonnegative cell-mass vector w with sum w=1 (assign shared faces deterministically) satisfying sum_j L_(lj) w_j<=0<=sum_j U_(lj) w_j. Thus the resulting LP is an *outer* relaxation. An exact separating certificate uses nonnegative coefficients on the signed residuals g_l,-g_l such that their sum of certified cell lower bounds is strictly positive on every cell. Floating-point LP is used only to propose coefficients; their rationalized values are independently checked on all cells. If a strict finite dual exists, sufficient refinement and rational rounding must eventually succeed, since the lower-bound errors tend uniformly to zero. This is a semidecision procedure for nonexistence at fixed computable p,s; for computable nonrational parameters use rational parameter enclosures and joint continuity. The implemented general outer.py uses fixed rational p,s and Q=10^9; for full convergence Q must also be allowed to increase.

outer.py supports arbitrary finite R, degree and mesh for rational p,s. It was tested on p=4/5, s=1, R=2, n=20, degree=2 (58 covering cells, 2 residuals), generating outer-example.json and independently rechecking exact margin 1615384599/10000000000. At p=.175, s=2, R=3, n=8, degree=2 the outer LP did not separate (127 cells, 14 residuals, floating candidate margin -0.09232954625929754); this is not a proof of actual angular feasibility. The specialized exact verifier below is far stronger for that example.

### Explicit obstruction to width-two searches

There is an exact width-two feasible family for every p 2^s<=1. Let alpha_1=delta_(1), and alpha_2=lambda*2 delta_(1/2,1/2)+(1-lambda)*(delta_(1,0)+delta_(0,1)), with lambda=1/(2-p 2^s). It has total mass 2, both coordinate moments 1, and the expected weighted output mass is lambda p 2^s+(1-lambda)2=1. The only width-one angular test is a constant, so every width-two constraint holds. This includes the entire requested interval p_star<=p<.19805, 1<=s<=2. Thus one-site balances cannot suffice: width three is the first possible angular obstruction. This finite feasible family is not a global stationary homogeneous measure.

## 4. Relation to local potentials at s=1

The preceding dual has the usual local-potential form in arbitrary width. Combine all time tests, padded at their respective positions, into one degree-s homogeneous F on R-1 consecutive sites; combine spatial residuals into one coboundary h(left)-h(right) on the same width (sum all padded shorter coboundaries). Replace F(left) by [F(left)+F(right)]/2 by absorbing the difference into h. Thus the certificate is
E F(Y)-[F(left)+F(right)]/2+h(left)-h(right)>=epsilon (sum x)^s.
Every such continuous certificate is a finite angular dual. At s=1, continuous degree-one homogeneous functions can be uniformly approximated on the sum-one simplex by piecewise-linear functions on finite triangulations, extended homogeneously. Errors in the residual are bounded by the uniform approximation error times the sum of the local inputs/outputs, so strict positivity persists. Consequently the full hierarchy at s=1 does not give a different obstruction principle from arbitrary-width degree-one PL potentials with spatial coboundaries. The new parts are completeness, systematic selection of width/test families, and rigorous treatment of genuinely nonlinear s. Restricted dictionaries of absolute linear forms are not automatically all PL functions in higher dimension.

At s=1 a strict certificate also gives direct original-triangle divergence: sum it over all translated input windows on the zero-padded finite row. h telescopes, each F window is counted once, and the RHS is epsilon R times the row mass. The signed F-sum is bounded in absolute value by K times the row mass for finite K. The boundary-one row has mass at least 1, so expected F-sum grows by a positive amount each step, eventually is positive and thereafter grows geometrically. This explains why an s=1 exclusion at a new p is already a substantial original-divergence result.

## 5. Reproduction of the quadratic threshold

Use I(H)=integral H(u^(1/s))d alpha on a common window for each degree-s local H. This is a finite linear functional with ordinary Cauchy-Schwarz for products of functions of degree s/2. At s=2, I(X_i^2)=1. The one-site time balance gives c=I(X_0 X_1)=1/(2rho) if rho>0. Put K=I(min(X_0,X_1)^2), v=4pq. From min*max=X_0 X_1 and I(max^2)=2-K we have c^2<=K(2-K). Since adjacent update coins are conditionally independent, their conditional means m_i satisfy I(m_i^2)=1-vK (conditional variance is v min^2), and stationarity plus Cauchy-Schwarz gives c=I(m_0 m_1)<=1-vK. If rho<1/2, c>1 is impossible (rho<=0 is excluded by the balance itself). Otherwise K>=1-sqrt(1-c^2), hence
1/(2rho)<=rho^2+(1-rho^2)sqrt(1-1/(4rho^2)).
On rho in (1/2,1) the left decreases strictly and the right increases strictly. Their unique intersection satisfies 9rho^4-4rho^3-6rho^2+2=0 with 1-2rho^3>0. analytic.py checks the quartic signs at .6411987267763 and .6411987267764 and the side condition in exact rationals. Thus p_star is between .1794006366118 and .17940063661185. For p>p_star the inequality is impossible. Equality also impossible: equality in the min/max Cauchy bound forces every nonzero adjacent pair to have min/max=d=sqrt(K/(2-K)) in (0,1); no positive-zero adjacent pairs, hence full support M-a.e. A triple with this pair constraint yields positive outputs and their ratios across the four independent coin choices have at least three distinct values, since changing either coin multiplies the ratio by k=(1+d)/(1-d)>1 or its inverse. At least one ratio differs from d and 1/d, contradicting the stationary support constraint. This reproduces the inherited proof, including the critical equality. The new certificates exclude s=2 already at p=.175 and yield open bands in s.

## 6. Specialized five-coefficient dual, exact verification

For s>0 and j=0,1,2,3 let k_j=j/4, H_j(a,b)=[min(a,b)-k_j max(a,b)]_+^s. Define
F_s(a,b)=c_0(a^s+b^s)+sum_(j=0)^3 c_(j+1) H_j(a,b),
G_(p,s)(a,b,c)=E F_s(Y_0,Y_1)-[F_s(a,b)+F_s(b,c)]/2.
All certificates here use only these two-site test functions, with a three-site input. Reflection symmetry removes any need for a coboundary in these examples. The angular integral of G is zero by the projection and time identities. A certified strictly positive lower bound on the full sum-one input simplex therefore contradicts stationarity. There is no need for F_s to be nonnegative. On the u simplex the corresponding angular test is F_s(u^(1/s)).

Example at p in [.175,.19805], s=2:
(c_0,c_1,c_2,c_3,c_4)=(.39868,-.88403,1,.31768,-.66243).
The exact lower bound from verification.log is 127670166531/80000000000000000>0 on all a,b,c>=0, a+b+c=1. This is stronger than merely a sampled LP margin.

The candidate finder search.py uses a finite input grid and maximizes the strict margin with coefficients in [-1,1]. search_boxes.py also includes the endpoint and middle Bernstein coefficient matrices at both exponent endpoints for robust box search. The 13 low-exponent coefficient vectors were regenerated exactly as rational numbers, after decimal rounding. search_high.py uses the analogous robust search for higher exponents; refine_high.py bisects exponent intervals if verification fails. Only accepted boxes are in high-verified.json. The interrupted search at p=.125 with s>=4.6 and the p=.1 candidates were not accepted here, and are not claimed as exclusions. The analytic bound below makes the former continuation unnecessary for the displayed p>=.125 result.

The independent verifiers verify.py and verify_high.py use only Python standard library. They construct a rational hyperplane arrangement on the two-dimensional simplex: include a=b, b=c, all possible linear forms for Y_0,Y_1 (plus and each sign of minus), their mutual comparison and their hinge thresholds for all four k_j. Exact half-plane clipping partitions the simplex; triangulate each convex polygon by a fan. The 930 initial triangles cover the entire simplex including boundaries. Every nonnegative argument t raised to the power s is affine on each triangle, with 0<=t<=1. Midpoint subdivision preserves affinity and coverage.

For rational t=n/d and exponent s=A/B, enclose t^s by [m/Q,(m+1)/Q] using exact integer comparisons m^B d^A<=n^A Q^B<(m+1)^B d^A. The float computation only seeds m; the code adjusts and checks both inequalities exactly. t=0 and 1 are handled exactly. Rational p interval [p0,p1] gives three exact Bernstein coefficients for each product of two coin probabilities. For probabilities with endpoint values a,b and d,e these are ad,(ae+bd)/2,be. The polynomial G in p is a nonnegative Bernstein-weight combination of the resulting three coefficient functions. Thus it suffices to prove all three positive.

For each coefficient function sum w_l t_l^s, first lower-bound its values at the triangle vertices and both s endpoints using the power enclosures, choosing the correct endpoint for the sign of w_l. For any t in [0,1], the second derivative with respect to s of t^s is t^s log(t)^2 (zero by extension at t=0), bounded above by 4/(e^2 s_min^2). For s_min>=1.5 use 1/3; for s_min>=2 the high verifier uses 4/(7 s_min^2), since e^2>7. A positive coefficient can therefore contribute at most w_l*(s1-s0)^2 times this curvature bound divided by 8 to the deficit below the linear interpolation in s. Negative coefficients are concave in s and do not need a deficit bound.

Next bound the spatial interpolation deficit at fixed s. For 1<=s<=2 the Jensen gap of t^s with t ranging in [a,a+h] is at most h^s/4. Indeed the chord gap at a+theta*h decreases as a increases, by concavity of t^(s-1); at a=0 it is h^s(theta-theta^s)<=h^s theta(1-theta)<=h^s/4. For barycentric interpolation, the gap is no larger than the chord gap. Use the rational power enclosure of h^(7/4) for s_min>=7/4 or h^(3/2) otherwise, both upper bounds for h^s. For s>=2 use spatial curvature s_max(s_max-1), so the chord gap is at most s_max(s_max-1) h^2/8. Sum these deficits only over positive coefficients. The resulting exact rational lower bound is valid for every point of the triangle and the whole parameter rectangle. Accept only if strictly positive; otherwise subdivide into four triangles, or fail explicitly at the depth limit. The subdivision and bound arithmetic use Fraction, with all accept/reject decisions exact. Printed decimals are illustrative. No grid-only infeasibility is accepted.

## 7. Combining with the high-exponent upper bound

For a central ancestor x=1, keep only the final-plus two-step outcome. The expected s-power of that contribution, with value zero on final-minus, has lower bound p^2(2-p)2^s (s>=1) from the all-plus first row and the average of the two mixed first-row outcomes. Thus stationary I implies p^2(2-p)2^s<=1. For the inherited stronger coefficient L_s(p), minimize this contribution over both outer ancestors a,b>=0. The expectation is convex and symmetric in a,b; averaging them reduces to a=b=r, and r can be restricted to [0,1]. Enumerating the first coins gives
L_s(p)=p*2^s*[2pq+min_(0<=r<=1)(p^2(1+r)^s+q^2(1-r)^s)].
For p<=1/2, s>1, the minimum is p^2*2^s/(1+(p/q)^(2/(s-1)))^(s-1), by differentiating. This derivation and stronger bound are in CHARACTERISTIC_MASS.md. In particular the necessary s of any finite-mean integer law satisfies s<log_2(1/(p^2(2-p))) by the strict improvement there.

For p>=.175, the simple bound already excludes s>=4.2; for p>=.15 it excludes s>=4.6. analytic.py checks these rational-power inequalities exactly. At p=1/8 and s=23/5=4.6, bound (p/q)^(5/9)<7/20 by integer powers. Combining rational power enclosures gives
L_(23/5)(1/8)>=1790532035156250/1700294133952129>1.
The final-plus contribution is nondecreasing as p increases (couple first coins monotonically, then multiply by p). And at any fixed inputs and p, a uniform moment lower bound >1 at exponent s0 implies the same for s>=s0 by Lyapunov's inequality, using the random variable set to zero on final-minus. Restoring central x by homogeneity and integrating proves exclusion for all p>=1/8 and s>=4.6. This joins the [3.2,4.6] computed band. For p<1/8 the inherited L_s(p)<=1 and upper exponent bound still apply; no new certified box below p=1/8 was completed.

## 8. Reproduction, limitations and next work

From this directory, Python 3.9+ (math.lcm) is sufficient for exact verification. NumPy and SciPy/HiGHS are needed only for searches.

    python verify.py certificates.json
    python verify.py extra.json
    python verify_high.py high-verified.json
    python analytic.py
    python outer.py --check outer-example.json

The exact acceptance output is in verification.log, extra.log, high-verified.log and analytic.log. The general outer example was independently rechecked; invalid p was rejected after adding parameter validation. To regenerate low candidates: python search_boxes.py (outputs candidates.json); verify them with verify.py. To explore higher candidates: python search_high.py then python refine_high.py; the latter writes high-verified.json incrementally, so use a scratch copy if retaining the published accepted set. The search_high.py generation was executed; the refinement run was interrupted after accepting the 21 boxes stored here, while splitting the next higher-s box. The high-verified.log contains its PASS lines. The low and high verifiers were run independently of the LP solver. Code and certificate/log blobs were read back from GitHub and matched the tested local blobs; the mathematical extension/duality proof in this note has not been formalized in Lean.

The missing regions in the table remain unresolved. In particular:
* No s=1 certificate at a new p. Width two is provably feasible as above, and width-three input using the restricted five-function family does not give a positive sampled margin at s=1 in the requested range. This is not an exact infeasibility result for all width-three potentials.
* For 1<=s<2, expand the two-site angular basis beyond hinges (rational polynomials on the u simplex, or certified piecewise approximations), and search general widths with both spatial coboundaries and time tests. Use strict dual separation to adaptively add residuals/cells, not just repeat a fixed grid.
* Width-four and larger should exploit projection consistency before increasing grid dimension: moments supported on overlapping subintervals, multiple update times, independent-noise identities and rational cell refinement. Multi-step tests follow from the full one-step hierarchy but can accelerate finite truncated test searches.
* The inherited critical-tilt construction in TAIL_TRANSPORT.md is the necessary link from a finite-mean integer law to M; an actual homogeneous solution, if one exists, need not arise from integers. Integer-origin constraints coupling magnitudes to parity or lower scales may be needed (the independent profinite-mark obstruction in CHARACTERISTIC_MASS.md remains).
* No full all-p proof, no global feasible law for p>0, no Lean formalization, and no new p-only threshold is claimed.

Pinned sources:
- CHARACTERISTIC_MASS.md: https://github.com/tara-sooo/math/blob/9e6895f009846184939b31e16089468236741727/research/independent-random-pascal/CHARACTERISTIC_MASS.md (homogeneous representation, quadratic obstruction, stronger amplification)
- TAIL_TRANSPORT.md: https://github.com/tara-sooo/math/blob/af9cfe26ab7b045d0fc857892858805f8cb3e27d/research/independent-random-pascal/TAIL_TRANSPORT.md (critical-exponent necessary transport)
- README.md: https://github.com/tara-sooo/math/blob/4a2b6795b695f963b8e829fe38f9513fa6a0f639/research/independent-random-pascal/README.md (integer LP and original-triangle bridge)
- existing PL certificate: https://github.com/tara-sooo/ChatGPT-Context/blob/1b09c26502b50c1ce4259b729bb74b5a99d14eaa/artifacts/pleccative-math/verify_pascal_19805.cpp (comparison only; not rerun)
