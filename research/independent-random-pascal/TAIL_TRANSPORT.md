# Tail transport and collective profiles — 2026-12-02 JST

Independent continuation of [README.md](README.md) and [LARGE_SEEDS.md](LARGE_SEEDS.md), base fb37b65e3580fece4b3e132d952a4a427e6baef9. Model: independent coins, f(a,b)=a+b with probability p and |a-b| with probability q=1-p; Y_i=f(X_i,X_{i+1}). All profiles nonnegative. No Lean files/workflows changed. New results are paper proofs; no all-p divergence proof or finite-mean integer stationary construction. No external literature-priority claim.

## 1. Recheck of inherited inequalities and hard tail Palm laws

Assume a nonzero space/time stationary integer law mu with finite first moment and IID fair parity (most results need only nonzero law). For p>=1/2 the mean identity m=2m-2q E min(X0,X1) implies either m=0 or, at p=1/2, X0=X1 a.s., incompatible with fair IID parity. p=1 in original triangle is elementary. Below take 0<p<1/2.

The two-step center gadget from README is valid for arbitrary neighbors: for a,x,b the sum of the two mixed-first-coin plus-final outcomes is x+a+|x-a|+x+b+|x-b|>=4x, and the all-plus outcome >=2x. The disjoint favorable events have total probability >=p^2. Thus for all real u>=0,
F(2u)>=p^2 F(u) (either strict or non-strict tail consistently),
G(2u)>=2p^2 G(u), H(2u)>=2p^2 H(u),
where G=E[X 1_(X>u)], H=E[(X-u)_+]. The latter two follow by multiplying the event bound by the corresponding monotone function at 2x, then averaging. Unbounded support follows. For u>0, H(u)>=p^2 u Pr(X>=u), so G(u)<=C H(u), C=1+p^-2. Dyadic tail integration proves E X^r=infinity for r>=2 log_2(1/p) (including equality).

Write a=max(X0,X1), b=min(X0,X1), h(x)=(x-u)_+. Exact gains/losses relative to h(a)+h(b) are
g_+=h(a+b)-h(a)-h(b) = min(b,u) if a>u, else (a+b-u)_+;
g_-=h(a)+h(b)-h(a-b) = h(b)+min(b,h(a)).
Both nonnegative. Stationarity yields the exact identity
H(u)+p E g_+ = q E g_- <= 2q E[b 1_(a>u)].
This rederives and strengthens the inherited overlap bound J>=H/(2q). The inherited finite-cone interaction inequality also follows: for a unique high ancestor j, same-coin coupling to single seed gives error <=sum_(k!=j) binom(t,k) X_k by the 1-Lipschitz inequality in each argument. Integer single-seed coefficient Z gives h(Z X_j)>=Z h(X_j). Sum over disjoint unique-high events and use union bounds on their complements, exactly as LARGE_SEEDS section 6. This does not neglect cancellations. Previous isolated-seed logarithmic-time coupling and run-of-plus amplification follow from the same Lipschitz bound and the edge value 1 in the zero-background process; these are not regenerative in correlated background.

Hard tail law nu_u has density X0 1_(X0>u)/G(u), R_j=X_j/X0. Independently,
E_nu R_j = E[X_j 1_(X0>u)]/G(u)
<= (G(u)+u Pr(X0>u))/G(u) = 2-H(u)/G(u) <= 2-1/C.
Thus product tightness on [0,infinity)^Z by coordinate Markov bounds and summable error allocations. Every u_n->infinity has a subsequence with weak limit, R0=1, finite coordinates a.s. and same moment upper bounds by truncation. No regular variation. Uniform integrability of R_j is NOT automatic.

Stronger directed overlap at EVERY distance d>=1: from common ancestor X_d force plus on both extremal paths for d steps (2d distinct coins), so both descendants at 0,d >=X_d. By stationarity,
E[min(X0,Xd) 1_(min(X0,Xd)>u)] >= p^(2d) G(u).
Hence E_nu[min(1,R_d) 1_(X_d>u)]>=p^(2d), and E_nu min(1,R_d)>=p^(2d). Same for negative d. Every hard-tail limit inherits the latter bounded-continuous inequality. In particular P(R_d>=p^(2d)/2)>=p^(2d)/2. A comparable neighbor need not be assumed isolated; no assertion of independence or that the entire cluster is connected.

Exact threshold transport, for any bounded Borel profile test phi. Allocate output y>u among its parents whose values exceed u/2, proportional to those parent values. Let R~nu_(u/2), U=(u/2)/X0, Z_i=f(R_i,R_(i+1)) with fresh coins, theta_j the shift with (theta_j R)_k=R_(j+k). Then
E_nu_u phi = [G(u/2)/G(u)] E_nu_(u/2) E_coins sum_(i=-1,0)
 [ Z_i 1_(Z_i>2U) / (1+R_b 1_(R_b>U)) * phi(theta_i Z/Z_i) ],
where b=-1 for i=-1 and b=1 for i=0; zero terms interpreted as zero. Proof: output>u requires at least one eligible parent, and allocations sum to output mass; recenter each allocated term at its parent using spatial stationarity. Ratios bounded by 2, since an ineligible parent is <=u/2<root. G(u/2)/G(u) lies in [1,1/(2p^2)]. This formula retains threshold crossings instead of treating nu_u as stationary. For a sequence of scales, simultaneous subsequential limits of (R,U) at u*2^k and these ratios exist by diagonal tightness. Hard-cutoff indicators may have atoms at their boundaries, so the unmarked limiting formula need not follow by weak convergence.

A continuous alternative gives a genuine multiscale limit without that issue. Let c(z)=0 for z<=1/2, 2z-1 for 1/2<z<1, 1 for z>=1. W_u(x)=x c(x/u), D(u)=E W_u(X0), eta_u density W_u(X0)/D(u). D between G(u) and G(u/2) (endpoint at x=u immaterial to inequalities). R moment bound <=2G(u/2)/D(u), hence tight, and U=u/X0 in [0,2]. At input scale u/2 the exact formula above becomes
E_eta_u phi = [D(u/2)/D(u)] E_eta_(u/2) E_coins sum_(i=-1,0)
 [ Z_i c(Z_i/(2U)) / (c(1/U)+R_b c(R_b/U)) * phi(theta_i Z/Z_i) ].
Here U=(u/2)/X0; at U=0 interpret c(z/0)=1 for z>0 and z*c(z/0)=0 at z=0. Denominator >=c(1/U)>0 at sampled roots. Each ratio <=2 by monotonicity c and Z_i<=2 max(1,R_b). On eta_v, P(c(X0/v)<=epsilon)<=epsilon G(v/2)/D(v)<=epsilon/(2p^2), so no boundary mass at U=2 in any limit. The bounded expression is continuous at all other profile points (including zero output, via its weight). The ratios D(v/2)/D(v) are bounded by (2p^2)^-2; diagonal limits for all dyadic scales satisfy this soft transport identity with the limiting constants. It retains the radial coordinate U, including possible U=0 (mass at much greater scales). This is one way to treat threshold losses explicitly.

## 2. Main theorem: a critical-exponent projective transport law

Set s=sup{r>=0:E X0^r<infinity}. By finite mean and the doubling result, 1<=s<=2 log_2(1/p)<infinity. We construct a probability nu on nonnegative profiles R with R0=1 satisfying two exact identities, even when E X0^s is finite, without any regular variation. This is an alternative to a fixed hard-tail sequence, not an identification of its arbitrary subsequential limits.

For any j in Z and bounded nonnegative Borel phi,
(S) E_nu[R_j^s phi(theta_j R/R_j) 1_(R_j>0)]
    = E_nu[1_(R_-j>0) phi(R)].
In particular E_nu R_j^s=P_nu(R_-j>0)<=1.

For every t>=1 let Z be the full t-step homogeneous evolution of R with independent fresh coins. Then
(T_t) E_nu phi(R) = E_nu E_coins sum_(j=0)^t
 [ Z_-j^s / (sum_(k=-j)^(t-j) R_k^s) * phi(theta_-j Z/Z_-j) ].
Terms with zero output are zero; denominator >=1. Each coefficient <=2^(ts). This identity includes all ancestors, all their cancellations, and their relative magnitudes; no independent-particle approximation.

### Proof (critical moment cutoff)

Let m_n=E[X0^s 1_(e^n<=X0<e^(n+1))], n nonnegative. limsup log(m_n)/n=0 (log 0=-infinity): upper bound follows from E X^(s-delta)<infinity for every 0<delta<s; if limsup were negative then some E X^(s+delta)<infinity by summing bins, contradiction.

For fixed epsilon in (0,s/2), use weights W(x)=x^s exp(-epsilon |log x-n|), W(0)=0, normalizer D=E W(X0). D finite since at infinity W=e^(epsilon n)x^(s-epsilon). For arbitrarily large n, m_n>=exp(-epsilon n/2), so D>=exp(-epsilon)m_n. The mass of any fixed bounded set X0<=B under W(X0)/D tends to zero along these n, because its numerator is O_B(exp(-epsilon n)). Choose epsilon_l->0 and n_l large enough that weighted probability X0<=e^l is <=1/l. This produces high-root laws nu_l, not a tilt concentrated on low values even if the critical moment is finite.

For every x>0,r>0,
min(r^(s-epsilon),r^(s+epsilon)) <= W(rx)/W(x) <= max(r^(s-epsilon),r^(s+epsilon)).
Thus ratio converges to r^s uniformly on each compact r interval including zero, independently of x; W is increasing. Spatial stationarity gives E_nu_l[R_j^(s-epsilon) 1_(R_j>1)]<=1 by comparison with W(X_j)/W(X0). This gives product tightness. Take a weak limit nu. All R coordinates finite, R0=1, and the roots before normalization escape to infinity.

For re-rooting at j, use bounded allocation rather than an unbounded ratio. The exact spatial identity at finite l is
E_nu_l [ W(X_j)/(W(X0)+W(X_j)) phi(theta_j R/R_j) ]
= E_nu_l [ W(X_-j)/(W(X0)+W(X_-j)) phi(R) ].
It follows by shifting the symmetric pair weight W(X0)W(X_j)/(W(X0)+W(X_j)). Zero terms are defined as zero. Replace each weight ratio by its compact-uniform limit, using tightness and boundedness, and take weak limits for bounded continuous cylinder phi; at R_j=0 the weight kills the discontinuity. Extend equality of the resulting finite measures to Borel tests. Apply it to phi(R)*(1+R_-j^(-s)) on R_-j>0, first truncate and then use monotone convergence. This gives (S) with no missing mass. 

For time t, use time stationarity and allocate W(Y0) to all t+1 ancestors in proportions W(X_j)/sum W(X_k), with zero total assigned zero. Recenter at each ancestor j. This gives exactly (T_t) with ratios of W instead of powers, before taking the limit. For a root with X0>0 these ratios are bounded by 2^(t(s+epsilon)), since Y<=2^t max ancestor and W is increasing. On compact windows of R, numerator and denominator divided by W(X0) converge uniformly to Z^s and sum R_k^s (denominator>=1). At Z=0 the coefficient vanishes, so bounded continuous cylinder tests converge despite division by Z; dependence is only on a finite larger window and finitely many coins. Tightness and boundedness handle all remaining profiles. This proves (T_t) first for bounded continuous cylinders and then for Borel tests by equality of finite measures. No use of an unbounded continuous mapping argument, nor assumption that nu itself is stationary under ordinary update and renormalization.

Further overlap: the extremal paths argument gives E W(min(X0,X_d))>=p^(2d)D for each increasing W. Passing to nu using bounded ratio W(min)/W(root) yields E_nu min(1,R_d)^s>=p^(2d). This is valid for every nonzero d. For s=1, (T_1) with phi=1 gives exactly
E_nu [ min(1,R_-1)/(1+R_-1) + min(1,R_1)/(1+R_1) ]=1/(2q).
For general s, (T_1) requires sum of the two pair factors [p(1+r)^s+q|1-r|^s]/(1+r^s) to have expectation 1. The full family (T_t) is substantially stronger than the one-step scalar relation.

For a quantitative multiscale exclusion let A(t,delta)={R_k<=delta for all 0<|k|<=t}. If delta<2^-t, for each j with binom(t,j) odd, the zero-background unit-seed output Z_-j is >=1 under every coin configuration. The actual output is >=1-2^t delta by same-coin Lipschitz coupling; denominator <=1+t delta^s. Taking phi=1 in (T_t) yields
P_nu(A(t,delta)) <= (1+t delta^s)/(w_t (1-2^t delta)^s), w_t=2^popcount(t).
For delta=0 and t=2^k-1 the bound is 1/2^k. In particular an entirely isolated profile is impossible. This handles collisions by a uniform error, not by treating large seeds independently.

## 3. No finite-support critical profile; one-sided component characterization

For p>0, an infinite set of occupied sites in a direction remains infinite a.s. in that direction: there are infinitely many distinct output sites with a positive parent, and independent plus coins give infinitely many positive outputs. A nonzero finite support with endpoints l,r evolves to endpoints l-1,r exactly, since the edge updates have just one positive parent. Span r-l increases by one at every step.

In (T_1) choose phi=indicator that output root is its leftmost occupied site and support is finite of span n. Input cannot be infinite, almost surely. Only j=1 term can contribute; it requires input root leftmost, span n-1, output Z_-1=R0=1, other parent zero, and allocation coefficient 1. Hence P(root leftmost, finite span n)=P(root leftmost, finite span n-1), with probability zero for span -1. All such probabilities vanish. Apply (S) to re-root from each occupied root to its leftmost site: for each k>=0,
E_nu[R_k^s 1_(root leftmost, finite support)] = P_nu(leftmost=-k, finite support).
Sum (or use each equality separately). Thus P_nu(finite support)=0. This excludes all finite collections of comparable positive sites in the limiting shape if the rest are exactly zero; it does not exclude an infinite set of very small relative values.

More generally let E={leftmost occupied site is 0}. The same spatial calculation gives the exact identity
E_nu[1_E sum_(j>=0) R_j^s] = P_nu(support bounded below).
If the right side positive, P_nu(E)>0, and conditional law lambda=nu(.|E) has finite expected total s-mass. Using (T_1) restricted to leftmost output, only the j=1 term survives as above, with coefficient one; profiles unbounded to the left cannot enter. Thus lambda is an ordinary stationary law in the frame moving with the left edge:
A0=1, A_j=0 for j<0; A'_j=f(A_(j-1),A_j) for j>=1, A'_0=1.
It must have E_lambda sum_(j>=0) A_j^s<infinity. Reflected statement holds for right-bounded profiles. No uniformly discrete lattice profile (positive values >=fixed delta>0) can have such a summable one-sided component: it would have finite support a.s., already excluded.

Conversely any stationary moving-edge law lambda with E S<infinity, S=sum A_j^s, gives an abstract projective law by
E_nu phi = E_lambda sum_(j:A_j>0) A_j^s phi(theta_j A/A_j) / E_lambda S.
Spatial identity follows by re-indexing the sum (each pair counted exactly once); time identity follows by allocating each output s-mass among ancestors, then re-indexing, using edge-frame stationarity and the invariance of the sum over all sites under translations. Tonelli handles all nonnegative terms. This is an exact reduction for possible one-sided projective components, not a construction of an integer spatial/time stationary law.

## 4. Reverse direction: stationary real moving-edge chain for all 0<p<1/2

There actually exist stationary one-sided moving-edge real profiles with all finite moments at each fixed coordinate. The unknown is spatial summability. Initialize A_j=2^-j (j>=0), and use the moving update above. Each A_j remains a positive odd multiple of 2^-j: its left parent is an even multiple of this unit and its own value odd, so neither branch can give zero, and oddness is preserved. In particular A_(j-1)>=2^(-(j-1)) deterministically.

For k integer >=2 and rho=1-2p>0, there are constants c_k=k rho/2>0, C_k<infinity such that for all a,x>=0,
E[f(a,x)^k]-x^k <= -c_k a x^(k-1)+C_k a^k.
Indeed for x>=a the binomial expansion is <= -k rho a x^(k-1)+2^k a^2 x^(k-2). For x>=K a with K>=max(1,2^(k+1)/(k rho)) this is <= -c_k a x^(k-1); for x<=K a the result follows with C_k=(K+1)^k+c_k K^(k-1). This includes a=0.

Apply to coordinate j with a=A_(j-1), x=A_j. Telescope time t=0,...,T-1, discard nonnegative final moment, use a>=2^(-(j-1)). Then
(1/T) sum_t E A_j(t)^(k-1)
<= [A_j(0)^k/T+C_k (1/T) sum_t E A_(j-1)(t)^k]/[c_k 2^(-(j-1))].
Induct on j simultaneously for all integer moments, starting A0=1. Uniform Cesaro moment bounds at every fixed j follow; every finite-time moment is finite by deterministic finite-cone bounds. Countable-product tightness of Cesaro laws, Feller continuity for cylinder tests, and telescoping give a stationary subsequential limit lambda on the positive odd dyadic lattices, with all finite per-coordinate moments by Fatou. No assertion of a uniform bound in j. A1 lives on n+1/2, n>=0; its stationary distribution is geometric P(n)=(1-p/q)(p/q)^n by detailed balance (at n=0 difference is a self-loop), E A1=1/[2(1-2p)]. This chain is irreducible, hence the displayed marginal is unique.

At p=0 the deterministic profile 2^-j is a summable stationary solution, so the moving-edge equations alone are not contradictory. For p>0 the theorem only provides coordinate-wise finite moments, not E sum A_j^s<infinity; the constants deteriorate with j. Summability for this dyadic-lattice edge law is a concrete remaining problem. Even if summable, it supplies only the abstract projective law of section 3, not an integer law mu. The critical transport theorem also allows profiles unbounded on both sides.

## 5. Reverse direction: finite periodic rings cannot give nonzero stationary laws

A separate exact obstruction, for all 0<p<1. On a ring of N sites with independent coins, the gcd of all values can only gain divisibility. More specifically, whenever all current values divisible by 3^k, with conditional probability >=min(p,q)^(N^2) all values will be divisible by 3^(k+1) after N steps, independently of magnitudes.

Proof: divide by 3^k and track residues mod 3. A pair with exactly one nonzero residue always produces nonzero residue. For two nonzero residues exactly one of addition and absolute difference produces zero mod 3, the other nonzero. Thus choose coins so the nonzero indicator updates by Boolean OR for N-1 steps. Unless originally all zero mod 3, the entire ring then has nonzero residue. On the final step choose the zero-producing branch everywhere. If originally all zero, divisibility persists automatically. Each prescribed adaptive coin choice has conditional probability >=min(p,q), and at most N^2 choices suffice. No assumption on sign of a-b is needed for divisibility. Independent future coins and the uniform conditional bound imply the event eventually occurs a.s. Repeat countably many times. For each k there is a finite random time after which every value is divisible by 3^k.

Consequences: the only stationary probability law on nonnegative integer N-rings is all-zero (no moment hypothesis). Indeed at every k the probability of divisibility by 3^k tends to 1 as time increases and is constant under stationarity; intersection over k implies all zero. Any trajectory with some parity surviving forever has minimum positive value tending to infinity a.s. and its ring mean tends to infinity (>=3^k/N eventually for each k). For IID fair binary initial parities the probability of survival forever is 1-2^(d-N) where d is largest power of 2 dividing N: the XOR map D satisfies D^(2^h)=I+S^(2^h); if some D^t kills the word, it is invariant under shift 2^h for any 2^h>=t, hence under shift gcd(2^h,N)=d for h large. Conversely a d-periodic word is killed by D^d. There are 2^d such words. Non-power-of-two rings have positive survival probability; for power-of-two rings this parity guarantee vanishes. This proves a.s. divergence on the surviving-parity event, not for every nonzero starting configuration (zero absorption possible).

This invalidates a finite-ring stationary construction with positive mean, even at arbitrarily small p. It does NOT extend the result to the infinite line: the pumping probability depends exponentially on N and the event is global, while local finite-volume windows can exchange residues through their boundary. The time-to-divisibility estimate is not uniform enough to commute the large-ring and long-time limits.

## 6. Uniform finite-horizon drift obstruction

For any fixed exponent r>0 and any fixed t>=1, no uniform inequality E X_t,0^r <= a E X0^r+B with a<1 and finite B can hold for all space-stationary input laws of IID fair parity, even with exterior parity independence. Use independent fair binary background plus even spikes M at spacing L>2t+1, with an independent uniform random spatial phase. Its parity is exactly IID fair and the exterior parity is independent of each finite block's magnitudes. At time t each isolated spike has w_t=2^popcount(t) parity-guaranteed homogeneous descendants, all >=M-2^t by coupling, with disjoint cones. Thus E X_t,0^r >=(w_t/L)(M-2^t)^r while E X0^r~M^r/L as M->infinity. In particular limiting ratio >=w_t>=2. This excludes simple uniform coordinate-power drift, not tightness from binary inputs.

More generally if a nonnegative shift-covariant local potential V has expected value comparable to E X0^r up to fixed multiplicative constants and additive constants on this class, then uniform one-step contractive drift E V_after<=a E V_before+B, a<1, is impossible when the comparison and drift are valid for every evolved law in this class. Iterate for arbitrary t, then use spikes and t=2^k-1 with w_t=t+1, contradicting comparability. Exterior parity independence is preserved for these inputs under updates: condition on phase and all coins, magnitudes in an interval depend on binary ancestors there; choose fresh extreme independent input bits for each exterior parity site in nearest-to-farthest order, as in README. Thus this obstruction also applies within the narrower exterior-parity class. It does not exclude nonlocal potentials with other scaling, time-dependent bounds, or bounds restricted to the actual binary-start evolution.

## 7. Status and next mathematical targets

- Critical-exponent transport is a necessary consequence of any finite-mean integer stationary law; s is in [1,2 log_2(1/p)], not an assumed tail index. The hard-tail law itself need not have (S),(T_t); the soft-threshold family handles its radial flux. The critical law cannot be supported on finite clusters. One-sided components reduce exactly to finite expected s-mass stationary edge profiles; the existence of infinite, two-sided projective profiles remains open.
- The proof route now has a precise sufficient target: for each p in (0,1/2), exclude the simultaneous identities (S),(T_t) for every admissible s>=1, or find a further necessary condition from the integer stationary origin. A stationary moving-edge law with finite total s-mass would show these identities alone are insufficient for that p,s. The dyadic stationary edge construction has only per-coordinate moment bounds; investigate its spatial decay or lower bounds. In particular no uniform sum bound follows from the drift proof.
- Pair overlap, exact tail gains/losses, and finite-cone weighted identities constrain collective growth at all finite horizons, but do not yet produce a contradiction for all p. Exterior parity finite energy does not automatically imply nontrivial relative magnitudes or a discrete lattice after dividing by a diverging X0; normalized ratios can tend to zero or arbitrary reals. An argument coupling parity information to magnitude on multiple scales is still needed if using that extra structure.
- No finite-mean integer law constructed. Finite rings and uniformly contractive coordinate-power drift ruled out as methods. Original variational/stationary bridge from README is unchanged, and full conjecture remains open here. Prior threshold certificates not rerun. No Lean formalization.
- Exact stdlib audit: python tail_transport_audit.py. Executed 9840 ternary residue patterns (N=1..8), 8190 binary parity words (N=1..12), 2000 rational finite-ring mass-allocation identities at depths 1..4 and exponents 1..4, all PASS. Tests supplement, not replace, the proofs above. No numerical simulations used as proof.
