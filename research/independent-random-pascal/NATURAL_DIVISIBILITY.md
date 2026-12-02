# Natural divisibility births, odd gcd and critical arithmetic coherence — 2026-12-02 JST

Independent continuation on branch based on 613cb25de0d9b93795196e822695a9fc3f61070e. Inherited sources: [DIVISIBILITY.md](DIVISIBILITY.md); [CHARACTERISTIC_MASS.md at 9e6895f](https://github.com/tara-sooo/math/blob/9e6895f009846184939b31e16089468236741727/research/independent-random-pascal/CHARACTERISTIC_MASS.md); [README.md at 4a2b679](https://github.com/tara-sooo/math/blob/4a2b6795b695f963b8e829fe38f9513fa6a0f639/research/independent-random-pascal/README.md); [TAIL_TRANSPORT.md](TAIL_TRANSPORT.md).
Model X in nonnegative integers indexed by Z, Y_i=f(X_i,X_(i+1)), independently plus with p, absolute difference otherwise. Let s=min(p,1-p)>0, r=1-s, 0<p<1. Assume shift/time stationarity, IID fair parity; extra exterior parity finite energy (FE) is explicitly indicated where used. No all-p divergence proof, no new numerical divergence threshold, no Lean files/workflows changed. No external priority claim.

## 1. Global gcd and recheck of natural block identities

G_m is the event all sites are divisible by odd m. Forward invariance and time stationarity imply G_m unchanged a.s. In fact for each fixed integer configuration on the whole line, no new global odd divisor can arise in one random update a.s.: if every output is divisible by m then every pair of neighboring folded residues agrees, so the whole input has one common folded residue. If it is nonzero, every edge requires exactly one favorable coin, an event of probability zero on infinitely many independent coins. If it is zero, divisibility was already global. Countably many odd m suffice. This is in contrast to a finite ring.

The global gcd g is finite, positive and odd a.s. (there are odd sites). Conditional on any g of positive probability, stationarity and fair IID parity persist. Indeed an invariant event in the spatial law is independent of the IID parity factor because its conditional probability given this factor is shift invariant and hence constant by Bernoulli ergodicity. Divide by g to obtain a primitive integer law (global gcd=1). This preserves homogeneity of updates and parity. If the original law has FE, at least its one-sided version persists: for an interval I and finite exterior J wholly on one side of I, approximate the spatially invariant conditioning event by a finite cylinder and translate the approximant sufficiently far to the other side. Error in probability is unchanged under translation, and the convex hull of I and the translated cylinder avoids J. Apply FE to the intersection with the cylinder and pass to the limit, then divide by the conditioning probability. No general two-sided FE assertion after conditioning is needed below.

For odd m>1, let D(m)=P(m|X0,X0 odd); A_m(n)=P(m divides every site 0..n-1, at least one of these is odd); b_m=P(m|Y0,Y0 odd, m does not divide X0 or X1 (neither divisible)). A pair can produce a divisible child only if both input folded residues mod m agree. Zero folded class gives inheritance; nonzero class has exactly one favorable coin of probability in [s,r]. Mixed zero/nonzero gives no divisible output. Hence maximal finite divisible runs shrink exactly by one, never merge with newly born runs; remaining runs are newborn, lying over a common nonzero folded-residue run. Half-infinite but not bi-infinite divisible runs have probability zero in a stationary row, by equality of probabilities of shifted nested half-line events. This rechecks the earlier run transport proof.

For a finite block of length n, iterate inheritance backwards, distinguishing the first birth at depth d (birth segment length L=n+d, not necessarily the entire maximal newborn run). The finite-time remainder tends to the global event contribution. Explicitly A_m(n)=P(G_m)(1-2^-n)+sum_(d>=0) H_(m,n,d), where H is the probability on an input segment of length L+1 that all its folded residues agree and are nonzero, the next L outputs are divisible, and the deterministic XOR parity after the subsequent d steps has some odd site. The time-stationary law allows every summand to be evaluated on the same input/output pair. This proof uses only finite windows and the vanishing remainder outside G_m, not any independence of magnitudes. For n=1 it is the marked birth identity with D(m). Equivalently, using maximal newborn run length l and parity word e, D(m)=P(G_m)/2+sum_(l,e) C_m(l,e) W(e), where W is the total odd count of the finite XOR cone. The finite-triangle variational bridge in README applies if finite-mean stationary measures (or original limits with FE) can be excluded. The argument there uses parity mixing and tightness, and the sufficient direction is not reversed here.

## 2. Main natural-birth theorem: relative exponential block and age bounds

At birth in H_(m,n,d), the length-L output parity has at least one odd position, because later XOR has an odd position. Select its first odd position j deterministically from the input parity (before seeing the coins). Condition on the input and coin j. The other L-1 distinct coins have to produce divisible outputs in a common nonzero folded residue class; their conditional probability is at most r^(L-1). The chosen output at j is an odd newborn divisible site. Bound the expectation by summing over the L possible j, using stationarity. Thus
H_(m,n,d) <= L r^(L-1) b_m.
Write
K_n=sum_(L>=n) L r^(L-1)=r^(n-1)(n s+r)/s^2.
Then
A_m(n)-P(G_m)(1-2^-n) <= K_n b_m.
In particular
s^2 (D(m)-P(G_m)/2) <= b_m <= D(m)-P(G_m)/2.
The upper bound follows because birth is disjoint from G_m on the output and its odd contribution; G_m is unchanged a.s. This is a relative (not merely absolute) geometric bound, uniform in m. For a primitive law, condition on X0 odd and divisible by m (if positive probability). Probability of inheritance from at least t previous generations is <= K_(t+1), by summing d>=t. Probability the maximal run containing 0 has length >=n is <= n K_n, by union over length-n segments containing 0. Both can be truncated at 1. No forced cone event is used.

Consequences for weighted collections of moduli: for ANY nonnegative weights a_m on odd m>1, in the primitive sector,
sum_m a_m A_m(n) <= K_n sum_m a_m b_m <= K_n sum_m a_m D(m).
Tonelli allows infinite collections.

## 3. Exact decomposition across adjacent scales

Let m=3^k with k>=1, V_i=v3(X_i) (infinity for zero), e_i parity. A high-level newborn odd site (mod 3m) has all input parents either divisible by m or nondivisible by m: equality of their folded residues mod 3m forces this. If both are nondivisible mod m, it is also a lower-level newborn; if both divisible mod m but neither by 3m, both have V=k. Let theta_m=P(3m|Y0 | Y0 odd and newborn mod m), when b_m>0 (set zero if b_m=0), and i_m the internal high-level birth density. Then
b_(3m)=theta_m b_m+i_m,
i_m>=s P(V0=V1=k,e0!=e1).
For primitive mu,
D_(k+1) >= s^2 theta_m D_k+s P(V0=V1=k,e0!=e1),
D_(k+1) <= s^-2 (theta_m b_m+i_m).
Equivalently the exact maximal lower-newborn-run transport tracks the quotient process by m inside its finite cone: for a lower birth of length l, concrete input vector x divisible by m, define W_3(x/m) as the expected total number of odd multiples of 3 in its subsequent entire finite quotient cone (including its input). Then D(3m) equals the expectation per unit space-time of W_3 at lower births, plus the contribution of globally m-divisible components (zero in primitive sector). D(m) uses W(e) instead. This follows by the same partition into birth cones and Tonelli, independently of future exterior values because inherited cone has exactly its internal ancestors.

The simultaneous birth term cannot be ignored. For p=1/2 in the compatible folded Haar example, D(m)=1/(2m), b_m=(1-1/m)/(2m), theta_m=1/3, i_m=1/(9m^2) for m=3^k. In this example A_m(n)=(1-2^-n)/m^n. So a lower bound on the high-level birth rate only from long lower blocks cannot capture the dominant O(1/m) contribution even in this residue model. No lower bound on theta_m of the strength required for summability contradiction is established for correlated integer laws.

## 4. Sharp finite-cone upgrade obstruction and seven exceptional parity words

For an arbitrary triple of nonnegative integers whose parity word is 110 or 011, the expected number of odd multiples of 3 in its entire height-two cone is at least s^2. If either odd parent is already divisible by 3, its contribution is at least one. Otherwise the two adjacent odd parents are units mod 3; their even child is nondivisible with probability >=s. Conditional on that event, the neighboring odd child either is divisible (contribution at least one) or is nondivisible, so the final odd apex becomes divisible with probability >=s. This proves the inequality. It is sharp for every p: for p<=1/2 use (1,1,0), for p>=1/2 use (5,1,0); the only odd multiple of 3 occurs at the apex with probability p^2 or (1-p)^2, respectively.

For any finite parity word e of length l, define N_bad(e) as the count of 110 and 011 subwords over ALL rows of its finite deterministic adjacent-XOR cone, counted at every position where the length-three subcone exists. In any actual quotient cone with this parity, expected odd-multiple-of-3 total W_3>=s^2 N_bad(e)/6: apply the triple lemma at every such subcone, condition on its concrete row, and count each vertex at most 1+2+3=6 times. Hence for primitive mu,
D(3m)>= (s^2/6) sum_(l,e) C_m(l,e) N_bad(e).
Also stationarity directly gives D(3m)>= (s^2/6) P(m divides X0,X1,X2, e is 110 or 011).
This is a natural upgrade inequality; no special coin event prescribed outside the height-two subcone.

Classification: a finite parity word permits ZERO expected odd-multiple-of-3 mass for some concrete input iff N_bad(e)=0. Necessity is the triple lemma. Sufficiency: take the binary input x=e. Each row with no 110/011 is either all ones or has no adjacent ones. As long as no adjacent ones occur, the integer evolution from binary inputs agrees with XOR, with outputs 0 or 1. If an all-one row occurs, subsequent parity rows are all zero. Thus no odd multiple of 3 ever occurs, for any coin choices.

For l>=4 the only seven such words are
0^l, 1^l, 10^(l-1), 0^(l-1)1, 10^(l-2)1, and the two alternating words.
At l=1,2,3 the counts are 2,4,6. Proof by induction: l=4 checked from its 16 words. If the XOR image of length l-1 is one of the seven, it has exactly two preimages, complements of each other. The zero word gives the two constant words. The all-one word gives the two alternating words. Each single-endpoint or two-endpoint word gives the indicated sparse endpoint preimage and its complement; the complement contains 110 or 011 for l>=5. An alternating image has preimages with period-four pattern consisting of two zeros and two ones cyclically, and any length-five segment of such a pattern contains 110 or 011. This exhausts the cases. The uniform probability of exceptional words is 7/2^l for l>=4. Birth words need not be uniform (conditional on lower birth), so this does NOT imply a uniform ratio D(3m)/D(m).

## 5. Exterior parity and magnitude/valuation coupling; precise obstruction

Assume one-sided FE with lower parameter s. For any B measurable in X0, in particular B={V0=k,u<=X0<=K*3^k}, conditioning separately on the two root parities gives
P(B,e0!=e1)>=s P(B).
Hence
P(B,V1=k,e0!=e1)>= [s P(B)-P(B,V1!=k)]_+.
In this mixed-parity, equal-valuation case, both parent values are multiples of m=3^k, so their absolute difference is a nonzero odd multiple of m, and the successful high-level output is an odd multiple of 3m, at least 3m >=3X0/K. Thus for u>0,K>=1,
P(V0>=k+1,e0=1,X0>=3u/K) >= s [s P(B)-P(B,V1!=k)]_+.
On the complementary unequal-valuation mixed pairs, the plus coin gives odd output >=u with valuation min(V0,V1)<=k. Consequently
P(V0<=k,e0=1,X0>=u) >= p [s P(B)-P(B,V1=k)]_+.
This is an explicit dichotomy between high-level upgrade and marked lower/equal-valuation magnitude transport. It uses actual magnitude and the impossibility of exact cancellation on mixed parity. FE alone supplies no lower bound on the equal-valuation fraction. Indeed an IID spatial (not time-stationary) law X=3^V for fair odd bit and 2*3^V otherwise, with V independent geometric of ratio a in (0,1/3), has exact exterior parity independence, finite mean, D_k=a^k/2 and equal-valuation mixed pair density (1/2)P(V=k)^2. It disproves a linear equal-valuation comparison derived from FE alone. The true time stationarity is the additional constraint.

## 6. All odd moduli: Jordan identities and gcd moments

For real alpha>0 let J_alpha(m)=m^alpha prod_(prime ell|m)(1-ell^-alpha). Multiplicativity and telescoping at prime powers give sum_(m|x) J_alpha(m)=x^alpha for x>=1. Thus
E[X0^alpha 1_(odd)] = sum_(m odd) J_alpha(m) D(m),
by Tonelli. In particular alpha=1 is Euler's totient, giving an exact criterion including all odd primes and composite moduli. For mixed-parity inputs a,b (so g=gcd(a,b) odd positive), the output y is odd positive and divisible by g. An odd divisor m of y is inherited iff m divides both parents, since if one is divisible and y divisible then the other is too. Hence for either coin
sum_(m odd,m|y,m not divides g) J_alpha(m)=y^alpha-g^alpha.
In a primitive stationary law the relative birth inequality implies, whenever the alpha moment is finite,
s^2 (E[X0^alpha 1_(odd)]-1/2)
 <= E[1_(e0!=e1)(Y0^alpha-gcd(X0,X1)^alpha)]
 <= E[X0^alpha 1_(odd)]-1/2.
The exact middle expression is sum_(m odd>1) J_alpha(m)b_m. In particular the left side bounds an arithmetic novelty flux, not simply magnitude growth.

Let g_n be gcd of X0..X_(n-1) if some entry is odd, and 0 otherwise. It is finite odd on the marked event. For primitive law the uniform relative block inequality yields
E[g_n^alpha] <= (1-2^-n)+K_n (E[X0^alpha 1_(odd)]-1/2),
since the m=1 term is exactly 1-2^-n. In particular long blocks cannot maintain large common odd gcd moments relative to the single-site moment, uniformly over all odd primes. This applies for all alpha>0 with finite alpha moment. No independence of sites or primes.

An exact growing-modulus Palm law: for u>1 let Z_u=sum_(odd m>=u) phi(m)D(m) and sample (X,m) with weight phi(m)1_(m|X0, X0 odd)/Z_u relative to mu and counting measure on m. For a finite-mean primitive stationary law, Z_u finite, positive by the earlier local pumping theorem (or any unbounded odd support), and m<=X0, m>=u. Then
P_Palm(m divides X1,...,X_(n-1)) <= K_n.
Thus the actual selected large integer divisor is shared with a long forward block only with a uniform exponentially small probability. This joint magnitude/arithmetic constraint holds even at critical exponent 1. It is not an assertion that m/X0 stays positive as u grows.

## 7. Critical-normalized *exact* gcd marks vanish on long blocks

Use the critical localization from TAIL_TRANSPORT / CHARACTERISTIC_MASS: if a primitive finite-mean law exists, critical exponent sigma=sup{alpha:E X0^alpha<infinity} is finite and >=1 (two-step amplification bounds it). Use increasing weights W_l(x)=x^sigma exp(-epsilon_l|log x-n_l|) for x>0, W_l(0)=0, epsilon_l->0, centers chosen to make root escape under density W_l(X0)/Z_l, Z_l=E W_l(X0)>0. For any 0<t<=1,
t^(sigma+epsilon_l)<=W_l(tx)/W_l(x)<=t^(sigma-epsilon_l).
Recheck: the triangle inequality for absolute logarithms gives the ratio bounds, W increases for epsilon<sigma, integrability follows from the finite (sigma-epsilon) moment. The earlier localization by logarithmic bins ensures root escape even if the critical moment is finite. W_l(1)/Z_l->0: choose any fixed positive atom x of the integer marginal, use W_l(1)<=W_l(x), and root escape. Joint tightness permits adding compact marks to the critical shapes; no assumption of regular variation or an actual finite critical moment.

Let F be a class of allowed odd moduli including 1, and let g_(n,F) be the largest member of F dividing the gcd of X0..X_(n-1), if that block contains an odd site, 0 otherwise. Suppose for a>0 we have uniform
C_F(a)=sup_(x odd>=1) sum_(m|x,m in F)(m/x)^a <infinity.
Apply the weighted block bound with a_m=W_l(m) on F except 1 and use the divisor ratio inequality. Then for a=sigma-epsilon_l,
E W_l(g_(n,F)) <= W_l(1)+K_n C_F(a) E[W_l(X0)1_(odd)].
Indeed the divisor sum on the gcd includes the largest member's weight, and the corresponding divisor sum at odd root is <=C_F(a)W_l(X0). Therefore for any delta in (0,1), the critical tilted probability of g_(n,F)/X0>=delta is at most
delta^(-sigma-epsilon_l) [W_l(1)/Z_l+K_n C_F(sigma-epsilon_l)].
The ratio is in [0,1] under positive-root tilts. On a simultaneous subsequential limit with all finite-window marks, if C_F(sigma-epsilon) stays bounded as epsilon->0, then the limiting mark Gamma_(n,F) obeys P(Gamma_(n,F)>delta)<=delta^-sigma C K_n. Use Portmanteau on the open event, and sum in n, to conclude Gamma_(n,F)->0 a.s. (for every fixed F as below). This statement concerns exact unscaled integer gcd before normalization. If root is even and no odd in block, mark is set zero; for original FE limits the probability of such all-even length-n block under the tilt is <=r^(n-1) by one-sided FE applied to the root magnitude weight, and the same in the marked limit. So the discarded all-even case cannot persist.

Useful choices of F:
* All numbers composed of any fixed finite set P of odd primes, for EVERY sigma>=1: C_F(a)<=prod_(ell in P)(1-ell^-a)^-1. To see this, write the P-smooth part of x as z; factor (z/x)^a<=1 and sum (m/z)^a over divisors of z. In particular the exact common 3-power cannot remain comparable to root scale across arbitrarily long marked blocks.
* All odd moduli, when sigma>1: C_F(a)<=sum_(j>=1) j^-a, uniformly bounded for a near sigma. Thus the entire exact odd gcd cannot persist at macroscopic scale across indefinitely long windows.
* All odd moduli with at most R distinct prime factors, for any fixed R and EVERY sigma>=1. For x with h distinct odd primes and t=3^-a, the contribution of divisors choosing exactly j primes is <=binom(h,j)(1-t)^-j t^(h-j), since excluded primes give a factor at most t and included primes have a geometric sum <=(1-t)^-1. Summing over 0<=j<=R and bounding the supremum over h by the sum over h>=0 gives C_F(a)<=sum_(j=0)^R(1-t)^(-2j-1). Thus at sigma=1 a persistent macroscopic exact gcd, if possible, cannot be accounted for by divisors supported on a bounded number of primes, even primes varying with the root scale. All-odd-modulus estimate at sigma=1 not established.

These are genuinely magnitude-coupled integer-origin constraints, unlike attaching independent Haar marks at fixed moduli. BUT they do not exclude an abstract normalized lattice-shaped profile: sequences with relatively small integer perturbations can have exact gcd=1 while converging to commensurate real ratios (e.g. x=(N,2N+1,3N) normalized by N). Approximate commensurability and exact divisibility differ. Nor does the result rule out general full-support critical profiles with no exact large common divisors. It does not by itself force the desired weighted D_k series to diverge.

## 8. Exact finite-state exclusion with exterior parity extension

A new finite support certificate avoids the numerical LP tolerance and absolute-difference orientation issues. Fold residues modulo 2m to alphabet 0,...,m (m odd), preserving parity. For a folded pair a,b, the two possible outputs, without regard to which has probability p, are
fold_(2m)(a+b), |a-b|.
Indeed changing either orientation exchanges the two possibilities (or they coincide), and folding removes the sign of the absolute difference. Every desired output combination in a length-w input word occurs with conditional probability >=s^(w-1), even given the actual magnitudes. No autonomous folded kernel is assumed for p!=1/2.

Start S_0 all length-w folded words avoiding symbol m (the odd multiples of m). Iterate simultaneous deletion:
1. For each prefix/suffix of length w-1 of a candidate word, require both left parity extensions and both right parity extensions to exist among S_t.
2. Require each of the 2^(w-1) possible folded output words to occur as a prefix of some word in S_t.
Keep surviving words S_(t+1) subset S_t. Any actual stationary folded support with D(m)=0 and one-sided FE is contained in every S_t. Quantitative version: let beta_t=P(folded length-w word not in S_t). A length-(w-1) word with some missing left parity extension has probability mass, summed over all such words, <=beta_t/s, by FE, choosing one missing parity per word. Same for right. Applying to prefix and suffix gives deletion mass <=4 beta_t/s. The time deletion rule costs <= beta_t/s^(w-1), by selecting one failing output pattern per input and stationarity of the output word marginal. Hence
beta_(t+1) <= (1+4/s+s^(-(w-1))) beta_t,
beta_0 <= w D(m).
If S_T empty,
D(m)>= 1/[w(1+4/s+s^(-(w-1)))^T].
This is an exact, p-uniform, finite-width quantitative certificate conditional on one-sided exterior FE. Unlike the previous fixed p LP, it only uses support and probability lower bounds, and does not require a forced large cone. It identifies pair/block-conditioned exterior parity extension as information missing in the previous width-three congruence relaxation.

Exact verified counts (odd m is half of the full residue modulus):
m=3,w=3: 27,17,6,1,0.
m=5,w=3: 125,89,61,17,9,1,0.
m=7,w=3: 343,265,187,91,40,13,1,0.
m=9,w=3: 729,593,439,343,265,235,105,50,16,1,0.
m=27,w=4: 531441,476633,383186,247126,161347,51064,18430,3439,683,106,1,0.
m=9,w=3 WITHOUT FE (mere nonempty extensions): 729,593,439,439 (nonempty fixed point).
m=11,w=3 WITH FE: 1331,1121,871,871 (nonempty fixed point).
Thus at m=9, w=3, every p gives D_2>=1/[3(1+4/s+s^-2)^10], for original-limit laws; at m=27, w=4, D_3>=1/[4(1+4/s+s^-3)^11]. This is a qualitative improvement in finite-width feasibility vs the prior exact D2=0 certificates; not an all-scale rate. At p=.1 prior LP without FE had exact feasible zero D2, while the new certificate proves infeasibility with pair-conditioned FE. The argument works on any relaxation whose folded overlapping marginals and time output marginal are consistent and whose pair-conditioned one-sided FE inequalities hold. A single-site-conditioned FE relaxation was numerically feasible at D2=0 in an exploratory LP; this latter numerical observation is not an exact certificate. A nonempty fixed point of support pruning is not a stationary law or even necessarily an LP solution. Wider vectorized exploratory support tests gave empty sets for m=11,15,33 at width 4 in 8,8,18 rounds, and stalled at m=45,63,81 width 4; only the explicit counts above are in the portable verifier. No claim of a uniform width or logarithmic rounds as k increases.

## 9. Verification and remaining problem

The standalone Node.js verifier natural_divisibility_audit.mjs contains the exact finite support deletions (integer indices/Boolean arrays; no LP solver), parity-word classification, all attainable mod-3 support transitions and integer arithmetic checks. Executed the exact source function in V8 before persistence. Results:
- finite support counts as above, PASS (including nonempty fixed-point obstructions);
- 8190 parity words, lengths 1..12, PASS;
- 9840 initial parity/nonzero-mod3 support cases, lengths 1..8, PASS; recursively tests all possible output supports under both branches;
- 10368 integer triples with 110/011, entries 0..23 and p=1/10,1/2,9/10, exact denominator 1000, sharp minima 10,250,10 respectively, PASS;
- 5424 Jordan and mixed-parity gcd identities at alpha=1,2,3, PASS.
Numerical exploratory SciPy LP search with exterior FE was replaced by the exact support proof; no floating-point certificate is needed. The analytic statements for arbitrary p, alpha, and width follow from the proofs, not extrapolation from enumeration. No Lean kernel validation.

The remaining barrier is to force sum 3^k D_k=infinity or the equivalent broader odd-divisor moment obstruction. Uniform relative birth/lifetime control identifies simultaneous births as necessary at high modulus, and gcd bounds show that large exact shared factors are spatially short even in a critical tilt; neither gives a lower rate of simultaneous births at adjacent scales. Need estimates coupling theta_m, mixed-valuation leakage, and rare magnitude tails, or a contradiction involving approximate lattice coherence and critical homogeneous transport. The explicit FE-enhanced finite support hierarchy is a new quantitative finite-width obstruction but does not yet give the needed asymptotic in m=3^k. No stationary finite-mean law or all-p proof obtained.
