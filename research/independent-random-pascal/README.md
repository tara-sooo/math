# Independent Random Pascal research — 2026-12-02 JST

## Scope and result

Model: nonnegative integers, independent coins at each vertex; sum with probability p and absolute difference with probability 1-p. Original MO 479618: edges 1, expected average over the first N rows tends to infinity for every p>0.

This study is independent of the width-three continuous homogeneous potential coefficient optimization. It gives paper proofs, exact finite audits, a rational LP dual and a standalone verifier. It does **not** prove divergence for all p, exclude all finite-mean stationary measures, or provide new Lean kernel proofs. The existing p>=0.19805 certificate is not re-executed here. No claim of literature priority. Base snapshot d22f3626471e9873391faeccb1e137bb041d100f; no existing Lean files or workflows modified.

Sources defining the problem and inherited context:
- https://mathoverflow.net/questions/479618/randomized-pascals-triangle-what-is-the-average-of-all-the-numbers
- https://github.com/tara-sooo/ChatGPT-Context/blob/main/context/projects/pleccative-math.md (dyadic-hole parity argument; retrieved 2026-12-02)
- https://github.com/tara-sooo/ChatGPT-Context/blob/63d03d7b733f366b25e9e7b78e7c1e638e9c7409/artifacts/pleccative-math/random-pascal-strategy-audit-2026-12-02.md
- https://github.com/tara-sooo/ChatGPT-Context/blob/1b09c26502b50c1ce4259b729bb74b5a99d14eaa/artifacts/pleccative-math/verify_pascal_19805.cpp
- https://github.com/tara-sooo/ChatGPT-Context/blob/main/context/projects/ai-math-lean--proof-strategy-audit.md

Write D for the binary XOR adjacent-pair map, T_H=(H+1)(H+2)/2, W_H(p,x) for expected total mass of a shrinking triangular cone of height H with input x of length H+1, and C_H(p)=2^(-H-1)/T_H times the sum, over parity words e, of the minimum W_H over x mod 2=e.

## 1. Finite variational principle (all p in [0,1])

The parity of each vertex is deterministic given the initial parity word. D on a finite row is surjective with a two-element kernel (constant bits); hence every row is IID fair when the initial word is IID fair, even if input magnitudes are chosen as arbitrary functions of the entire initial word. Each fixed subword is also uniform.

Let B_H(e) be the total number of ones in the deterministic binary cone. For x=e+2z, z nonnegative integer,
W_H(p,x) >= B_H(e)+2 sum(z).
Every vertex is at least its parity; the top row contains the excess exactly. Thus the minimum is attained, and in searching for it only candidates with 2 sum(z)<=W_H(p,e)-B_H(e) are necessary. The bound is uniform over p if W_H(p,e) is replaced by the total mass for all sums starting with all ones. Therefore C_H is continuous and piecewise polynomial (minimum of finitely many polynomials for each e). At p=0, x=e is the unique minimizer and C_H(0)=1/2.

Count all height-h subtriangles inside a height-H cone: T_(H-h) of them. Each vertex belongs to at most T_h such triangles (for each possible depth j<=h, at most j+1 possible positions). For each subtriangle the parity word is uniform after averaging initial e and all preceding coins, and the subsequent coins are independent. Its expected mass is at least T_h C_h. Sum and divide by T_h T_H:
C_H >= (T_(H-h)/T_H) C_h.
Taking liminf for fixed h and then sup proves L(p)=lim_H C_H(p)=sup_H C_H(p), in the extended reals.

Let M_p be the laws on N^Z invariant under space shifts and the independent nearest-neighbor update P_p, with finite first moment and IID fair parity. Then
L(p)=inf_{mu in M_p} E_mu X_0, with empty inf infinity, and the inf is attained if finite.

Proof: stationary law restricted to a cone gives T_H E X_0 >= T_H C_H. Conversely if L finite, sample e uniformly, choose a minimizing input for that e, evolve, and sample a vertex uniformly from the cone. Center its row at the sampled site and pad with zeros on both sides; call the law mu_H. E X_0=C_H; every fixed coordinate has expectation <=C_H because shifting the summation in each finite row only removes nonnegative terms. Coordinate Markov bounds with summable tail probabilities give tightness in the countable product of discrete N. Take a weakly convergent subsequence. For fixed finite windows, the discrepancy caused by shifting a center or by comparing one time update to the centered next row is O(window width*H)/T_H; discard first/last rows and padded-boundary sites. Cylinder functions are bounded continuous and their P_p images depend continuously on a finite larger window. Hence the limit is shift and P_p invariant. Uniform row parity away from the padded boundaries implies IID fair parity. Fatou, or truncated continuous coordinate moments, gives E X_0<=L. The other inequality proves equality and attainment.

This does not prove equivalence with the original boundary-one model; M_p nonempty need not contradict original divergence.

## 2. Original-triangle bridge (0<p<1)

Here X_{i,j} is the original triangle and A_N its average on i+j<N. Recheck of the existing parity mixing: X mod 2 is the binomial parity, odd iff i & j=0. A dyadic triangle of side 2^m splits into three smaller upright triangles and one inverted even hole of side L=2^(m-1). Iterate; the number of vertices in all fixed bounded-size holes and the singleton odd sites is O(3^m) versus total Theta(4^m). In a large hole, divide X by 2 to obtain the integer process Y. Its first-row parity, given the preceding all-odd row, consists of independent bits with bias magnitude rho=|1-2p|<1, since sum and abs difference of two odds differ mod 4.

For a fixed r-word character Q(z) nonzero over F_2, the conditional sign bias at depth t is at most rho^wt(Q(z)(1+z)^t). Write t=2^k u+v with 2^k>deg Q. If v+deg Q<2^k, the polynomial Q(z)(1+z)^v is nonzero and its translates by multiples of 2^k from (1+z^(2^k))^u have disjoint supports, so the weight is >=2^popcount(u). For uniform depth in a dyadic hole the excluded residue fraction is <=deg Q/2^k+o(1), and the fraction of u of bounded popcount tends to zero. First let the hole size tend to infinity, then k tend to infinity. The averaged absolute bias of every nontrivial character tends to zero; Fourier inversion gives averaged total variation convergence of every fixed window parity to the fair word law. Weighting by row lengths <=L preserves the vanishing averaged error. Bounds uniform in prior values and hole locations. Fixed-width hole boundaries have vanishing density by the same decomposition. For arbitrary N, bound the summed nonnegative error by that on the next containing dyadic triangle (area ratio <=4); hence o(N^2) error also for arbitrary prefixes.

For any fixed H, place all height-H subtriangles entirely inside holes and the N-row prefix. The number of roots is (1-o(1))*number of original vertices; boundary exclusions at fixed H have vanishing density. Conditional on each input row, expected mass is >=Bmin(e)=min W_H(p,x) for its parity. The finite Bmin is bounded over all words, so total variation mixing yields aggregate lower bound (1-o(1))*number of vertices*T_H*C_H. Each site is counted at most T_H and original X=2Y in holes. Thus liminf E A_N >=2 C_H for every fixed H, hence >=2L. This applies for 0<p<1; p=1 is deterministic sums (original row sums 2^n), and p=0 original limit zero, despite C_H(0)=1/2.

Also if the original liminf is finite, sample centers along a subsequence with bounded E A_N, take the row of floor(X/2) padded by zeros. The same tightness argument gives a subsequential limit with mean at most half the liminf. Update and parity mismatches from odd sites, outer or hole boundaries, and top/bottom prefix rows affect o(1) of fixed windows. Thus the weak limit belongs to M_p.

### Extra property of actual weak limits: exterior parity finite energy

Let q=min(p,1-p), 0<p<1. For any finite interval I, finite set J disjoint from I, cylinder event B measurable in X_I, and specified parity pattern b on J, every such original weak limit satisfies
q^|J| mu(B) <= mu(B and X_J mod 2=b) <= (1-q)^|J| mu(B).

Proof inside a hole: the magnitudes at depth t in I depend on first-row seeds in the ancestor interval [min I,max I+t] and on internal coins. Condition on preceding all-odd row, all first-row coins except one extreme seed for each exterior site, and subsequent coins. For a site j<min I choose the leftmost seed j; for j>max I choose rightmost seed j+t. These distinct seeds lie outside the ancestor interval for I, so B is already fixed. Expose selected left seeds from nearest to farthest, and selected right seeds from nearest to farthest. The parity at each exterior site has coefficient 1 on its newly exposed seed and involves no unexposed seed on that side or the opposite side. Each conditional probability is in [q,1-q]. Multiply conditional bounds, then average. Fixed windows not inside one hole have vanishing center density, so pass the bounded cylinder inequalities to the weak limit. This property is not implied by fair parity alone (e.g. X_i=e_i+2e_(i+1) with IID e). Whether it follows from time stationarity plus the other M_p conditions is unknown. For the process started at IID binary inputs it holds with q=1/2, i.e. exact exterior parity independence at every time, by the same triangular argument on IID first-row bits. This supplies a potentially narrower stationary obstruction for the original problem without assuming arbitrary M_p measures are original limits.

## 3. Exact response to a single addition on the binary background

At p=0, start with IID fair binary background and force a single addition between two ones, producing one 2 instead of 0. The parities of the row after this operation are fair IID conditional on the source parity 0: D is a two-to-one surjection and conditioning the particular two parents to be 1 picks one preimage of every word with source parity 0.

For a defect of +2 at a parity-zero site, with all other sites binary, subsequently use only absolute differences. Defects remain exactly +2 at parity-zero sites. When both parents have parity zero the defect indicator is XOR of the parental indicators; if a parent has parity one the defect vanishes. Therefore each descendant's indicator is parity of the number of directed paths whose vertices all have zero background parity. Swapping adjacent opposite steps preserves the all-zero path condition, since the intermediate parities sum mod 2 to the endpoint parity. All paths between fixed endpoints are connected by such swaps. Furthermore along a single directed path, each successive ancestor interval expands by one fresh initial bit with coefficient 1; all path parities zero iff the entire initial ancestor interval is zero. Thus at time t and offset j the defect is present iff binom(t,j) is odd and all t+1 initial background bits in that interval are zero. Conditional on the source parity zero this has probability 2^(-t) when the binomial is odd.

Writing w_t=2^popcount(t), E(number of descendants)=w_t 2^(-t). Its cumulative value is S=sum_t w_t 2^(-t)=product_(k>=0)(1+2^(1-2^k))=3.40147099057281..., finite. Expected integrated excess mass is 2S. This disproves a naive critical independent-branching description of one isolated addition. It says nothing by itself about infinitely many interacting additions.

Exact finite linear response: for fixed H, x=e uniquely minimizes at all sufficiently small p because all nonbinary x have W>=B_H(e)+2 while W_H(p,e) is continuous and equals B_H(e) at 0. Differentiate the finite Bernoulli polynomial at p=0: the derivative is the sum of effects of forcing exactly one addition, with the baseline all-difference realization subtracted. A potential source has two odd parents with probability 1/4; conditional on this its expected effect at a descendant at distance d is 2*2^(-d) if the binomial coefficient is odd, else zero. Summing over ancestors and sites gives
C_H'(0+) = sum_(d=0)^(H-1) (T_(H-d-1)/T_H) * w_d / 2^(d+1).
Consequently lim_H C_H'(0+)=S/2=1.7007354952864.... This is a finite-height derivative limit, not a derivative of L or a proof of finiteness of L for p>0. If L is infinite for all p>0 the perturbation expansion must be nonuniform beyond first order.

## 4. Exact second-bit bound for arbitrary interacting additions

Let rho=|1-2p|, w_d=2^popcount(d). For a target at depth t, define E_d for 0<=d<t: its ancestor row d+1 steps earlier (d+2 sites) has all odd parities. These events are disjoint: a deeper all-odd row makes every subsequent parity in its cone zero. Each has probability 2^(-d-2) under IID fair initial parity. On E_d the next row is all even. Conditional on concrete odd parents, the second bits of that next row are independent, with sign biases of absolute value rho, because sum and abs difference give opposite second bits. All later vertices in this cone are even; their second bits are XOR regardless of all later coins. The target second bit is XOR of w_d source bits, so its conditional probability of being 1 is >=(1-rho^w_d)/2. This argument includes arbitrary higher bits and arbitrary multiple additions; it does not assume independence of sources from different times. The relevant sources are on a single ancestor row. Since X>=1_{odd}+2*1_{X mod4=2}, summing disjoint events gives
C_H(p) >= 1/2 + sum_(d=0)^(H-1) (T_(H-d-1)/T_H) * (1-rho^w_d)/2^(d+2).
Hence L>=K(p):=1/2+sum_(d>=0)(1-rho^w_d)/2^(d+2).
For 0<p<1, original liminf E A_N >=2K(p). This strictly improves the earlier bound 1+2 min(p,1-p) except at p=1/2, where they agree. Values of 2K: .001 ->1.00339725957; .01 ->1.03359779736; .05 ->1.16009100216; .1 ->1.30218023042; .15 ->1.42871595543; .2 ->1.54162888195. The series tail after d=D-1 is at most 2^(-D-1) for K. K'(0+)=S/2 by dominated convergence (1-(1-2p)^w<=2pw). The first-order finite-H formula in section 3 matches this lower bound's derivative exactly.

One may write the exact conditional sign of the XOR in terms of the odd-parent second bits: for odd a=1+2k,b=1+2l, the difference-branch sign is (-1)^(k+l), the sum-branch sign its negative. The product over the d-level odd binomial positions equals (-1)^(sum of k_i over odd binomial positions at level d+1). This leaves an explicit conditional correlation on all-odd words, not an independence assumption. Higher-bit extension faces a real obstruction: equality of the first k bits of two parents no longer follows from output divisible by 2^k when k>1; the choice of sign matters. No inductive infinite sequence of unbiased bits is obtained.

## 5. Tail dependence and moments of stationary laws

For any stationary law with IID fair parity (even without a moment hypothesis), let F(u)=Pr(X_0>=u). For u>=1, consider a two-step center descended from parents a,x,b. The two first children have options A=x+a, D=|x-a| and B=x+b, E=|x-b|. Both-plus and a final plus produce >=2x. Also (A+E)+(D+B)>=4x, since a+|x-a|>=x and b+|x-b|>=x. Thus at least one of the two mixed first-coin choices, followed by a final plus, produces >=2x. The disjoint probability of both-plus and one such mixed choice, with final plus, is p^3+p^2(1-p)=p^2. Conditional on any inputs the bound holds. Stationarity yields F(2u)>=p^2 F(u), hence F(2^k)>=p^(2k)/2. For p=1 no such probability law exists. For 0<p<1, E X_0^alpha=infinity whenever alpha>=2 log_2(1/p): sum the disjoint dyadic tail increments (2^(alpha(k+1))-2^(alpha k))*F(2^(k+1)). In particular no finite exponential moment and support is unbounded. This is compatible with finite first moment at small p.

For any integer d>=1 and u, use the shared ancestor at index d of outputs 0 and d after d steps (right-neighbor convention). Force addition along the two extremal paths, 2d distinct coins. Both outputs then >=X_d, so
Pr(X_0>=u,X_d>=u) >= p^(2d) F(u).
If X_0 and X_d were independent, F(u)^2>=p^(2d)F(u), impossible as the positive tail tends to zero. Thus no stationary law with fair parity is finitely dependent; indeed no two coordinates at positive distance are independent. Independent-site or finite-dependence closures are not exact. Neither this nor the moment obstruction proves absence of finite-mean laws for small p.

## 6. Complete hierarchy of finite stationary outer LPs

For K>=1 map n<K to n and n>=K to K+(n-K mod 2), preserving parity and rounding down. Alphabet A_K=0,...,K+1 includes two high symbols; do NOT force a high parent to evolve as its numeric representative. Use a probability nu_r on A_K^r, r>=2, equal prefix/suffix (r-1)-marginals, and every r-bit parity word mass 2^-r. Let nu_k be its prefix marginals. For each k=2,...,r and y in A_K^(k-1) require
nu_(k-1)(y) >= sum_(a in {0,...,K-1}^k) nu_k(a) Pr(cap(P_p a)=y).
Only fully known input words are included: all high-parent transitions are relaxed, avoiding false infeasibility from truncation. Minimize E_nu X_0 (high symbols interpreted as the lower representatives); let L_(r,K) be the minimum, infinity if infeasible. Every M_p law induces feasibility and objective <= its mean.

If along r,K->infinity these LP optima are bounded by B, take optimal words, view high representatives as integers and extract a diagonal subsequence of finite marginals. Prefix/suffix equalities ensure consistency and shift invariance at smaller lengths. Coordinate expectations <=B give tightness of each finite marginal. Limit yields a two-sided shift-invariant law of mean <=liminf of objectives, IID fair parity. For fixed k and exact finite y, restrict the RHS to any finite set of true integer input words, then let r,K tend to infinity. Limit inequality nu_(k-1)(y)>=P_p nu_k(y) follows by increasing the finite set to all words. Both sides sum to 1, hence equality for each y, giving stationarity. Thus
lim_(r,K->infinity) L_(r,K)=L(p), and sup_(r,K) L_(r,K)=L(p).
In particular for any B<L a finite infeasibility certificate with the mean constraint <=B exists, even if L is infinite. Rational p permits exact rational Farkas/LP dual certificates. This is a completeness theorem for arbitrary finite mean bounds, not a proof that the lower bounds tend to infinity at any new p.

For implemented constraints E nu=b, U nu<=0, nu>=0, objective c nu, a dual E^T y+U^T z<=c with z<=0 certifies b^T y<=L_(r,K). The terms are normalization, spatial telescoping, parity and one-step stationarity with bounded cutoffs. Numerical HiGHS is only a witness search; round its duals to rationals with denominator 10^8, lower the normalization coefficient to repair the largest exact residual, then check every integer-scaled column and all signs. No solver accuracy assumption in accepted inequality. Standalone example at p=1/10,r=3,K=4 certifies 493595803/800000000; verify_dual.py enumerates all 216 words using Python integers and no solver/dependencies. This example is weaker than section 4 but demonstrates independent verification. Larger LP bounds below are certified by stationary_lp.py, which regenerates and checks the duals; only the small example is persisted as an explicit vector.

## 7. Exact finite experiments and reproducibility

Python 3; exact_audit.py and verify_dual.py use stdlib only. stationary_lp.py requires numpy/scipy. Commands:
    python exact_audit.py
    python verify_dual.py
    OPENBLAS_NUM_THREADS=1 python stationary_lp.py

Exact finite cone minimization: H=0,...,5 and p in {1/100,1/20,1/10,3/20,1/5}, all 30 settings. For each parity word e, exhaust every candidate x=e+2z satisfying the proved initial-excess bound from section 1, using common denominator den(p)^(H(H+1)/2) and exact integer recursive apex expectations. No nonbinary x improved or tied e in these settings; all e were unique minimizers. Total candidates beyond e at H=5 were 0,6,153,419,1432 respectively; earlier heights no better or tied candidate either. This does not establish binary minimization at arbitrary height. Exact values at H=5:
- 1/100: 7099616996359617676892419974067/14000000000000000000000000000000 = .5071154997399727
- 1/20: 246280842039069466947/458752000000000000000 = .5368496312584348
- 1/10: 8078633383666357/14000000000000000 = .5770452416904541
- 3/20: 284840025002226554489/458752000000000000000 = .6209019797237431
- 1/5: 285741778337/427246093750 = .6687990423247726
The single-defect formula checked exhaustively for t=0,...,8, every j and every binary word with source zero: PASS.

LP, 12 configurations; exact repaired dual lower bounds for r=4,K=6 (4096 words; 584 transition inequalities):
- 1/100: 820875891/1600000000 = .513047431875
- 1/20: 924945617/1600000000 = .578091010625
- 1/10: 1102775219/1600000000 = .689234511875
- 3/20: 262718487/320000000 = .820995271875
The latter two improve the analytic K bounds at those specific p; original lower bounds are twice these numbers. The LP primal solutions are numerical outer-relaxation candidates, not genuine invariant measures. All 12 numerical solves succeeded and all repaired duals passed exact column checks. Standalone witness verification: PASS 493595803/800000000. No divergence threshold improvement. No Lean compilation or formalization of these new theorems performed.

## 8. Residual research questions, not claimed reductions of intrinsic difficulty

- The analytic K(p) and its first-order response remain finite. Multiple additions can produce odd value 3 from 2+1 and higher values from collisions; the exact binary-background defect analysis cannot be reused as an independent-branching domination of this process. The next scale requires controlling these interactions, including the conditional odd-parent second-bit correlations and high tails.
- L(p)=infinity remains unproved at small p. LP hierarchy is complete for bounded-mean obstructions but the 12 finite bounds do not approach an impossibility result. A stationary law, if constructed, would only block this sufficient route, not refute the original conjecture; exterior parity finite energy is an additional property of original limits that can be exploited.
- Tail dependence excludes product and finite-dependence ansatzes, and the p^2 doubling bound excludes sufficiently high moments, but a heavy-tailed finite-mean stationary law remains compatible with these necessary conditions.
- A direct original-triangle mechanism that yields divergence without excluding all M_p remains possible. Full Lean formalization remains unstarted for this independent branch. Do not infer proof completion or success probability from number of lemmas or certificates.
