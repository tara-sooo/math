# Large-seed persistence and amplification (2026-12-02 JST)

Independent continuation of README.md at 4a2b6795b695f963b8e829fe38f9513fa6a0f639. No existing Lean source or workflow changed. All results below are paper proofs; the full divergence conjecture remains open in this branch. No external literature-priority claim. Model and variational principle are as in README.md.

## 1. Pure differences: exact edge contribution

Work on Z, with X_(t+1,i)=|X_(t,i)-X_(t,i+1)|, initial X_(0,0)=M>=2 and other initial coordinates B_i in {0,1}. The affected cone is [-t,0]. Define R(M)=sum_(t>=0,i) (X_(t,i)-1)_+. This differs from excess over parity used in README; it is a lower bound on that excess. Outside the cone values are binary and contribute zero. By the maximum principle all values are <=M.

Each extremal value has just one parent in the affected cone and one binary exterior parent. For either side, until reaching 1, it is M minus the sum of the successive binary exterior parent values. Thus it is >= M-t for t<=M-1. Count both edges but the initial vertex only once:
R(M)>=(M-1)+2 sum_(t=1)^(M-2)(M-1-t)=(M-1)^2.
There is a nonbinary vertex through time M-2, inclusive, and the two extremal nonbinary vertices have separation M-2 at that time.

With IID fair background, the sequence of exterior parent bits on either extremal path is IID fair: at time t its XOR expression uses an initial interval of t+1 background bits, including a fresh extreme initial bit with coefficient 1, absent from all earlier expressions. Conditional on earlier bits the next bit is fair. The two sequences use disjoint initial half-lines and are independent. The first time tau the edge reaches 1 has negative binomial law (number of Bernoulli(1/2) trials to obtain M-1 successes), E tau=2(M-1), Var tau=2(M-1). After reaching 1 it stays binary. At each level M,M-1,...,2 the expected number of visited times is 2. Exact expected edge mass, counting the initial vertex once, is therefore
E R(M)>=(M-1)(2M-1).
Moreover E global lifetime (number of times before all values binary) >= E max(tau_L,tau_R) >=2(M-1). Chebyshev yields each edge's lifetime / M -> 2 in probability. No upper bound on full lifetime or infinite integrated mass follows from this argument. For a finite horizon T, R_[0,T] <= (M-1)(T+1)(T+2)/2.

## 2. Exact undecreased-maximum law for every M

Claim: for an apex with initial ancestor interval of length t+1 containing the seed at offset j, X=M iff every other bit in that interval is zero and binom(t,j) is odd.

Proof by induction on t. If an apex is M, the maximum principle implies its parents are M and 0. The parent at M has, by induction, no nonzero background bit in its ancestor interval. The other parent's interval adds just one new extreme bit. If that bit is 1, temporarily change it to 0. In the modified cone its apex is 0 or M (all input values 0 or M, so the normalized process is XOR). Changing a single extreme bit changes the apex by at most 1: there is a unique causal path and abs difference is 1-Lipschitz in either parent. If the modified apex is M, the actual value >=M-1>0. If it is 0, parity flips because the extreme binomial coefficient is 1, so the actual value is 1. Both contradict a zero parent. The new bit is zero. With all other bits zero the normalized XOR apex is precisely binom(t,j) mod 2, proving necessity and sufficiency. The t=0 case is immediate.

Consequently E N_t(M)=w_t 2^(-t), where N_t counts vertices exactly M, w_t=2^popcount(t). E sum N_t = S=product_(k>=0)(1+2^(1-2^k))=3.40147099057281..., independent of M. Expected contribution at exactly M to R is (M-1)S. P(N_t>0)<=w_t/2^t; this also bounds probability that the undecreased maximum survives at or beyond time t, because M cannot reappear after it disappears globally. For M=2 this gives the full R expectation (with our excess-over-1 convention). For M>2, values M-1,...,2 can remain, and the exact plateau bound does not control their interacting descendants.

## 3. Arbitrary mixed coins: uniform coupling and repeated amplification

Use the same independent coins in two full processes: X with the original seed M and arbitrary binary exterior, and M Z where Z starts at one unit seed and all other sites zero. For either update f(a,b)=a+b or |a-b|, |f(a,b)-f(c,d)|<=|a-c|+|b-d|. Homogeneity gives MZ as the second process. Induction yields for any descendant apex at depth t and seed offset j:
|X-MZ|<= sum_(k!=j) binom(t,k) B_k <= 2^t-binom(t,j).
This is a pathwise bound for all coin patterns and includes every collision and cancellation; it does not assume independently reproducing descendants. Outside the cone the zero model remains zero, and the two edges are identically 1 in Z for every coin pattern.

Put T=floor(log2(M/2)). For t<=T, if Z>=1 then X>=M/2. In the cone, parity of Z is the XOR seed pattern, independently of coins, so at least w_t such vertices are guaranteed. If 2^r<=T+1, then sum_(t=0)^(2^r-1) w_t=3^r. Thus the actual process has integrated mass >=(M/2)3^floor(log2(T+1)) over those times, of order M (log M)^log2(3); for M>=4, excess over 1 on these vertices is >= M/4. This lower bound is weaker than section 1 at p=0, but applies to the full mixed process. It counts only the guaranteed high sites, not all background mass.

A stronger amplitude mechanism uses the diagonal one cell inside either edge of Z. In moving coordinates write Z_(t,0)=1 and U_t=Z_(t,1), initialized U_1=1. For t>=1:
U_(t+1)=U_t+1 with probability p, and |U_t-1| otherwise.
These coins are independent in time. Thus any run of k consecutive plus coins forces U>=k at its endpoint, regardless of all previous outcomes or other interior coins. In the actual process, at such a time <=T we have X>=(k-1/2)M. Partition the T-1 updates into n=floor((T-1)/k) disjoint k-blocks. For every fixed 0<p<1:
P(max_(t<=T,i) X_(t,i)>=(k-1/2)M) >= 1-(1-p^k)^n >= 1-exp(-n p^k).
Choose k=floor(c log(T)/log(1/p)) with any fixed 0<c<1. Then n p^k grows at least of order T^(1-c)/log T, so the lower bound tends to 1 as M->infinity, with k of order log log M. In particular a factor arbitrarily larger than 1 occurs with probability tending to 1, conditional on starting from the isolated seed against binary exterior. For a desired failure probability delta and fixed k, it suffices that floor((T-1)/k)*p^k>=log(1/delta), hence one may take M>=2^(2+k*ceil(p^(-k)*log(1/delta))). This is an explicit, very large sufficient scale. For p=1 all updates add and the original conjecture is immediate.

In the homogeneous zero exterior the same argument for each fixed k and infinitely many disjoint blocks proves sup_t U_t=infinity almost surely for any p>0, even at tiny p. For p<1/2 this does not mean U_t tends to infinity: it is a positive recurrent birth-death chain with period two, stationary probabilities pi_0=(q-p)/(2q), pi_j=pi_0/q*(p/q)^(j-1), j>=1, q=1-p, mean 1/[2(q-p)]. Verify by detailed balance, normalization and summing the geometric series. Thus infinite record heights are compatible with bounded stationary expected height on a strip. The two edge values remain exactly M in the homogeneous model.

## 4. Seed generation costs and failure of automatic regeneration

For arbitrary nonnegative parents a,x,b, the two-step doubling gadget in README section 5 produces a center >=2x with conditional probability at least p^2. This follows from all-plus and at least one mixed first pair followed by plus. Iterate at successive centers, independent future coins: starting x>=1, a value >=2^h at depth 2h has probability at least p^(2h). To reach >=M take h=ceil(log2 M); the guaranteed probability is >=p^2 M^(-2 log2(1/p)). No isolation guarantee is provided.

From an IID binary input there is a different explicit event that generates an EXACT isolated seed 2^h with a zero buffer of radius T. Start with an all-one block of length 2T+1+h. Force all coins plus on the first h-1 shrinking rows; they end in a constant 2^(h-1) row of length 2T+2. On the next row force a single central plus and the other 2T coins to be differences. The result is length 2T+1 with just the seed 2^h and zeros elsewhere. For h>=1, its probability is exactly
2^(-(2T+1+h)) p^((h-1)(2T+1)+h(h-1)/2+1) (1-p)^(2T).
The future height-T descendant cone of the central seed only sees this buffer and has exact homogeneous dynamics. For T proportional to h and fixed 0<p<1, this event has cost exp(-Theta(h^2)), while the proved amplification factor is O(log h) (a lower guarantee, not a maximum bound) and the basic mass guarantee is 2^h times a polynomial in h. Their product tends to zero. This is the cost of this particular construction, not a general upper bound on the probability of isolation or subsequent growth.

The polynomial cost of the two-step gadget cannot be multiplied by the isolated-seed amplification probability as if they applied to the same conditioning event: the gadget creates other large values too. The explicit zero-buffer event is costlier and applies to IID binary inputs only, not arbitrary fair-parity minimizing inputs or stationary laws. Even from an isolated seed, the amplified near-edge value coexists with an old edge of size about M and unknown interior. Restarting the binary-background estimate at this value is invalid. The amplification lemma proves large conditional record growth, not a supercritical regenerative process. A proof of divergence needs a multi-scale renewal inequality, or a way to exploit the coexistence of high values without assuming their independent reproduction.

## 5. New stationary obstruction: magnitude-weighted adjacency overlap

Let mu be space/time stationary with fair IID parity and finite m=E X_0. Let q=1-p, 0<p<1. Set h_u(x)=(x-u)_+, H(u)=E h_u(X_0), G(u)=E[X_0 1_(X_0>u)], J(u)=E[min(X_0,X_1) 1_(max(X_0,X_1)>u)] for integer u>=1. For a>=b>=0, h_u(a+b)>=h_u(a)+h_u(b); and
h_u(a)+h_u(b)-h_u(a-b) <= b+h_u(b)<=2b.
If a<=u the LHS is zero. Hence for every input pair, including comparable large parents and exact cancellations, the conditional expected h_u of the output is >=h_u(a)+h_u(b)-2q min(a,b)1_(max(a,b)>u). Taking stationary expectations gives the necessary inequality
J(u)>=H(u)/(2q).

By the inherited F(2u)>=p^2 F(u), for F(u)=Pr(X_0>=u), H(u)>=u F(2u)>=p^2 u F(u). Hence G(u)=H(u)+u Pr(X_0>u)<=(1+p^(-2))H(u). The stationary tail is unbounded, so G(u)>0. Write C=1+p^(-2) and eps=1/(8q C); for q extremely small this eps could exceed 1, but no finite positive-mean stationary law exists for p>1/4 by the mean identity m=2m-2q E min and E min<=m (indeed this direct argument excludes p>1/2; for safety use only p<=1/2 here). For p<=1/2 eps<1. On max>u, min<eps max the expected contribution to J is <=eps E[max 1_(max>u)]<=2eps G(u)<=H(u)/(4q). Thus
E[min(X_0,X_1) 1_(max>u,min>=eps max)]>=H(u)/(4q).
Bound the left above by the sum of the two directed comparable-tail masses and use shift invariance:
E[X_0 1_(X_0>u, X_1>=eps X_0)] + E[X_0 1_(X_0>u, X_(-1)>=eps X_0)] >= G(u)/(4q C).
Under the tail-size-biased law with density X_0 1_(X_0>u)/G(u), the probability of at least one adjacent value >=eps X_0 is therefore >=1/(8q C)=eps, uniformly for every u>=1. This is stronger than non-independence of tail indicators: a fixed positive fraction of the large-value mass has a comparable immediate neighbor even arbitrarily far in the tail. In particular an asymptotically isolated large-value ansatz (under tail-size-bias) is impossible. For p>1/2 the direct mean identity excludes a finite-mean stationary law; at p=1/2 equality forces a=b almost surely, contradicting IID fair parity. This section needs no assumption of exterior parity finite energy. That stronger property might help control the comparable clusters, but it concerns parity, not their magnitudes.

## 6. General finite-block interaction inequality (stationary and variational)

For depth t and seed offset j, let Z_(t,j) denote the one-unit homogeneous apex coefficient and A_j=E Z_(t,j), independent of initial values. The parity constraint gives sum_j A_j>=w_t; the two extremes give sum>=2 for t>=1. For arbitrary nonnegative inputs x_0,...,x_t, restrict to the event E_j={x_j>u, all other x_k<=u}. These events are disjoint. Coupling with the same coins and a homogeneous single x_j seed yields
h_u(Y)>=h_u(x_j Z_(t,j))-sum_(k!=j) binom(t,k)x_k.
Because Z is a nonnegative integer, h_u(x_j Z)>=Z h_u(x_j). Summing disjoint cases, averaging coins, using stationarity and union bounds:
H(u) >= (sum_j A_j)H(u)
 - sum_(j,k!=j) [ A_j E(h_u(X_j)1_(X_k>u)) + binom(t,k) E(X_k 1_(X_j>u)) ].
Each term is finite if m finite. This inequality accounts for loss of uniqueness and actual worst-case collision/coupling error explicitly, without treating descendants as independent. It is a family of finite-block necessary conditions; for t with many parity descendants, it demands that interaction terms compensate the single-seed multiplication. It can be added to the finite stationary LP framework by working at finite u with bounded truncations and controlling omitted high-input terms, or used as a target for new tail-correlation inequalities. The corresponding nonstationary inequality before identifying H at input/output applies to arbitrary finite cones, including parity-conditioned minimizers in the definition of C_H. It does not yet give an unbounded C_H lower bound.

## 7. Verification and limitations

Run python large_seed_audit.py (stdlib only). Exact exhaustive results observed: plateau cases 143367 (M=2,3,4,5,8,16,32; t=0,...,10, every background bit word and offset), coupling cases 336292 (M=2,3,8,16; t=0,...,4; every background word, offset and coin word). Both passed. No Lean kernel formalization of these results. The previous README results remain inherited, not rerun. No claim of the full proof, of a finite pure-difference R(M) upper bound for all M, or of self-sustaining growth in the full random environment.

The new proved results are the exact edge expectation and exact undecreased-maximum law, a high-probability unbounded-factor amplification at the logarithmic time scale for large isolated seeds even with all actual coins active, explicit formation/amplification cost tradeoffs, and new magnitude-weighted interaction constraints for stationary laws. The open step is to derive renewal or tail-overlap amplification in the actual correlated process, not just the binary exterior. If that excludes all finite-mean stationary laws with IID fair parity (or the narrower class of original weak limits from README), the existing bridge yields original divergence for 0<p<1. p=1 is elementary.
