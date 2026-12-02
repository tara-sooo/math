# Divisibility blocks, parity and modular consistency — 2026-12-02 JST

Independent continuation of [TAIL_TRANSPORT.md](TAIL_TRANSPORT.md) and [README.md](README.md), based on af9cfe26ab7b045d0fc857892858805f8cb3e27d. Model: nonnegative integers, Y_i=X_i+X_(i+1) with probability p and |X_i-X_(i+1)| with probability 1-p, independent coins. Write s=min(p,1-p)>0, r=1-s, 0<p<1. Assume shift/time stationarity and IID fair parity except where explicitly weakened. The known finite-triangle variational/compactness bridge in README reduces original divergence to nonexistence of finite-mean such laws; actual original limits additionally have exterior parity finite energy. No new divergence threshold, no all-p proof, no Lean changes or formalization, no literature-priority claim.

## 1. Weighted divisibility criterion and reduction to primitive laws

Set D_k=P(3^k divides X_0, X_0 odd). For a positive odd x, sum_(1<=k<=v3(x))(3^k-3^(k-1))=3^v3(x)-1<=x. The odd mark excludes zero. Tonelli gives E X0 >= (2/3) sum_(k>=1) 3^k D_k. Thus either a divergent series or limsup_k 3^k D_k>0 suffices. Finite mean implies the summability and 3^k D_k->0.

For any odd m, G_m={m divides every site} is spatially invariant and forward invariant under every coin realization. By time stationarity its indicator is unchanged almost surely. A spatially invariant event in the joint law is independent of the full parity sigma-field: its conditional probability given the IID parity factor is shift invariant and therefore constant by Bernoulli ergodicity. In particular P(G_m and any given parity word of length n)=2^-n P(G_m).

For integer laws, V=min_(i in Z) v3(X_i), with v3(0)=infinity, is finite almost surely since IID parity supplies positive odd sites. V is nondecreasing under every update, so unchanged almost surely under time stationarity (apply each level event). Conditional on any V=j of positive probability, space/time stationarity, fair IID parity and finite mean (if assumed) persist. Divide all values by 3^j; homogeneity and oddness of 3 preserve these properties. Therefore existence of any finite-mean law implies existence of a primitive one with G_3 null. All G_(3^k), k>=1, are then null.

## 2. Exact local rule for valuations and scale-crossing flux

For nonnegative integers a,b, if v3(a) and v3(b) are different, both possible outputs have the minimum valuation. If both equal a finite j, divide by 3^j. Their two units mod 3 are either equal or negatives. Exactly one of addition and difference is divisible by 3, and the other is not. Consequently the output valuation either stays j or jumps to a value >=j+1 (possibly infinity on exact cancellation), with the jump probability in {p,1-p}. If both parents are zero, the output is zero. These facts concern divisibility and require no replacement of absolute differences by signed differences at the integer level.

More generally for every odd m, let fold_m(a)=min(a mod m,(-a) mod m). If one parent is divisible by m and the other is not, neither branch produces a multiple of m. If both are divisible, both branches do. If neither is divisible, a multiple is possible iff their folded residues coincide, and precisely one coin branch produces it (since 2 is invertible mod m). For these pairs define w(a,b)=p when a+b=0 mod m, and w(a,b)=1-p when a-b=0 mod m. Then s<=w<=r.

Unmarked one-step flux at level m is exactly
P(m|X0, m not divides X1) = E[1_(fold_m(X0)=fold_m(X1)>0) w(X0,X1)].
This follows by subtracting the probability of both parents divisible from stationarity of the one-site divisible probability. In particular at m=3^(k+1) the RHS includes every pair with v3(X0)=v3(X1)=k, giving a lower bound s P(V0=V1=k). With the parity mark,
D_(k+1) >= s P(v3(X0)=v3(X1)=k, parity(X0)!=parity(X1)).
Here the output parity is odd, hence infinity/zero is excluded. This is a genuine scale-crossing inequality. A comparison of the mixed-parity pair probability with D_k, sufficiently strong to force nonsummability, remains missing; exterior parity finite energy controls a neighbor's parity but not its valuation.

For k=1 there is an explicit small-cone lower bound. Write B_i=1_(3 does not divide X_i), D=D_1, and M=P(B0=B1=1, parity0!=parity1). Then D>=s M. On initial triples of parity 110 or 011 (total probability 1/4), discard cases in which either of the two odd parents is divisible by 3, at cost <=4D. The even child of the odd-odd pair is nondivisible with conditional probability >=s. Its neighboring odd child can fail nondivisibility with total probability at most 2D, by stationarity at the two output positions. Thus M>=s(1/4-4D)-2D. Combining,
D_1 >= s^2/[4(1+2s+4s^2)].
The width-three exact LP at p=1/10 below is stronger.

## 3. Exact divisible-run birth, lifetime and parity mass transport

For m odd, consider a maximal finite run of m-divisible sites, length n. All n-1 internal outputs are divisible, while the outputs at its two mixed boundaries are nondivisible, regardless of coins. Hence for n>=2 its descendant is a maximal run of length n-1, with the same left index in the right-neighbor convention. At n=1 it dies. No inherited run can merge with or extend into a newborn run. Every remaining output run is newborn and lies over a run of nonzero equal folded residues of length at least one more than its output length. This is an exact partition of runs, not a branching approximation. In a shift-stationary row, an infinite one-sided divisible run without global divisibility has probability zero: the events of a divisible half-line starting at consecutive indices are nested and have equal probabilities; iterate and reflect.

Let R_m(n,e) be the probability of a maximal run starting at index 0 of length n and parity word e, and C_m(n,e) the probability of such a newborn output run. The latter is an event in one stationary input/output pair. Let D denote adjacent XOR on finite binary words. Invariance and the partition above give
R_m(n,e)=C_m(n,e)+sum_(f: D f=e) R_m(n+1,f).
On summing over e and iterating, R_m(n)=sum_(l>=n) C_m(l), since R_m(N)<=1/N tends to zero (disjoint length-N runs). Moreover any specified newborn run of length l requires l independent favorable coins, so C_m(l,e)<=r^l 2^-l; the parity of the output word is fair uniform even conditional only on the time, not on the birth event. More precisely this bound follows by conditioning on the input, whose XOR output parity word has probability 2^-l, and multiplying the conditional coin bound. Thus C_m(l)<=r^l. Exponentially small unconditional run tails are uniform in m.

Spatial mass counting of each run gives
P(m|X0)=P(G_m)+sum_(l>=1) [l(l+1)/2] C_m(l).
For a newborn parity word e of length l, all its inherited descendants have parity D^t e, t=0,...,l-1. Write W(e)=sum_t number_of_ones(D^t e). Iterating the marked recurrence, or counting the inherited sites at every age, gives
P(m|X0, X0 odd)=P(G_m)/2+sum_(l>=1) sum_e C_m(l,e) W(e).
All sums are nonnegative; the global term uses section 1. This is an exact finite Pascal triangle parity weight, with 0<=W(e)<=l(l+1)/2 and W(e)=0 iff e is all zero. It separates the value zero from positive odd divisible values at every scale.

## 4. Exact parity-marked block balance, and the high-modulus barrier

For n>=1 and binary word b of length n let A_m(n,b)=P(all n sites divisible by m, parity word b). For d>=0 let H_m(n,d,b) be the expectation
1_(all n+d+1 input sites have the same nonzero folded residue mod m)
* 1_(D^(d+1) input parity=b)
* product_(i=0,...,n+d-1) w(X_i,X_(i+1)).
Here w is the exact favorable probability from section 2 on the common nonzero class (zero contribution outside this event). All n outputs divisible means all n+1 input folded residues agree: if zero, inheritance is certain; otherwise birth requires the independent favorable coins. Iterate this one-step balance, increasing the ancestor interval by one each time:
A_m(n,b)=sum_(d=0,...,t-1) H_m(n,d,b)
 + P(all n+t input sites divisible, D^t input parity=b).
The remainder tends to 2^-n P(G_m), by the half-line/global equivalence and parity-factor independence. In particular,
A_m(n,b)=2^-n P(G_m)+sum_(d>=0) H_m(n,d,b),
0<=A_m(n,b)-2^-n P(G_m)<=2^-n r^n/(1-r).
For the bound use H<=2^-n r^(n+d), since every XOR output word is uniform from a uniform longer input word (each row XOR map is surjective with two preimages per output). Summing b gives A_m(n)-P(G_m)<=r^n/(1-r). In a primitive law the unconditional probability that a specified length-n divisible block is inherited through t past generations is at most r^(n+t)/(1-r); for specified output parity b insert 2^-n. These are absolute bounds, not relative conditional lifetime bounds for rare blocks.

A precise obstacle at large m: if b has a 1, the input parity in H cannot be constant. A common folded residue among nonnegative integers all <m/2 would imply all those integers equal, hence constant parity. Thus any such birth term requires some input >=m/2. For fixed d this is a tail event, and H<=r^(n+d) (n+d+1) P(X0>=m/2). In a finite-mean law m P(X0>=m/2)->0. Summing the geometric factors gives m times the nonzero-parity birth series ->0, entirely consistent with the necessary finite-mean decay rather than contradicting it. For fixed n,d and m=3^k->infinity, the common nonzero folded event converges pointwise to all input integers equal and positive; the zero-producing branch is then the difference. Geometric domination permits exchanging the series and limit. Hence the unweighted block hierarchy converges consistently to the actual-zero block hierarchy. To prove divergence, control of the rare mixed-parity common-residue births weighted by m is required. Simply counting divisible sites including zeros cannot supply that.

For actual weak limits, exterior parity finite energy supplies a useful separate tail mark. Conditional on the magnitude at site 0, its neighbor has opposite parity with probability >=s (apply the finite-energy inequality to the two events of fixed parity at site 0 and X0>=u). Forcing addition gives an odd output >=X0. By stationarity
P(X0>=u, X0 odd)>=p s P(X0>=u).
This compares odd and total magnitude tails, but says nothing about the neighbor sharing a specified congruence class.

## 5. Infinite-line local pumping theorem, uniform over all stationary laws

The ring pumping proof does have a local consequence: for every k>=1, n>=1, binary word b of length n, there is an explicit strictly positive lower bound on A_(3^k)(n,b), independent of the stationary law. No finite moment is needed.

A deterministic control step for a divisible-by-3^(j-1) region: divide by 3^(j-1), make nonzero mod-3 indicator update by Boolean OR for h-1 steps, then use the zero-producing branch whenever both parents are nonzero (and any branch when both zero or mixed). At each OR step the branch is chosen to realize OR on the quotient; if a parent is outside the divisible region, use an arbitrary fixed branch. On an ancestor interval entirely divisible by 3^(j-1), the control is valid throughout the cone. The final output is divisible by 3^j except at boundaries of the OR word.

Boundary estimate: for any shift-stationary binary field B, let O_i=OR(B_i,...,B_(i+h-1)), h>=1. Then O_i!=O_(i+1) occurs iff one of the two exclusive endpoint patterns 1,0^h or 0^h,1 occurs. Their probabilities are equal by stationarity of O. Occurrences of 1,0^h have starting indices separated by at least h+1, so each probability <=1/(h+1). Thus P(O_i!=O_(i+1))<=2/(h+1). No temporal stationarity, independence or density assumption for B is needed.

Fix alpha=2^(n+2) k. Choose stage lengths h_j backwards, with n_j=n+sum_(l>j) h_l and h_j=alpha n_j. Thus total T=sum_j h_j=n[(1+alpha)^k-1]. Starting from the stationary integer row, apply the k deterministic, spatially equivariant control stages above to the whole line. At the start of stage j define the binary field B_i=1_(3^(j-1)|X_i and 3^j does not divide X_i), even at positions where the lower divisibility fails. This field remains spatially stationary since all preceding policies are equivariant. Mark the bad boundary events from its OR word; for the n_j needed output sites their union has probability <=2 n_j/(h_j+1)<2/alpha. Outside the union of all marked boundaries for all stages, induct from the initial (automatic) divisibility by 1 along the nested required intervals: the needed input of stage j is the n_j+h_j interval guaranteed by stage j-1, and all its relevant outputs gain divisibility. Hence the final n sites are all divisible by 3^k with failure probability <=2k/alpha=2^(-n-1). Parity is unaffected by all choices, adaptive or not; the final length-n parity word is IID fair by XOR surjectivity. Intersecting with specified b has probability >=2^(-n-1).

For the true independent-coin dynamics, condition on the same initial row. In the finite trapezoid of ancestors of the n final sites, the prescribed deterministic adaptive control uses at most N=nT+T(T-1)/2 coins. The probability to realize the control there is at least s^N, uniformly in the input. Conditional probability multiplication is valid since each choice depends only on parents. Time stationarity returns the final law to the initial one. Thus
A_(3^k)(n,b) >= 2^(-n-1) s^[nT+T(T-1)/2].
In particular with n=1,b=(1), T=(1+8k)^k-1,
D_k >= (1/4) s^[T(T+1)/2] >0.
The lower bound is very far below order 3^-k. It proves every all-divisible local cylinder with any prescribed parity has positive probability, including arbitrarily long odd-marked blocks. In the compatible compact residue space the support therefore contains the all-zero 3-adic coordinate field with arbitrary parity field. This is a support conclusion, not positive mass on infinite simultaneous divisibility, and not a finite-mean contradiction. It applies even in the primitive sector, where the global divisible event is null. The exponentially costly finite cone is precisely the difference from recurrent finite-ring pumping.

## 6. Modular stationary laws at p=1/2, signed/folded distinction

Let M be any positive modulus and fold_M identify residues a and -a (represented by min(a mod M,(-a) mod M)). fold_M(|a-b|)=fold_M(a-b) exactly. For p=1/2, conditional on folded inputs, changing either input orientation merely swaps the two equally likely folded outputs; the folded update is therefore a genuine autonomous Markov kernel, with independent output coins conditional on the whole folded row. For p!=1/2 this fails: at M=6 the pairs (1,1) and (1,5) have identical folded inputs but probabilities 1-p and p of folded zero, respectively. The full residue of an absolute difference is generally not the full residue of the signed difference.

Signed Haar fact: on Z/MZ let U_i be IID uniform. For any fixed sequence of edge signs epsilon_i, the linear map U_0,...,U_n -> (U_i+epsilon_i U_(i+1))_(i=0,...,n-1) has exactly M preimages for each output (choose first coordinate, solve recursively). Thus independent uniform residues remain IID under any independent signs. At p=1/2 folding this stationary law gives precisely the autonomous folded kernel. For M=3 the nonzero indicators are IID Bernoulli(2/3); the update is 00->0, mixed->1, 11->0 or 1 each with probability 1/2. This verifies the proposed nontrivial stationary law on the infinite line. Signed Haar invariance for other p does NOT prove unsigned folded invariance for those p.

Take M=2*3^k. Uniform signed residues on these moduli are projectively consistent; equivalently take IID Haar variables in Z/2Z x Z_3 and fold each level. The parity factor is fair and D_k=1/(2*3^k). The marginal is not the image of any probability on nonnegative integers (Haar 3-adic law assigns zero probability to every individual integer, and folding changes that by at most a factor two). In particular it has no finite-mean integer realization. This example exhibits the joint consistency issue across all finite moduli.

Classification within the IID folded class at p=1/2: lift a folded one-site law uniquely to a symmetric probability eta on Z/MZ. Its updated folded marginal is the folding of eta*eta, as follows from the symmetric signs and fair coin. The convolution is symmetric, so stationarity implies eta*eta=eta. Fourier coefficients satisfy hat_eta^2=hat_eta, hence are 0 or 1. The characters with coefficient 1 are exactly those equal to 1 on the support, i.e. the annihilator of the subgroup generated by that support. Fourier inversion gives uniform measure on that subgroup. With M=2*3^k and fair parity the subgroup has index 3^j, 0<=j<=k (even index would force even residues). Thus D_k=1/[2*3^(k-j)]>=1/(2*3^k). In a projectively consistent family the indices obey j_k=min(j_(k+1),k), hence j_k=min(j,k) for one fixed j in N union {infinity}. All such IID folded families violate finite mean, by section 1. This classification does not address correlated folded laws or p!=1/2. The original p=1/2 case is already settled by the finite-mean identity E X0=2E X0-2(1-p)E min(X0,X1), which at equality forces X0=X1 a.s., incompatible with IID parity. For p>1/2 it forces zero, and p=1 in the original triangle is elementary.

## 7. Exact obstructions to low-width congruence LPs

A width-two analytic counterexample to the one-site stationary relaxation works simultaneously for every modulus. For 0<p<=1/2, put a joint distribution on true integer pairs:
P(0,1)=P(1,0)=P(1,1)=1/4;
P(0,0)=(1-2p)/[4(1-p)];
P(2^j,2^j)=p^j/4 for j>=1.
All others zero. The weights sum to 1; first and second marginals agree; pair parity is IID fair. The one-site update reproduces the marginal exactly: mixed pairs give 1, the (1,1) pair gives 2 with probability p, the power-of-two pairs either double or give zero, and (0,0) stays zero. Nonzero even mass p^j/4 is preserved at each j. For p<1/2 its mean is 1/2+p/[2(1-2p)], finite, and D_k=0 for every k>=1. This is not an integer stationary process with IID full-row parity: the pair law forces a site of value 2^j to have both neighbors equal to itself, so any spatial extension has a constant-even component, impossible under IID full-row parity. Nonetheless all width-two stationary constraints, even with full integer magnitudes and all simultaneous modular projections, are satisfied. Width-three or other cross-site/time information is essential.

Finite folded LP at even modulus M: variables probability of full residue words w in (Z/MZ)^R. Impose normalization, equality of prefix/suffix length R-1 full residue marginals, IID parity word masses 2^-R, and equality of the folded length R-1 output marginal (using independent coin weights and exact fold of signed sum/difference) to the folded input prefix marginal. Every true stationary law is feasible. Full input orientations are retained, so no invalid p!=1/2 autonomous folded kernel is assumed. The objective is P(w0=M/2) for M=2*3^k, namely D_k.

Stronger oriented LP: variables on (w,h), with adjacent comparison bits h_i=1 when the actual X_i>=X_(i+1), 0 otherwise. Enforce equal prefix/suffix marginals of residues AND retained comparison bits, normalization, IID parity, and full (not folded) residue output length R-1 marginal equals the input prefix residue marginal. For difference branch output is (2h_i-1)(w_i-w_(i+1)) mod M; plus branch w_i+w_(i+1) mod M. This is exact conditional on actual residue/comparison state. Output comparisons, global magnitude/order consistency and higher-width constraints are relaxed. Every true stationary law induces feasibility. No assertion that every feasible solution is a true stationary process.

At p=1/10 the following exact certificates are supplied in divisibility_audit.py:
- M=6,R=3 folded LP dual: D_1>=1/400. 216 columns all checked by rational arithmetic. Dual vector y satisfies A^T y<=c, b^T y=1/400.
- M=18,R=3 folded LP primal: D_2=0 feasible. 111-word support, 433 equalities. The listed support and exact row elimination uniquely reconstruct nonnegative weights satisfying every equation and normalization; no residue 9 anywhere.
- M=18,R=3 stronger oriented LP primal: D_2=0 feasible even retaining full residue output and overlapping comparison consistency. 196 states on prescribed support, 981 equalities; no residue 9 anywhere. Exact row elimination reconstructs a nonnegative rational solution. These are finite-relaxation counterexamples to any strictly positive D_2 bound using only these constraints at this p, not counterexamples to the infinite-line theorem in section 5. The latter proves D_2>0 for every true stationary law.

Witness search used SciPy HiGHS with tightened primal/dual tolerances; solver output is not needed for acceptance. The support indices and rational dual are persisted in the standalone stdlib verifier. Exact execution:
    python divisibility_audit.py
    mod 6 width 3 dual: 1/400 PASS 216 columns
    mod 18 width 3 exact primal D2=0: PASS 111 support, 433 equations
    mod 18 width 3 full-residue/comparison exact primal D2=0: PASS 196 support, 981 equations
    signed Haar: 10908 word/sign cases PASS
    OR boundary bound: 20480 cyclic cases PASS
    fold/sign and divisibility: 16380 cases PASS
The Haar audit enumerates fixed sign maps; the boundary audit enumerates binary rings of length 1..10 and OR windows up to that length plus one; the folded audit checks sign/divisibility identities on six moduli. The analytic proofs above are not replaced by enumeration.

## 8. Remaining proof obligation

Local pumping yields arbitrary valuation with odd parity at positive density, but not the weighted series divergence. Exact run lifetime and birth transport reduce the criterion to proving nonsummability of 3^k times the odd-marked newborn Pascal parity mass. At high k the nonzero common-fold source with mixed parity forces a large parent; zero-run density alone is unrelated to this rare event. The scale-crossing bound in section 2 provides a concrete quantity to estimate, with genuine need for correlations of neighboring high valuations and parity. Width-two data at all scales are insufficient, and even comparison-aware width-three modulus 18 at p=0.1 admits zero D2. A useful next target is a multi-width, multi-modulus hierarchy combining full residue/comparison constraints with integer magnitude truncation and exterior parity finite energy, or a quantitative transport inequality between adjacent valuation levels. A finite-mean counterexample to the true stationary problem has not been obtained. No original-triangle divergence theorem at any new p is claimed.
