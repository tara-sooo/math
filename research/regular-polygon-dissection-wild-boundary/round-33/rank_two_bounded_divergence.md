# Higher-rank bounded angular divergence does not force jump-class cancellation

**Classical angular countermodel to an inference, not an actual finite physical orbit.** Write \(U_\alpha f(\theta)=f(\theta-\alpha)\) on the unit circle. For Lebesgue-a.e. pair \((\alpha,\beta)\in(\mathbb R/\mathbb Z)^2\), **every** finitely stepped real function \(D\) of integral zero has a representation
\[
                  D=(I-U_\alpha)W_1+(I-U_\beta)W_2,\qquad W_i\in L^\infty.
\]
Constants may be added so both bounded functions are nonnegative. In particular take \(D=+1\) on one semicircle and \(-1\) on the other. For rationally independent \(1,\alpha,\beta\) its two nonzero jumps are in distinct angular group orbits, so neither class cancels. This refutes an attempted extension of the [cyclic finite-orbit endpoint law](../round-32/angular_endpoint_rim_balance.md) using only the higher-rank bounded-divergence identity. It does not assert unit edge capacities, membership of angular sectors in an actual matched graph, or realization of these a.e. parameters as rank-two point holonomy of the Euclidean model. In particular it does not settle the exact algebraic holonomy pairs of R32.

## 1. A simultaneous dyadic averaging estimate

For a positive integer \(N\) put
\[
 A_N=N^{-2}\sum_{0\le j,k<N}U_\alpha^j U_\beta^k,\qquad
 B_N(t)=N^{-1}\sum_{0\le j<N}e^{-2\pi i jt}.
\]
For any nonzero integer \(l\), the expectation over independent uniform \(\alpha,\beta\) of \(|B_N(l\alpha)B_N(l\beta)|\) is at most \(C(\log(2N)/N)^2\). Indeed each \(l\alpha\) is uniform, and the geometric sum bound \(|B_N(t)|\le\min(1,1/(2N\|t\|))\) gives the single expectation by integration.

For any circular interval \(J\), sandwich its indicator between piecewise-linear functions with linear transition ramps of width \(\varepsilon\) at the two endpoints. If the interval or its complement is shorter than the ramps, use the corresponding zero minorant or one majorant on the small side. The integral error is at most \(2\varepsilon\) per envelope. Each envelope has total variation \(\le2\) and distributional derivative of variation \(O(1/\varepsilon)\); hence its \(l\)-th coefficient in absolute value is at most \(C\min(1/|l|,1/(\varepsilon l^2))\) by integration by parts once or twice. These bounds are uniform in the endpoint choices. Absolute convergence of the piecewise-linear Fourier series gives, simultaneously over all \(J\),
\[
 \big\| A_N{\bf1}_J-|J|\big\|_\infty
   \le 2\varepsilon+
       C\sum_{l\ge1}\min(1/l,1/(\varepsilon l^2))
                       |B_N(l\alpha)B_N(l\beta)|.
\]
Here endpoint conventions do not affect the essential norm. There is no need to take an uncountable random supremum: the right side is one measurable bound for every interval. With \(\varepsilon=N^{-2}\) its expectation is \(O(\log^3(2N)/N^2)\). Markov's inequality and Borel–Cantelli on \(N=2^j\) show that for a single conull set of pairs the bound is \(O(N^{-3/2})\) along all dyadic sizes. It applies to every interval simultaneously and hence to every finite zero-mean step function \(D\), with a constant depending on the finite step function.

## 2. Summable rectangular telescoping

Write \(Q_1=(I+U_\alpha^N)/2\), \(Q_2=(I+U_\beta^N)/2\). The operators commute and \(A_{2N}=Q_1Q_2A_N\). Since \(I-Q_1Q_2=(I-Q_1)+Q_1(I-Q_2)\) and \(I-U^N=(I-U)\sum_{j=0}^{N-1}U^j\), the difference \(A_ND-A_{2N}D\) is a divergence with two explicit coefficient functions:
\[
 W_{1,N}=\tfrac12\sum_{j=0}^{N-1}U_\alpha^j A_ND,\qquad
 W_{2,N}=\tfrac12 Q_1\sum_{j=0}^{N-1}U_\beta^j A_ND.
\]
Their sup norms are at most \((N/2)\|A_ND\|_\infty=O(N^{-1/2})\). Summing over dyadic \(N\) gives bounded \(W_1,W_2\) and telescopes from \(A_1D=D\) to zero because the averaged discrepancy tends uniformly essentially to zero. This proves the result. In particular the loss of jump information in rank two is not just an artifact of permitting unbounded transfers.
