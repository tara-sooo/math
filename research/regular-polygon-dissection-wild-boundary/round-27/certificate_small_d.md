# Continuum certificate: the proper-nondiscrete square–hexagon gap exceeds 1/64

**Status:** classical lemmas and executable outward numerical certificate, not Lean. Unit regular-hexagon side. The period is the vertical displacement \(d>0\) in the three actual motions \(1,(x+a,y+d),(x+b,-y)\). This does not exclude all larger periods, produce a dissection, or cover the full-plane-dense lane. There is no count of proper-nondiscrete witnesses.

## Mathematical reduction

Use [direct caps](direct_cap_lattice_obstruction.md), especially the corrected target threshold \(K_0+d\), and [sheared tips and mixed holes](shear_mixed_hole_tests.md), together with R08 §5.1. A hypothetical \(0<d\le1/64\) gives true real parameters
\[
  0\le t_H\le\tfrac12,\quad 0<t_Q\le1/\sqrt2,\quad
  -d/2\le c\le H-e/2<23/20,\quad 0\le e\le d .
\]
Here \(t_H=\sin\theta_H\), \(t_Q=q/\sqrt A\); \(A=3\sqrt3/2\), square projections \(p\ge q>0\), \(H=(p+q)/2\), and the target center is \(C=c+x-H+e\ge0\). The constant \(23/20\) is strictly above \(\sqrt{A/2}\), which bounds \(H\). Reflection signs have not been fixed independently: direct scalar formulas are sign invariant, and the shear uses the minimum slope discrepancy over both relative signs. The signed center normalization is justified separately; it does not assume both original centers positive.

The box contractor uses cap (3.1), one-label second moment (3.2), both tip inequalities §1, reflected-hole tests (3.1)–(3.2), and shoulder (3.3). Take the common upper bound \(D=1/64\) for all unknown \(d\). In each bound with \(d\) multiplying a nonnegative factor use \(D\); in each lower bound on a positive cap length replace the subtracted \(d\) by \(D\). Retain \(e\) as a real independent box parameter; its allowed interval \([0,D]\) is a relaxation. In the second moment,
\[
  -z^2-\Delta-D\sqrt{c^2+5/24}
  \le c(2z-D)
  \le -z^2-\Delta+D\sqrt{c^2+5/24}+D^2,\qquad z=x-H+e.
\]
The zero-side cases in conditional contractions are simply not contracted.

The verifier next tries each of four necessary central-band tests of R08:
\[
\begin{aligned}
 S([-r,r])&\le T([-r,r+D]),& T([-r,r])&\le S([-r-D,r]),\\
 T([-r+D,r])&\le S([-r,r]),& S([-r,r-D])&\le T([-r,r]).
\end{aligned}
\]
Here \(S,T\) denote uniform distributions of the vertical coordinate for the equal-area polygons, not allocations to closed pieces. Each inequality follows from the supported fractional–Hall condition or exact two-way area Hall. The common unknown \(d\) has been enlarged to \(D\) in the correct monotone direction. Translate the height origin to the source top \(r_S=c+x\) and test \(r=r_S-w\) for candidate constants \(w\). Thus the moving lower band threshold is \(w-2r_S\); upper one is \(-w\). Restrict \(w\le\inf r_S-D\), which ensures all central-band inequalities are applicable. An accepted cut is a certificate for the whole remaining real box. Candidate \(w\) selection and box split preferences have no evidentiary role.

## Fixed-point audit

Set \(Q=2^{21}\). Closed intervals with integer endpoints are in units \(1/Q\); they contain all real values, not just grid values. Square root endpoints come from integer-corrected roots; \(\sqrt3\), the square side, and the relevant sine/cosine intervals are enclosed. Integer sums and products in the scalar and geometric interval arithmetic are exactly represented by binary64 (in particular, products formed before division by \(Q\) are \(<2^{53}\)). Division by \(Q\) is exact. For the remaining non-power-of-two scalar ratios, the code adds at least one integer grid unit on the safe side, using outward division also for all subsequent half-endpoints. Quotients before this cushion have absolute magnitude \(<2^{50}\) even when the denominator interval has lower integer endpoint one. No pruning uses a strictly interior-rounded endpoint.

For each host triangulate from its center into equal-area fans. Its CDF is the mean of the uniform CDFs of the fans; the latter are piecewise quadratic in the three vertex heights. At fixed barycentric coordinates, the box's true height and the midpoint fan height differ by at most the maximum recorded vertex/center error \(E/Q\). Consequently a true band lower bound uses the midpoint fan band narrowed by \(E/Q\) at both ends; an upper bound uses the enlarged band. One may also use the appropriate extremum of the boxwise moving lower threshold.

The probability scale is \(M=2^{24}\). The integer numerator form \(M t^2\) is exactly represented because \(t^2<2^{53}\) and \(M\) is a power of two; the denominators are exact integer products of height gaps. On any active fan branch the exact quotient lies in \([0,M]\). Its binary64 division error is below one probability unit, and flooring adds less than one unit. (The final division by fan count has an error below \(2^{-25}\) units.) Thus each band has error \(<4.001\) and each pairwise comparison error \(<8.002\) probability units. The implemented strict gap \(>14\) is safe. This is an error-bounded integer-grid certificate, not a heuristic floating-point comparison. The four ratio contractions use collars separate from this CDF error argument.

Every live box is rejected by one of these necessary tests, subdivided into two closed children whose union is the box, or reported unresolved. The children overlap at the integer midpoint; a parent contraction has already been checked as outer. Initial domain is collapsed only by those necessary constraints. Zero pending boxes and zero unresolved boxes certify the continuum, not merely the tested orientations.

## Standalone verification and readback

The stable 6,922-byte payload [verify_small_d.js](verify_small_d.js) was reread verbatim before the checked native execution. Standalone command:

    node verify_small_d.js 64 2500000

The checked native execution used the identical function and arguments plus a shorter progress interval, evaluating the reread payload with an appended call to `solve(64,2500000,100000)`. Progress at 100,000 processed boxes:
    
    {"done":100000,"leaf":49993,"left":13,"empty":8526,"D":32768}

Terminal output:

    {"den":64,"Q":2097152,"D":32768,"done":169415,"leaf":84708,"empty":18704,"failed":0,"pending":0,"maxDepth":22}

Thus 18,704 leaves are rejected by scalar constraints and 66,004 by a signed CDF comparison. The older development result with 169,411 boxes is superseded: the current artifact explicitly repairs outward rounding of several scalar contractions. The checked native calculation was independently reproduced with the local Node v24.24.0 command on the exact same source. No Lean verification was performed.

## Exact unsigned upper-list consequence

In R06 generic phase, let \(N=J^2+3Y^2\), with positive integer \(J,Y\), \(3Y<J\), \(J\equiv Y\pmod2\). Then \(d=3/\sqrt N\), so the new result forces \(N<36864\). The distinguished square side parameter satisfies \(12k^4<N^2\). At vertex-up use R11's even \(m=3/d\), which now obeys \(m<192\), and \(12k^4<m^4\). R10 already excluded horizontal-sided. Straight integer loops over these exact ranges give:

| Family | Raw unsigned full geometries under the new lower bound | Also remove R11 \(d\ge1/4\) |
|---|---:|---:|
| Generic | 186,053 (2,708 \((J,Y)\) pairs) | 186,030 |
| Vertex-up | 4,853 | 4,832 |
| Total | 190,906 | 190,862 |

These are counts for the stated parity/norm/square-side predicates before all other later masks or isolated geometry proofs. They are upper-list sizes, not certified surviving geometries. Sign choices, real centers, physical horizontal coefficients, and piece topologies are not encoded by a raw unsigned entry.

## Stronger completed replay at denominator 56

The identical source was executed locally as follows:
    
    node verify_small_d.js 56 3500000

Its terminal record was

    {"den":56,"Q":2097152,"D":37450,"done":1969839,"leaf":984920,"empty":49355,"failed":0,"pending":0,"maxDepth":27}

Thus **\(d>37450/2097152>1/56\)**, uniformly in the stated proper-nondiscrete hexagon/square model. Here the target \(1/56\) was rounded **upward** before testing the closed parameter box. For generic \(d=3/\sqrt N\) the exact strict arithmetic inequality \(37450^2N<9\cdot2097152^2\) yields \(N\le28222\); the generic raw upper list then has 2,063 unsigned \((J,|Y|)\) pairs, 123,955 unsigned full tuples (247,910 signed). For vertex-up the prior even-index condition now leaves \(m\le166\) and 3,705 raw unsigned full tuples. These are arithmetic upper lists before the other exclusion rounds, not surviving witnesses.

Parallel exploratory runs at denominators 52 and 48 stopped at a budget of 3,500,000 boxes with 19 and 23 pending boxes, respectively; they furnish **no exclusion** at those thresholds. All terminal records, including the capped runs, are preserved in [the execution log](continuum_checker_results.txt).
