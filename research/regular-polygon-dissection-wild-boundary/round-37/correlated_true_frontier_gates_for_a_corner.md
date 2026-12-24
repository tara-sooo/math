# Six correlated parameters for backward/forward true-frontier tests in the last corner macro

This note explains the extra cuts in [the fixed verifier](check_corner_correlated_frontier_gates.cpp), commit 8ad3b0e56a74cb4a3783aedf7cc32b6244c211e8. It is a validation method, not a claim that all corner poses have already been excluded. See [the 319 macro ledger](one_corner_expanded_319_macroshards.txt) and [the disjoint 17/24 supplement](one_corner_last_macro_17_of_24.txt).

## Actual root marks

Use the normalization of [the corner paper](one_square_corner_exact_complementary_germs.md) and the standard circumscribed-radius-one square with vertices \(A=1,B=i,C=-1,D=-i\). The baseline input chart has five cases and eight determinant signatures. The extra cut only runs in mode 2, positive determinant for all movers. The anchored material 0 sends its true source tip \(V_0\) to \(A\), and its source wing towards \(V_1\) along \(AB\). Its exact multiplier is \(e^{-\pi i/12}\). The two infinite-cone foreign corner lists are \(C,D\) for label 1 and \(D,A\) for label 2. Actual masks can contain fewer foreign corners, never an additional one. Besides \(A\)'s source tip no second true tip is on the square rim. Thus \(C\) is an exclusive physical corner of label 1, \(B\) is exclusive for 0 and the nonzero additional owner at \(A\) is 2. The complete \(AB\) belongs to 0 by the true rim argument; the true relative interior of its inverse is on the source rim. Put \(x_B=f_0^{-1}B\), in the relative interior of \(V_0V_1\). The open segment from \(x_B\) towards \(V_1\) is unavailable to 0 (its image is outside the square) and to 2 (zero actual opposite-side contacts). Therefore its full closure belongs to 1. The root catalogue consists of the true triangle tips with their own labels; \((A,0),(A,2),(B,0),(C,1)\); \((x_B,0),(x_B,1)\); and the seven interior eighth-subdivision points on each of the \(0\)-owned \(AB\) and \(1\)-owned \([x_B,V_1]\). Each listed point belongs to the actual frontier of its **specified** label. It need not be unique among owners for the test.

For a named edge at \(z\), write \(w=f_i z\) or \(w=f_i^{-1}z\) in the other host as appropriate. These strict rules iterate without area hypotheses:
* **Missing:** if \(w\) is strictly outside its host, the closed material \(i\) is absent at \(z\). The same is true if at \(w\) some other label is known to occupy a full open neighbourhood.
* **Full:** if \(w\) is strictly in its host interior and the two other closed labels are absent there, its whole sufficiently small open neighbourhood is material \(i\). The same is true at \(z\) by the material isometry.

The rules are proved simultaneously by induction. At unknown cases we infer nothing. Neither a *Missing* nor a *Full* verdict is possible at a compulsory frontier mark. This does not assume that membership alone gives positive local area. The code runs these cuts before the older tests with a finite recursion depth; a missed certificate is not evidence of feasibility.

## Exact affine enclosures

Use fixed-point scale \(D=10^7\). A scalar jet \((c,a_1,\dots,a_6,r)\) encloses a true value in the form \(c+\sum a_\nu t_\nu+[-r,r]\), in units \(D^{-1}\), with six **common** real noises \(|t_\nu|\le1\) for the two unanchored triples of chart coordinates. The elementary functions propagate those same coordinates at every step, also when an identical label reappears arbitrarily far along the candidate word. For ranges use their ordinary integer midpoint with halfwidth rounded up. Let \(R_x=r_x+\sum|a_\nu^x|\). For multiplication take the central product and the six first derivatives divided by \(D\), truncating each to an integer; an outward remainder is
\[
 7+\left\lceil\frac{|c_x|r_y+|c_y|r_x+R_x R_y}{D}\right\rceil .
\]
The seven units cover all seven separate truncations, using the same noises. For a reciprocal with \(c>R_x\), use central \(D^2/c\), coefficients \(-D^2 a_\nu/c^2\), and remainder
\[
 7+\left\lceil D^2r_x/c^2\right\rceil+
        \left\lceil D^2 R_x^2\big/\big[c^2(c-R_x)\big]\right\rceil .
\]
This is the exact reciprocal identity with its quadratic tail. Sum/difference add the two radii; products/remainders involving four scaled factors use signed 128-bit integer arithmetic. Complex operations are pairs of these real operations.

In the chart of the fixed header [077966d7](https://github.com/tara-sooo/math/commit/077966d721500b96a007e735a8cf4e0d8cefdcfc), write in unscaled units
\[
 u=\frac{3-v^2+2\sqrt3\,i\,v}{3+v^2},\quad x=X+Ya,\quad x'=X+Yb,\quad
 t=\bar u(x-\bar x'),\quad l=\Im t+\Re t/\sqrt3 .
\]
Then \(y_i=E_5(x-u(\sqrt3/2+i/2)l)\), with \(E_5\) the appropriate target chart's root direction. This is the header's sample-intersection formula before rounding. The physical direct multiplier is \(-E_5u\bar E_i\), \(V_i=R E_i\). The circumscribed triangle radius \(R=\sqrt{8/(3\sqrt3)}\) and the constants \(\sqrt3/2,1/\sqrt2,1/\sqrt3,\cos(\pi/12),-\sin(\pi/12)\) are enclosed respectively by the displayed integer centers and 2,1,1,1,3,3 units of radius (check by squaring). Thus \((x,y)\in Q^\circ\) iff both \(|x+y|<1\) and \(|x-y|<1\); membership in the triangle interior is exactly \(2x+R>0,\ R-x+\sqrt3 y>0,\ R-x-\sqrt3 y>0\). Taking strict upper or lower inequalities on the enclosures is safe. The complementary strictly-outside alternatives are equally exact. No floating point is used by this added proof rule. Some inherited exploratory routines in the old code can propose test sites numerically; those sites can only prune after independent integer inequalities pass.

For the ordinary 64-bit central products, the tests stop advancing any state whose absolute coordinate midpoint exceeds \(15D\) or whose per-coordinate total uncertainty exceeds \(2D\); the immediately following operation multiplies by bounded near-unit coordinate entries or true host constants. The box jet builder has \(0\le a,b\le1\), \(|v|\le0.465\) in this two-double chart, with \(3+v^2\ge3\). The linear products in a pose/point application are bounded even with these stop values: prior to its rotation the coordinate center has absolute value less than \(19D\), while a chart multiplier's center is at most \(2D\); center/linear products stay well below \(2^{63}\). The reciprocal and quadratic-error evaluations use the 128-bit temporaries above. In particular an uncertain calculation returning no certificate does not turn into a valid leaf.

The selected 128 full root selectors and optional least-significant-bit subdivisions use the same interval contractions and widest-coordinate selection as the parent. The added logic **only rejects boxes**; it neither contracts variables nor changes the canonical split. Results on selected child cells can therefore be combined under the previous macro coverage rules. An all-region conclusion still requires every outstanding child to have a completed zero-live certificate.
