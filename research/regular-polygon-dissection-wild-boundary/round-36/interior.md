# Four components are necessary for an equilateral triangle and a regular hexagon

**Theorem.** Let a finite family of compact sets cover a closed equilateral triangle, and let their individual isometric images cover a closed regular hexagon of the same area. Require pairwise disjoint ambient interiors in each placement. The sum of the numbers of connected components of the original interiors is at least four. Each isometry may independently reverse orientation.

In fact three motions cannot even support a fractional allocation of the two areas. The proof is an ordinary mathematical argument including two exhaustive integer computations. The statements concern this pair of side counts. They have not been checked by Lean.

## 1. The shorter dependency chain

Use [the tip and wing reduction, §§1–3](hexagon.md) and [its finite tests, §5](hexagon.md#5-finite-tests). **Section 4 of that note is unnecessary here.** In particular the proof below needs no regularity theorem for wild seams and no assertion about where a triple contact occurs.

After [component regularization](../ROUND-01.md), a counterexample would give a cover with at most three labels. More directly take the closures of the finitely many interior components, retaining their motions. Their union covers both hosts by density off the finitely many original boundaries. The interior of each such closure is the original component, since any further interior point would be in the same connected component of the original interior. Thus the new interiors remain disjoint. Empty interiors in the original cover pose no problem.

The geometric masks must cover both hosts. For the fractional assertion write the allocation as three nonnegative densities on the triangle summing to one there and extended by zero, each vanishing outside its source mask. Their images sum to one on the hexagon, with the identities required almost everywhere. A point missing all three closed masks would imply a miss on positive area. Also every strict local obstruction in §5 of the preceding note applies to such densities. For the recursive rule one may choose a generic point of an open root disk avoiding all preimages of the null exceptional sets along the finitely many words in use. At each legal interior site the sum is one. If all alternative returns have density zero, the remaining return has density one and the opposite endpoint on that edge has the same label density one. This forces all competing densities there to zero. Induction proves precisely the exclusion used in the computation. For a compact cover the corresponding generic-point argument uses finitely many closed nowhere dense frontiers instead. No transfer from a positive-area physical boundary to a density is required.

With $H$ the unit-circumradius hexagon, the source side length is $L=\sqrt6$ and its altitude exceeds two. The three source vertices must therefore have distinct labels. The geometric masks in $H$ are the three cones of §§1–2 clipped to $H$. Two or more aligned apexes are ruled out by the double calculation. With at most one alignment the rim count assigns three adjacent pairs, and the tangent calculation rules out every tangency, including the remaining aligned case. The count uses the **forward** arcs. Isolated apexes on the rim cannot supply a missing one-sided rim interval. Hence all remaining cases, including any isolated landings, satisfy (1)–(3) of that note in the ordinary mode. It suffices to check the following closed nine-dimensional box and its sign choices:
\[
 -1\le v_i\le1,\qquad 0\le p_i,q_i\le1,\qquad
 v_i=\sqrt3\tan(t_i/2).
\]
Here $v_i$ denotes the scalar parameter, and we write $V_i=R E_i$ for the source tip, called $v_i$ in the preceding note. Use (2) of that note even at the endpoints of this enlarged box. A physical tangency was already considered separately with its correct tangent-leg lengths.

The [new verifier](check_interior.cpp) proves that every such box is exhausted by necessary inequalities and strict geometric obstructions. The two savings that make the calculation feasible are simultaneous linear bounds on all rim reaches and testing motion errors only along the particular support normal used to prove a miss. The remainder of the proof gives their derivation.

## 2. Removal of provably infeasible parts of a box

For one label write $U=\exp(\mathrm i t)$, $h=\cos t$, $j=\sin t$, $K=ah+j/2$, $M=ah-j/2$ and $k=-aj+h/2$, $m=-aj-h/2$. The last two are the angle derivatives of the preceding two. Differentiate (2) at the model center. With $Y=UB$ one obtains
\[
 B_p=-K+\mathrm i K/(2a),\quad B_q=-M-\mathrm i M/(2a),
 \quad B_t=-pk-qm+\mathrm i(pk-qm-2h)/(2a),\quad
 Y_t=\mathrm iY+UB_t.
\]
The derivatives of $(\ell_+,\ell_-)$ with respect to $t,p,q$ respectively are
\[
 ((k+ph+qm)/a,(m-qh+pk)/a),\quad
 (j/a,K/a),\quad (M/a,-j/a).
\]
Multiply the angle derivative by $4a/(3+v^2)$ for differentiation in $v$. Write $r_v,r_p,r_q$ for the radii with respect to the chosen centers. For six outward unit normals $n$ at angles spaced by $60^\circ$ from zero, form affine Taylor **upper** bounds on $a-n\cdot Y$ and similarly on the two lengths. The respective additions to the constant terms, before rounding allowances, are
\[
          14r_v^2+3r_v(r_p+r_q),\qquad
           4r_v^2+2r_v(r_p+r_q).
\]
Indeed $|t'|\le 2/\sqrt3$, $|t''|\le\sqrt3/4$, and $|B|,|B_t|,|B_{tt}|\le 2\sqrt3<4$. Hence $|Y_t|\le8,\ |Y_{tt}|\le16$ and $|Y_{vv}|\le16(4/3)+8\sqrt3/4<28$. Either mixed derivative with $v$ is bounded by $(2/\sqrt3)(2\cdot2/\sqrt3)<3$. Both pure angular derivatives of a reach are bounded by $3/a$ and its mixed derivatives with $v$ by $(2/\sqrt3)/a$. The other second derivatives vanish. These bounds work throughout the full box.

The routine "reduce_box" uses four passes. For an affine upper bound with maximum $b$ over the current subbox, a necessary lower threshold $c$ permits discarding the entire subbox if $b<c$. Otherwise a coordinate of nonzero coefficient $d$ may move at most $(b-c)/|d|$ from its maximizing endpoint. Apply this rule to the six apex supports with threshold zero and to each pair of incident reaches on a source side. In the latter case let $x,y$ be the two affine maxima. The required sum gives slack $\min(2,x)+\min(2,y)-L$. When it is nonnegative the first reach can lose at most this slack plus $\max(0,x-2)$ from $x$, and analogously for $y$. This is exactly the same rule with threshold $L-\min(2,y)$ for the first reach. The wing constraints $p_i+q_{i+1}\ge1$ are enforced directly. Bounds derived before a contraction still apply after it. No fixed-point convergence is needed.

Simultaneous cyclic relabeling by actual polygon rotations reduces the signs to $s$ leading minus signs, $0\le s\le3$. When all signs agree one can also arrange $v_0\le v_1,v_2$ by such relabeling. No independent reflection symmetry of individual assembled pieces is used.

## 3. Error along a chosen direction

Fix a label with sign $\sigma$, let $F$ be its forward map and $G$ its inverse, and write $U_*=E_i U$. By (3) of the preceding note
\[
 F(z)=U_*\big(B-C_\sigma(\overline E_i(z-V_i))\big),\qquad
 G(w)=V_i+E_i C_\sigma(B-\overline U_* w).
\]
Put $\delta\ge1.16 r_v$ as in the first computation and let $P=r_p B_p,\ Q=r_q B_q,\ T=\delta B_t$. Define
\[
 b_F=10\delta^2+3\delta(r_p+r_q),\qquad
 b_G=3\delta^2+2\delta(r_p+r_q).
\]
One may bound the norm of the change in $B$ by
\[
 B_*=\max(|P+Q|,|P-Q|)+|T|+b_G.
\]
For either map the code uses the uniform bound $e=\delta+B_*$, rounding the norms upwards as in the first verifier. For the inverse use the true input in $H$. For the forward comparison one of the two outputs must lie in $H$ as in §5 of the first note. For example, in testing a miss by contradiction the true output can be assumed legal. Previous input errors propagate at unit rate.

For greater precision, define $D_F(n,z)$ for a unit test normal $n$ as the sum of the absolute scalar projections onto $n$ of
\[
 U_*P,\quad U_*Q,\quad U_*T+\mathrm i\delta F(z)
\]
plus $b_F$. All displayed maps here are at the model center. Similarly $D_G(n,w)$ uses
\[
 E_i C_\sigma(P),\quad E_i C_\sigma(Q),\quad
 E_i C_\sigma(T+\mathrm i\delta\overline U_*w)
\]
plus $b_G$. These bound the change in projection at the **fixed** input. The three vectors are the first derivatives multiplied by the coordinate radii, now using $t$ directly. For a fixed input in $S$ the forward second angular derivative has norm at most $16+L<20$, and the mixed derivatives with $p,q$ at most $4/\sqrt3<3$. For inverse input in $H$ the corresponding bounds are $4+1<6$ and $2/\sqrt3<2$. This proves the two remainder estimates.

Let the first map be $A$, the second $C$, their nominal intermediate point $x=A(z)$, and the linear part of the second map $J$. For the projection of $C(A(z))$ onto $n$, use
\[
             D_A(J^\top n,z)+D_C(n,x)+\delta_C e_A.            \tag{4}
\]
Expand the difference at $x$ and use that the change in $J$ has operator norm at most $\delta_C$. The extra product bounds exactly the error from using the nominal transpose on the first change. This test is only used with an interior nominal intermediate point. The first true image must itself pass the interior test before a compulsory return is used. The simpler scalar test $e_A+e_C$ is also available. The chosen normal in "worst" need not actually be extremal since its own inequality is checked. For a positive interior assertion all normals are tested unless the scalar bound suffices.

## 4. Fixed-point arithmetic audit

All tests are on the integer grid of scale $D=10^7$ from the [first computation](hexagon.md#intervals-and-errors). The following error counts use units of $1/D$ except where a formula is explicitly in real coordinates. The integer input of a probe itself defines the tested point. The truncation used in generating it does not have to approximate any prescribed witness.

* For the affine contraction use the same estimates on $U,K,M,B,Y$ and the center reaches as before. More explicitly each coordinate of $U$ costs at most 6, hence $K,M,k,m$ cost below 16 and $4a/(3+v^2)$ below 6. The two components of $B_t$ cost below 40 and 50 respectively by substitution, and each of $B_p,B_q$ costs less than 30 in norm. In $Y_t$ allow 200 for $Y$, 110 for $UB_t$ and another 70 before multiplying by $dt/dv$, for a final error below 550 including the normal projection. Either wing coefficient costs below 100. Thus on a full original box, where $r_v\le1,\ r_p+r_q\le1$, the 2500-unit additions in "Bounds" cover center and slope errors together, as well as truncation of the remainder. The same bounds suffice for the reach linears, whose angular coefficients cost below 200. The scaled $L$ used in the side sum rounds **down**. The maximum of a stored linear function is rounded up by adding two units after the signed integer division. When cutting a range by a linear slack, division is rounded outwards by one more unit, so continuous non-grid parameters are covered.
* In "build" the errors of the two radius-scaled wing derivatives cost below 35 each, and the radius-scaled angular derivative of $B$ below 100. Here the stored $\delta$ itself defines the radius used for the upper bound, with the two-unit angular allowance. The bound $e$ uses the upper norm estimate from the first calculation and 300 extra units. The two norms of rounded vectors can lose at most $1.42(70+100)<250$ in total. The two remainders are rounded upwards. All actual probe tests take place with $e\le 1/3$ for each motion, so $\delta\le 1/3$ as well.
* For a model evaluation at a fixed host input allow 500 for the output, using an apex error below 250, a multiplier error below 30 and operands of norm below 6. The first nominal point for a return test is inside its host. A two-step model evaluation costs below 1100. In the directional error formula for either map allow 80 each for the rotated wing vectors and 150 for the rotated $T$. The term depending on the nominal point uses either a rotated input of norm at most 1 or a forward result of norm below 4 at the intermediate host input. Allow 500 there, including the effect of the nominal evaluation error times $\delta$. The transferred unit normal costs below 40. The three scaled vectors before projection have sum of norms below 6, so this normal change and all scalar product truncations cost below 300. Thus 1200 units suffice per projected error, and the 5000-unit pad covers both, the nominal composition, the extra product division and comparison against the chosen support. Scalar membership and recursive tests use the same pad. The recursive step accumulates a pad at every level. The scalar sum test for two maps includes just one, sufficient for its two nominal evaluations.
* In particular all these estimates apply to the **model**, without assuming its apex is legal. When a box contains a candidate, a model apex differs from a true one by at most $e$ before rounding, by the bound on $B$ and the unit bound on the true apex. Even an infeasible box has $|B|\le4$ in its model. In a probe a further evaluation is only made from the initial root, from a nominal interior point, or from a one-step image of such a point. Thus relative operands are below 15 even without assuming existence. In the contraction the angular and position derivatives used for coefficients have norm below 12, the Taylor additions below 18 and the affine maxima below 60 in absolute value. Every multiplication and scaled sum fits in signed 64-bit integers, with even $4(60D)^2<2^{63}$. The node counts below also fit.

## 5. Exhaustion and reproduction

Use both [the preceding verifier and output](check_hexagon.txt) as instructed in [§5](hexagon.md#reproduction), and this second run. The four sign classes are split into $2,3,2,1$ processes respectively. Each process enumerates **the same** upper tree in its class down to depth 18, in lower-child-first order. It takes successive depth-18 roots with its own residue modulo the number of parts. Probe tests begin only at depth 23, so the optional reordering of probes on a successful deletion cannot affect this assignment. A missing probe, two compulsory labels or a finite recursive contradiction deletes a box. An unsuccessful probe search gives no permission to delete a box. The stop limits 70 and two units return a failure if reached on any unresolved box.

~~~sh
g++ -std=c++17 -O3 check_interior.cpp -o inside
for pair in 00 01 10 11 12 20 21 30; do
    ./inside "${pair%?}" "${pair#?}" || exit 1
done
~~~

The [recorded rows](check_interior.txt) list the sign class, part number, depth-18 roots visited and taken, visited nodes including the repeated upper tree, infeasible boxes, missed probes, compulsory-label deletions, unresolved boxes, and maximum depth. If $V$ and $O$ are the visited and taken root counts, then the node count plus one equals twice the sum of all four leaf counts plus $V-O$. The visited counts agree within a class and the taken counts sum to the common count. Across the eight processes there were 159,267,700 node visits. Maximum depth was 54. Every unresolved count is zero. With the preceding two boundary calculations this proves the theorem.
