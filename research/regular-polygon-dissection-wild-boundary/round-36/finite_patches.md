# A finite geometric criterion for a compact counterexample

Fix regular polygons $S,T$ in algebraic coordinates, centered and contained in the radius-two disk after a common rescaling. There is a compact dissection with total interior component count at most three if and only if for some $k\in\{1,2,3\}$
\[
  \exists\ (N_s)_{s\ge1}\text{ strictly increasing positive integers}\quad
  \forall h\ge1\quad
               \operatorname{Fit}_{S,T,k}(N_1,\ldots,N_h).
\]
Each test on the right is a **finite** decision using polygonal sets. There is no real-valued motion parameter to guess exactly. It suffices to require density on one side and a one-site residual cover on the other. In particular the finite certificates require neither area convergence of the patches nor a density estimate on the target.

This gives a counterexample construction criterion and separates its compactness requirement from fractional Hall feasibility. The controlling sequence may grow arbitrarily rapidly. No uniform choice has been proved. The integer tree need not be finitely branching until the sequence is fixed.

## Finite test

Write $\epsilon_s=2^{-N_s}$, and use the sup norm for all clearances and expansions below. At height $h$ choose one list of $k$ isometries as follows. For their translations use the grid of spacing $\epsilon_h/256$ in $[-5,5]^2$. For their linear parts use multiplication by
\[
           \mathrm i^j(1-t^2+2\mathrm i t)/(1+t^2),
 \qquad 0\le j<4,\quad |t|\le1,\quad t\in(\epsilon_h/256)\mathbb Z,
\]
with or without complex conjugation. The four rational-coordinate charts cover the unit circle before discretization.

For each level $s\le h$ choose $k$ nonempty closed patches $P_i^s$ consisting of finite unions of closed dyadic squares of the grid of side $\epsilon_s$ in $[-2,2]^2$. Require the following.

1. For each label the chosen squares at a level are connected by side adjacency, and $P_i^s\subset P_i^{s+1}$ whenever both levels occur.
2. In both placements at level $s$ require clearance at least $\epsilon_s$ between distinct patches and from each patch to the complement of its host. Use the chosen motions $f_i$ for the entire height.
3. At each $s$, the union of the patches before motion is $2^{-s}$-dense in $S$.
4. At **height $h$ only**, define $R_h=S\setminus\bigcup_i\operatorname{int}P_i^h$ and require
\[
 T\ \subset\ \bigcup_i
 \big( f_i(P_i^h\cup R_h)+[-\epsilon_h,\epsilon_h]^2\big).
\]
Thus every label may still use the uncommitted residual set. No label may use the interior of another patch.

All choices are finite. The sets here admit finite descriptions by linear inequalities with algebraic coefficients, including strict inequalities. Clearance tests use open squares for the forbidden comparisons. For a cover test one may distribute finite Boolean operations and eliminate real coordinate variables by comparing every lower bound against every upper bound, retaining strictness if either endpoint is strict. This also handles membership in a sup norm expansion with an existential original point. Thus the finite test needs no oracle for the topology of a limiting boundary.

## Necessity

Use [component regularization](../ROUND-01.md) to obtain the nonempty connected open cores $U_i$ with closures covering both hosts. Their interiors are disjoint, and a closed core never meets another open interior. The union of the $U_i$ is dense in $S$. For each level select finitely many points of that union giving a strict $2^{-s}$-net by compactness. Include a point of each $U_i$ and include its preceding patch. In each $U_i$ connect the new points and one point of the preceding patch, if any, to a basepoint by finitely many polygonal paths, using connectedness and openness. Include the preceding patch itself in this compact connected set.

Take all sufficiently fine closed grid squares meeting this set. They lie inside $U_i$. They are side-connected. Indeed compact connectedness gives a connected intersection graph through common points of the set, and at a diagonal intersection through a grid vertex the intervening squares also meet the set. Refine enough for the two placements to have clearance at least $4\epsilon_s$. This is possible by compactness and separation of the finitely many original compact subsets inside their respective open cores. Make $N_s$ strictly increasing. The exact motions give the unexpanded cover in condition 4 since any original contributing point of a label avoids all other patch interiors.

Translations have norm at most four using one point of the corresponding core and its image. At height $h$ choose grid approximations to the exact motions. The circular chart has derivative of norm at most two, so on the disk of radius two the total error of an approximated motion is below $\epsilon_h/16$, even allowing a full grid step in each parameter. This preserves all the indicated clearances and the expanded cover. The sequence of resolutions was chosen before the height.

## Sufficiency

Fix one witnessing sequence. Take certificates of unbounded heights. There are only finitely many patch choices for each fixed level. By a diagonal subsequence make the patches at each finite level eventually constant and the motions converge to isometries, using compactness of the orthogonal group and the bounded translations. Denote the limits again by $f_i$. All the levelwise clearances persist.

Let $U_i=\bigcup_s\operatorname{int}P_i^s$ and $A_i=\overline{U_i}$. The interiors of the patches are connected by the side condition, open and nested, and each is dense in its patch. Thus $U_i$ is nonempty and connected and the $A_i$ cover $S$ by condition 3. Their open generating sets are disjoint in each placement. Taking closures preserves disjointness of **interiors** since in a common open disk two disjoint generating sets would both be open dense there. Also $\operatorname{int}A_i$ is connected since it contains the connected $U_i$ densely. The same facts hold under the individual motions.

For each fixed level $s$, $P_i^h\cup R_h\subset P_i^s\cup R_s$ by disjointness and nesting. The right-hand set is compact. Along the subsequence the last test therefore implies
\[
                  T\subset \bigcup_i f_i(P_i^s\cup R_s).
\]
For a fixed target point take one index occurring at arbitrarily large levels. Its preimage is in $A_i$ or in $R_\infty=S\setminus\bigcup_i U_i$. The latter is closed nowhere dense by source density. So $T\setminus\bigcup_i f_i A_i$ is relatively open and is contained in a finite union of nowhere dense sets. Any nonempty relatively open subset of a closed polygon contains an open disk, hence this difference is empty. This proves the required exact dissection even if $R_\infty$ has positive area.

## Consequence for searches

A surviving bounded search over motions or Hall tests does not supply the sequence in this theorem. It would be invalid to let a narrow connection visible at level 1 lose all its clearance when increasing the horizon. Conversely one need not solve a new connected allocation problem on each remainder. For a constructive solution it suffices to exhibit one family of successful finite tests with a common sequence of resolutions. Its finite choices may change with the horizon. For a lower bound using this criterion, failure at a single prescribed resolution schedule is insufficient.
