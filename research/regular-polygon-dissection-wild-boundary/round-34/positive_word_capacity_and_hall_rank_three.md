# Positive-word routing is equivalent to exact three-motion fractional Hall

**Purpose.** When compressing a known dissection or a transfer on a dense translation module to three *original* isometries, legal positive words alone are not enough: the words must share a single unit of capacity at each transit site. Here is a necessary **and sufficient** routing criterion, a quantitative all-depth hierarchy with finite linear programs at each fixed depth, and an exact regular square/dodecagon example showing why one- and two-point geometric Hall cannot replace deeper tests. The example is *infeasible*, not an accepted pose. The equivalence concerns fractional area, not three connected compact interiors. Reflections and arbitrary relative angular orders are allowed.

## 1. Remove circulation: every viable configuration has finite positive-word paths

Normalize one of the allowed maps to the identity, moving the target by its inverse; call the other maps \(g,h\). Write
\[
 A=S\setminus T,\qquad B=T\setminus S,\qquad D=S\cap T,\qquad H=|S|=|T|.
\]
These masks are in one physical plane, but source and target marginals are always distinct. Ignore polygon boundaries of area zero **only in this fractional analysis of the true polygon masks**; nothing is assumed about a compact-piece frontier.

Suppose \(p_0,p_g,p_h\) are nonnegative densities with the two required indicator marginals. Put \(q=p_g+p_h=1_S-p_0\). In particular \(q=1\) on \(A\); incoming nonidentity mass has density \(1_T-p_0\), equal to \(q\) on \(D\) and 1 on \(B\). Define the substochastic kernel
\[
 K(x,\cdot)=\tfrac{p_g(x)}{q(x)}\delta_{gx}
                 +\tfrac{p_h(x)}{q(x)}\delta_{hx}
\]
where \(q>0\), and zero elsewhere. Keep track of labels even in the event that their coordinates coincide. Start \(\eta_0=1_A\,dx\) and iterate \(\eta_{j+1}=(\eta_j K)|_D\), dropping arrivals in \(B\). The identity
\(\eta_0+((q\,dx)K)|_D=q\,dx\) yields by induction
\[
                  \sum_{j=0}^{N}\eta_j\le q\,dx .
\]
Consequently \(\sum_j\|\eta_j\|\le\int q=H-m_0\), where \(m_0=\int p_0\). In particular \(\|\eta_j\|\to0\), so the entire initial source mass terminates in \(B\) in finite time, a.e. The sum of its arrival measures on \(B\) is bounded by \(((q\,dx)K)|_B=1_B\,dx\); its mass is \(|A|=|B|\), so it is **exactly** \(1_B\,dx\). One does not infer termination merely from the fact that an ambient group is dense.

Explicitly assign each nonempty finite word \(w=(k_1,\ldots,k_l)\in\{g,h\}^l\) its density \(\alpha_w\) on \(A\) of paths with precisely those labels that stop at time \(l\). This is the product of the step probabilities at its prefixes with the following legal masks. Write \(b_{w,0}=1,\ b_{w,j}=k_j\cdots k_1\). A positive packet starts in \(A\), has \(b_{w,j}x\in D\) for \(0<j<l\), and ends at \(b_{w,l}x\in B\). With \((b)_*a=a\circ b^{-1}\),
\[
 \sum_w\alpha_w=1_A,\quad
 \sum_w(b_{w,l})_*\alpha_w=1_B,\quad
 O:=\sum_w\sum_{0\le j<l}(b_{w,j})_*\alpha_w\ \le q\le1_S.              \tag{1}
\]
All sums are nonnegative. The last expression counts **each physical visit**, including endpoints of individual generators before the full word ends. The integral mean-length budget is
\[
                 \sum_w |w|\int\alpha_w=\int O\le H-m_0.                 \tag{2}
\]
There is no need to choose a representative of each orbit. Borel or Lebesgue-a.e. representatives of the starting allocation give the corresponding representatives of the packets; countably many preimages of a null exceptional set are null.

**Exact converse.** If countably many measurable finite positive-word packets on the stated legal masks have the two equalities in (1) and \(O\le1_S\), assign to \(g,h\) the total prefix density that uses that letter next. On \(D\), every internal arrival is a later departure; on \(A,B\) the start/end masses are the indicated indicator densities. Fill the unused capacity \(1_D-O|_D\) by the identity. This gives both full marginals on the three *original graphs*. Different word-prefix locations are not free independent copies of capacity. In particular any positive circulation missed by the construction from \(p\) can be removed, increasing the identity mass; an identity-mass maximizer cannot have such positive residual occupation.

For example let \(d^+(x)\) be the minimum length of a legal word to \(B\) from \(x\in A\), and \(d^-(y)\) the analogous reverse word in the inverse maps from \(B\) to \(A\), through \(D\). Allow infinity. Then
\[
             \max\{\int_A d^+,\ \int_B d^-\}\le H-m_0.                  \tag{3}
\]
Reversing the *same* packets justifies the second bound. Apply this in all three choices of identity, with \(A_i,B_i,d_i^\pm\) in their corresponding charts. Since the three source masses sum to \(H\), a necessary pooled test is
\[
       \sum_{i=0}^2\max\{\int_{A_i}d_i^+,\ \int_{B_i}d_i^-\}\le 2H.
\]
Replacing each distance by its truncation gives a finite Boolean-polygon area test; reachable sets are found by finite unions and inverse images, restricting every internal step to the true intersection \(D_i\). This is a shortest-word lower bound, **not sufficient** on its own.

## 2. An equivalent quantitative finite-length hierarchy

For \(L\ge1\), let \(M_L\) be the supremum of the total starting mass of any nonnegative packets on the finite list of legal words of lengths \(1,\ldots,L\). Require the source/start, target/end and total prefix capacities to be **at most** their corresponding indicator densities; the prefix constraint already includes the starts. Equivalently \(O\le1_S\) and \(E:=\sum_w(b_{w,|w|})_*\alpha_w\le1_B\) on these legal masks. We do not require these partial flows to cover \(A,B\).

The following statements are equivalent:
\[
\begin{array}{ll}
 \text{(a)} &\text{Full fractional allocation on the three original graphs};\\
 \text{(b)} &\text{for every }L\ge1,\quad M_L\ge |A|-H/(L+1);\\
 \text{(c)} &\lim_{L\to\infty} M_L=|A|.
\end{array}
\]
Indeed (1)–(2) show that removing all words longer than \(L\) loses at most \((H-m_0)/(L+1)\) units of starting mass. This proves (a)⇒(b); (b)⇒(c) follows as \(M_L\le |A|\). For (c)⇒(a), use partial packets approaching \(|A|\), assign their steps to \(g,h\), and fill the unoccupied part of \(D\) by identity. The resulting suballocations have indicator marginal 1 throughout \(D\) on both sides, and are deficient only on the unmatched portions of \(A,B\), with deficits tending to zero in total mass. Extract simultaneous weak limits of the three finite positive source measures. Their pushforwards converge weakly by continuity of the isometries. The full indicator marginals thus hold, and individual limiting measures are dominated by area. This proves (a). If \(|A|=0\) the identity suffices trivially.

This does **not** assume that some finite maximum path length suffices in every viable configuration. It supplies either a successful exact finite route, a convergent family of nearly full positive routes, or a mathematically complete search for a finite certificate of *infeasibility*. The length threshold in (b) is independent of the pose.

## 3. At fixed depth \(M_L\) has convergent lower **and** upper finite linear programs

For polygonal masks each word's start domain \(P_w\) is a finite Boolean combination of moved polygons. Boundaries are contained in finitely many segments/lines and hence are planar null; weak limits dominated by area charge none of them. Fix this finite word list and a nested dyadic mesh on a bounding box containing all true sites.

**Lower program.** For each word allow its start density to be a nonnegative constant on each nonnull source-mesh cell intersected with \(P_w\). Form the common overlay of all their prefix images in \(S\) and of their end images in \(B\). On every positive-area overlay atom impose total load \(\le1\), counting repetitions. Maximize the sum of density times the area of the corresponding start region. This is an ordinary finite LP and gives feasible actual packets a.e. Its value increases under refinement.

To see the lower programs converge *up* to \(M_L\), start with any feasible packets. Approximate the finite list in \(L^1\) by nonnegative polygon-simple functions of values in \([0,1]\), masked to their own \(P_w\). One can take dyadic step approximations before masking. If the sum of the \(L^1\) errors is \(\delta\), the new prefix and end loads \(O',E'\) have \(L^1\) errors at most \(L\delta,\delta\). The polygonal bad sets \(\{O'>1+\epsilon\}\), \(\{E'>1+\epsilon\}\) have areas at most \(L\delta/\epsilon,\delta/\epsilon\). Erase every entire path packet whose relevant prefix, respectively endpoint, hits its corresponding bad set. The lost total starting mass is no larger than the integrals of \(O'\) and \(E'\) over those bad sets: each erased bit was counted at least once. These integrals together are at most \((L+1)\delta(1+1/\epsilon)\), using the old loads \(\le1\). Divide the remaining weights by \(1+\epsilon\): outside the bad sets the old approximate load was no more than this, and on the bad sets no packet remains. The resulting legal polygons and simple weights achieve arbitrarily close mass, choosing \(\epsilon\) small and then \(\delta\) sufficiently small. The extra bad-set preimage cuts need not be dyadic lines. Approximate each remaining constant region from **inside** by a finite union of sufficiently fine dyadic cells, sacrificing arbitrarily little mass, since there are just finitely many polygonal boundaries. Lowering these densities preserves every capacity. This establishes convergence for the stated restricted lower LP, not just density of unconstrained simple functions.

**Upper program.** For each \(w\) record the tuple of mesh-cell indices visited at all its prefixes and endpoint. Include a variable for each such tuple with a nonnull geometric start atom in \(P_w\); existence and volume of this atom are finite polygon operations. Give each tuple nonnegative mass. For each source cell impose total prefix mass \(\le\) its area in \(S\), with multiplicity; for each end cell impose total endpoint mass \(\le\) its area in \(B\). Maximize total mass. Every packet induces feasible tuple masses, so this is an upper bound, decreasing under refinement of nested half-open cells. The program uses only *compatible tuples* from genuine words, not arbitrary pairs of marginal cells.

For convergence, lift an optimal tuple mass to any measure of that mass supported on its start atom, for instance normalized area there. Finite sums give measures \(\nu_w^{(j)}\) on one compact box, of bounded total mass. Simultaneously extract weak limits as mesh diameter tends to zero. For a nonnegative continuous test \(\varphi\), the cell capacities and uniform continuity bound the total prefix integral by \(\int_S\varphi+|S|\omega_\varphi(\operatorname{diam cell})\), where \(\omega_\varphi\) is its modulus of continuity; likewise for ends in \(B\). Each prefix map is continuous. Hence the limiting prefix and end measures satisfy the true unit inequalities. In particular the prefix at time zero bounds each \(\nu_w\) by area, so it charges no boundary of \(P_w\). Its support condition thus holds up to null sets. Their limiting mass is feasible and at least the decreasing upper-limit value. This proves convergence.

For algebraic pose and polygon data, atom and area tests use real-algebraic comparisons, and both LPs are finite over algebraic coefficients. Thus they compute \(M_L\) on both sides to arbitrary error; no universal mesh complexity rate is asserted. In particular if the pose is infeasible then \(M_L<|A|-H/(L+1)\) for some finite \(L\), and some **finite upper LP** certifies the strict gap. Dovetailing depths and meshes avoids assuming one knows which \(L\) to pick. A finite calculation with no gap does not by itself certify full feasibility. The criterion also explains why positive generation of an ambient group, even with an independently known polygonal dissection into long group words, does not in itself compress to three moves.

## 4. A true square/dodecagon pose: global two-point tests pass, a three-point test does not

Let \(S=[-\sqrt3/2,\sqrt3/2]^2\), and let \(T\) be the regular dodecagon with vertices \((\cos(k\pi/6),\sin(k\pi/6))\); both areas equal 3. Use
\[
 b=367/1000,\quad c=11/50,\quad d=33/200+\sqrt3/10^7,\qquad
 f_0(x,y)=(x-b,y),\quad f_1(x,y)=(d-y,x+c),\quad f_2(x,y)=(x+c,-y-d).
\]
This is a finite-angular **mixed**, full-plane-dense proposal with two honest regular hosts. To check the group, normalize by \(f_0^{-1}\); after taking the origin at the quarter-turn center, the normalized generators are \(g(z)=iz,\ h(z)=\bar z+t\), where \(t=r-i(r+2d),\ r=b+c\). Indeed before moving the origin the quarter-turn offset is \(b+d+ic\), so its center is \((b+d+ic)/(1-i)\). The translations \(h^2\) and \((hg)^2\) have vectors \(2r\) and \(2(r+d)(1-i)\), respectively. Adding the latter to its quarter-turn gives \(4(r+d)\) on the real axis; \(d/r\) is irrational. Their additive closure is the real line, and quarter-turn conjugation also supplies the imaginary line.

Both hosts are fully solid-covered. Moreover, outside the countable orbit saturation of finitely many polygon-side lines, **every one- and two-point Hall inequality holds in both tags**. Details and the exact executable check: [square_dodecagon_three_to_two.py, fixed source](https://github.com/tara-sooo/math/blob/b92fae549c7bc13a79b359d0f61733fd6a23a517/research/regular-polygon-dissection-wild-boundary/round-34/square_dodecagon_three_to_two.py). For one tag \(P\), subtract the three inverse candidate masks from \(P\) by successive convex halfplane clipping: there is no positive-area uncovered cell. Since the masks are closed and \(P\) is regular closed, there is **no uncovered point**. For each label \(i\), subtract the other two masks to obtain finite convex cells covering its one-choice region modulo their boundary lines. Move those cells by their unique labels; cells from distinct labels have no positive-area intersection. This is precisely absence of a generic two-source/one-target collision; two distinct sources using the same label cannot collide under an isometry. Repeat in the other tag. Clipping and sign comparisons are in \(\mathbb Q(\sqrt3)\), discarding degenerate zero-area cells and **skipping zero-length edges**. Executed outputs: source one-choice cell counts \(10,5,5\), all 125 cross-label cell-pair intersections null; reverse counts \(2,2,2\), all 12 intersections null. Isolated boundary coincidences are not asserted absent.

Nevertheless let \(x=(161/500,83/125)\), \(y_0=f_0x,\ y_1=f_1x\); take the three source centers \(x,\ f_2^{-1}y_0,\ f_2^{-1}y_1\). Their closed discs of radius \(1/1000\) are disjoint and inside \(S\). Throughout those three discs the eligible labels are exactly \(\{0,1\},\{2\},\{2\}\), respectively. Their collective image in \(T\) therefore lies in the two discs of the same radius about \(y_0,y_1\), which are disjoint and inside \(T\). The cited program verifies all strict signed-side disc clearances by squaring only after the sign is known. This is a positive-area \(3\)-to-\(2\) obstruction, not an inference from a null orbit or numerical sampling. The example passes the previous level without being a candidate for full Hall. It is independent of whether one uses the path hierarchy of §2 or detects the failure directly on the bipartite graph.

No different pair of regular polygons is claimed here to have a three-motion full fractional matching, and no conclusion about a three-connected-interior compact dissection is obtained from the word hierarchy.
