# Exact one-density reduction and finite-window constraints for any relative pair

**Classical fractional reduction, not a solution or a construction of connected pieces.** Let \(S,T\) be bounded planar hosts, and normalize any one of the original three moves to the identity by an isometry of the target frame. Write the other two as \(g,h\). This note treats \(h\) as the singled-out label. Let \(u:\mathbb R^2\to[0,1]\) be a Borel proposed density for its source allocation, supported on \(S\cap h^{-1}T\), and put
\[
 a=1_S-u,\quad b=1_T-u\circ h^{-1},\quad d=a-b .
\]
All functions are extended by zero off the respective hosts. A supported fractional allocation with this \(u\) exists **if and only if** the following two-sided finite-window conditions hold for planar-a.e. \(x\), for every \(n\ge1\):
\[
             -a(x)\ \le\ \sum_{j=1}^n d(g^j x)\ \le\ a(g^n x).       \tag{1}
\]
The conclusion holds for arbitrary relative translations, rotations, reflections, and glides, including rational order and identity. It is an existential reduction to a single unknown \(u\); no \(u\) is claimed for distinct hosts. It also gives exact formulas for the smallest and largest possible density of \(g\) after \(u\) has been fixed.

## 1. Necessity and an explicit measurable converse

Write \(z(x)\) for the source density of the \(g\)-label. The identity label must have density \(a-z\). Its desired target marginal equation is exactly
\[
             z(x)-z(g^{-1}x)=d(x),\qquad 0\le z(x)\le a(x).           \tag{2}
\]
Necessity of (1) follows by telescoping (2). For the converse choose an invariant conull Borel domain by removing all translates of the countably many null failures of (1). For \(n\in\mathbb Z\) define \(C_0=0\), \(C_n(x)=\sum_{j=1}^n d(g^j x)\) for \(n>0\) and \(C_{-n}(x)=-\sum_{j=-n+1}^0 d(g^j x)\) for \(n>0\). A candidate value of \(z(x)\) must lie in every interval
\[
       J_n(x)=[-C_n(x),\,a(g^n x)-C_n(x)] .
\]
Condition (1) on every shifted point says precisely that each two such intervals intersect: for \(m<n\), the difference \(C_n-C_m\) is bounded below by \(-a(g^m x)\) and above by \(a(g^n x)\). Pairwise intersection and the compact interval \(J_0(x)\) imply common intersection (finite interval Helly, then compactness). Its endpoints are the Borel functions
\[
              L(x)=\sup_{n\in\mathbb Z}-C_n(x),\qquad
              U(x)=\inf_{n\in\mathbb Z}\{a(g^n x)-C_n(x)\}.
\]
In particular \(0\le L\le U\le a\). For both endpoints \(Z=L,U\) the cocycle identity gives \(Z(gx)=Z(x)+d(gx)\) by reindexing all integers. Thus either endpoint choice solves (2) measurably, with no Borel orbit representative, no ergodic selection, and no topology hypotheses. Conversely any solution satisfies \(L\le z\le U\) on an invariant conull domain. Intermediate Borel choices also have to obey (2); an arbitrary pointwise choice need not.

The supported forms follow automatically: \(a-z\) and \(z\) are nonnegative, sum to \(a\), and \(a(x)-z(x)+z(g^{-1}x)=b(x)\). If \(x\) is outside the target, both nonnegative terms on its left vanish. Thus the first density is carried only where the identity is legal, and the second only where \(g\) has a legal image. Reintroduce \(u\) to obtain the stated exact marginal allocation. On any invariant set where \(a,b\) are integer-valued, both endpoint choices are integral. On a \(g\)-orbit meeting a point with \(a=0\), (2) pins the value at that point, so any solution on that orbit is unique. The statements here concern representatives on the conull family of orbits, not pointwise allocation at an arbitrary exceptional orbit.

As a direct use of the inputs, each finite (1) is a linear inequality in samples of \(u\), since
\[
 d(g^j x)=1_S(g^j x)-1_T(g^j x)-u(g^j x)+u(h^{-1}g^j x).
\]
On a window where a sampled point is outside the support of \(u\), the corresponding term is exactly zero. With finite polygonal data any asserted window inequality obtained by replacing remaining samples by 0, 1, or linear capacity constraints can be checked on the corresponding finite real-algebraic partition. The exact converse still involves all windows and one measurable \(u\); it does not justify dropping the consistency of repeated samples or solving three omitted-label cases separately.

## 2. Translation fibers: exact prefix constraints, stronger than row totals

When two motions have the same linear part and different translations, separately align the two host frames so they become
\[
 (x,y)\mapsto(x+a_0,y-b_0),\qquad (x,y)\mapsto(x-a_0,y-b_0),
 \qquad a_0>0 .
\]
For \(\theta\in[0,2a_0)\) at height \(y\), write \(s_k=(\theta+2k a_0,y)\) and \(t_k=(\theta+(2k+1)a_0,y-b_0)\). The two horizontal labels go \(s_k\to t_k,t_{k-1}\). Remove the proposed third allocation and denote the residual densities at these two sequences by \(a_k,b_k\). They are finitely supported in \(k\), uniformly in each fixed bounded pose, because the hosts are bounded. If \(W_k\) is the weight using the second horizontal shift from \(s_k\), the remaining weight is \(a_k-W_k\). The exact necessary and sufficient equations are
\[
 W_k=\sum_{j<k}(b_j-a_j),\qquad
 0\le W_k\le a_k\quad(k\in\mathbb Z),\qquad
 \sum_j a_j=\sum_j b_j.                                             \tag{3}
\]
The last condition is already forced by the inequalities for all \(k\) outside the support. Indeed the two densities entering \(t_k\) give \(a_k-W_k+W_{k+1}=b_k\), and the bounded support fixes the left initial value \(W_{-\infty}=0\). Conversely (3) solves this recurrence with nonnegative densities. Plain row count or total area checks retain only the final equality, losing the intermediate inequalities.

Here is an exact integrated lower bound from the total equality, even when the third motion is geometrically eligible everywhere. Put \(n_S(y,\theta)=\sum_k1_S(s_k)\) and \(n_T(y,\theta)=\sum_k1_T(t_k)\). Removal of the third label gives
\[
 \sum_k u(s_k)-\sum_k u(h^{-1}t_k)=n_S(y,\theta)-n_T(y,\theta).
\]
Thus for any Borel height set \(I\),
\[
 \int_{S\cap\{y\in I\}} u \ \ge\
       \int_I\!\int_0^{2a_0}(n_S(y,\theta)-n_T(y,\theta))_+\,d\theta\,dy .
                                                                         \tag{4}
\]
A target-side analog takes the negative part and uses height \(y-b_0\). This is a **phase-sensitive** lower bound: the nonnegative part is taken before integrating in phase. Ordinary projected width replaces it by the much weaker absolute mean imbalance. One can similarly impose (3) after retaining an entire prefix and use its signed imbalance to pin a label or require third-label mass in a prefix with geometric slack.

## 3. Relation to previous necessary tests

The [rotation-pivot radial Hall test](../round-29/rotation_pivot_outer_annulus.md) averages finite rotation windows and drops endpoint constraints; (1) retains both exact endpoint signs and is sufficient for the pair once the third allocation is fixed. The [phase obstruction](phase_quantized_caps.md) uses (4) or the exact class counts to exclude a near-disk dense family. The [all-depth Hall theorem](../round-30/quantitative_hall.md) works for any triple without a proposed \(u\); this note instead makes all allocation consistency reside in one unknown and eliminates the other two explicitly. It does not claim the elimination creates open pieces, or that one can infer closed owner incidence from a fractional density.
