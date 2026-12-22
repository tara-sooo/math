# A rigid invariant detecting nondegenerate overlap in finite dendrite gluings

**Standalone lemma.** Compact planar dendrites need not be rectifiable: even one arc can have infinite length. Nevertheless two fixed compact dendrites, taken up to individual rigid motions, cannot form congruent unions in the following two ways within dendrites: in the first gluing their intersection is one point and in the second it is a nondegenerate continuum. The two input dendrites need not be congruent to each other. More generally a finite tree of one-point gluings cannot equal a union of the same list of rigid pieces constructed with at least one nondegenerate overlap along the way (and all intermediate unions dendrites). We prove this with bounded directional component counts for each positive scale, not by subtracting infinite lengths or postulating a measure on the original frontiers. The lemma is independent of the end-resonance results and is not a four-piece lower bound.

## 1. A finite directional rank

Let $D$ be a compact planar dendrite (a point is allowed). For $u\in S^1$, $a\in\mathbb R$ and $\epsilon>0$, put $f(x)=u\cdot x$ and
\[
 \rho^\epsilon_D(u,a)=
 \#\{\text{components of }D\cap\{f\le a+\epsilon\}\text{ that meet }\{f\le a\}\}.
\]
This is the degree-zero rank persistent across a positive height gap. Define
\[
 V_\epsilon(D)=\int_{S^1}\!\int_{\mathbb R}
  \big(\rho^\epsilon_D(u,a)-{\bf1}_{[0,\infty)}(a)\big)\,da\,du,        \tag{1}
\]
where $du$ is ordinary angular length.

Here are all finiteness/observability details. Unless $D$ is contained in the upper half-plane, each counted component reaches its upper boundary by the boundary bumping theorem for the continuum $D$. It contains a subcontinuum of diameter at least $\epsilon$ (indeed the component itself works). A compact dendrite has a uniform finite bound on the number of disjoint subcontinua of diameter at least a fixed $\epsilon$. One proof: by uniform local connectivity choose a sufficiently fine finite net and the finite tree joining its points by unique arcs. Each component outside that tree attaches at a single point; the arc from any point to a nearby net point stays in a set of arbitrarily small chosen diameter. Thus the outside components have diameter $<\epsilon/4$. Mark sufficiently many points on the finitely many arcs of the tree so each remaining piece of it has diameter $<\epsilon/4$, including all branch vertices. In the entire dendrite deletion of this finite set leaves components of diameter $<\epsilon$, so any disjoint family as above hits distinct marks. The case where the whole dendrite lies in the upper half-plane has rank at most one. This bound is uniform in $u,a$ for fixed $\epsilon,D$.

Also, $\rho^\epsilon_D\ge k$ iff there exist $k$ points $x_i\in D$ with $f(x_i)\le a$ such that on **each** of the finitely many unique arcs $[x_i,x_j]_D$, the maximum of $f$ exceeds $a+\epsilon$. The arc depends continuously on its two endpoints in Hausdorff distance: small changes are joined by uniformly small arcs by uniform local connectivity, and the symmetric difference of the old and new joining arcs lies in the union of those two small end arcs. The displayed maximum is therefore continuous in $u,x_i,x_j$. Replace the finitely many strict inequalities by $\ge a+\epsilon+1/n$ for some common $n$. Projection of the resulting closed set over the compact space $D^k$ is closed, so the rank is Borel. The integrand in (1) vanishes outside a bounded range of $a$, uniformly in $u$.

Orthogonal invariance follows by change of $u$. A translation by $t$ shifts the height parameter by $u\cdot t$. Its shift of the subtraction baseline integrates to zero over $S^1$, so (1) is invariant also under translations. For any nonempty $D$,
\[
 V_\epsilon(D)\ \ge\ \int_{S^1}-\min_{x\in D}u\cdot x\,du
       =\operatorname{Per}_{\rm Cauchy}(\operatorname{conv}D)\ \ge\ 2\,\operatorname{diam}(D),          \tag{2}
\]
because the rank is at least one for $a$ at or above the minimum height. The point value is zero; for a straight segment the value is exactly twice its length at **every** scale.

## 2. Two-subtree inequalities

Let $D=A\cup B$ be a dendrite with $A,B$ compact connected subtrees and $K=A\cap B$ nonempty. Then $K$ is a subtree. For every $u,a,\epsilon$,
\[
        \rho^\epsilon_D+\rho^\epsilon_K\ \le\ \rho^\epsilon_A+\rho^\epsilon_B.                         \tag{3}
\]
To see this, examine one upper-sublevel component of $D$. Its points in $A$, if nonempty, are in a single upper-sublevel component of $A$: the unique arc between such points must stay in $A$ and also in the upper-sublevel component of $D$. The same is true in $B$ and $K$. If both halves occur then they meet, since the joining arc is contained in the component and is covered by its $A$ and $B$ subarcs. Thus each upper-sublevel component of $D$ consists either of one half or of two halves meeting in one connected nonempty part of the upper $K$-sublevel. A component counted for $D$ has at least one counted half, and if its intersection is counted for $K$ then both halves are counted. This proves (3), even when there are infinitely many upper components missing the lower threshold.

If $K=\{p\}$, equality fails in (3) by at most one, and only for heights $a\in[f(p)-\epsilon,f(p))$. Outside this range the sole possible double-half junction either is not at the upper level or is already at the lower level, so it is counted correctly. It follows that
\[
 \begin{split}
 V_\epsilon(A)+V_\epsilon(B)-V_\epsilon(D)&\ge V_\epsilon(K),\\
 0\le V_\epsilon(A)+V_\epsilon(B)-V_\epsilon(D)&\le 2\pi\epsilon
                     \qquad\text{when }K=\{p\}.                    \tag{4}
 \end{split}
\]
The first inequality has no uniform-error assumption about the complexity of $K$.

For completeness a strict monotonicity test is also available. If $A\subsetneq D$ is a nonempty subtree, take $x\in D\setminus A$ and its gate $y$ on $A$ (the unique first attachment of the component of $D\setminus A$). The $A$ components at the upper threshold inject into the $D$ ones by uniqueness of arcs. Whenever $u\cdot x\le a<u\cdot y-\epsilon$, the $D$ component of $x$ supplies a new count disjoint from $A$. Hence
\[
 V_\epsilon(D)-V_\epsilon(A)
 \ \ge\ \int_{S^1}\max\{u\cdot(y-x)-\epsilon,0\}\,du
 \ \ge\ 2|y-x|-2\pi\epsilon.                                         \tag{5}
\]
This detection is valid even if an omitted branch lies inside the ordinary convex hull of $A$.

## 3. Congruent decomposition test

For a one-point gluing of $A,B$, the quantity $V_\epsilon(A)+V_\epsilon(B)-V_\epsilon(D)$ is at most $2\pi\epsilon$. For a gluing of congruent copies of $A,B$ with overlap $K'$ nondegenerate and union congruent to $D$, the same number by (4) is at least $V_\epsilon(K')\ge 2\operatorname{diam}(K')$. Choosing $\epsilon$ small contradicts these bounds. For a finite sequence of connected gluings, add (4) at each step. In an all-point sequence the total loss is at most $2\pi (N-1)\epsilon$; in a sequence with a positive-diameter overlap the loss is bounded below independently of $\epsilon$. Congruence of the individual lists and of the full unions makes those losses identical, again impossible.

This proof need not take any limit of $V_\epsilon$ itself. The values can grow without bound as $\epsilon\downarrow0$; only finite equalities or inequalities of real numbers at a **fixed** scale are compared. It supplies no intrinsic finite invariant measure on every bad frontier, and no assertion about arbitrary infinite gluing recurrences.