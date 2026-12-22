# The finite cyclic minority trace: a closed-bad occurrence cannot be the only one

**Results.** In the arbitrary-compact three-core reduction, normalize the three actual isometries to $1,g,h$. If $g$ has finite order $q$, the $2q$ copies of the third material's closed bad support on each cyclic frame list never have multiplicity exactly one. This holds for all source/target poses, with no equality between supports, no finite-perimeter or boundary-null assumption, and no nonvanishing assumption on the polygons' edge or vertex defects.

If, additionally, the two materials moved by $1,g$ have equal entire closed bad supports in one tag, then:

* If $g$ is a half-turn, the other tag's triple closed-bad set contains a nondegenerate continuum. Even a finite nonempty opposite triple is impossible. No exclusivity of the individual materials is required.
* If $g$ is a line reflection, a finite opposite triple forces the two mirror lines of $g$ and $h^{-1}gh$ to cross at a nonzero angle. It also forces the set-theoretic rotational return in §3. We do **not** exclude that intersecting-mirror case here.

These are deductions within the three-core reduction, not a proof that all three-core dissections are impossible.

## 1. Localizing an exact finite cyclic identity at a wild physical frontier

Let $U_i$ be the connected regularized open material interiors in the source $S$; the target $T$ has interiors $U_1,gU_2,hU_3$. Each closed core is the closure of its open interior and each open interior is the interior of its closed core. Write $U=U_3$, $F=\partial U$, and let $C\subset F$ be the closed bad set (the closure of the non-locally-connected locus of $F$). The corresponding target sets are $hU,hF,hC$. A point of $F\setminus C$ has a local Jordan frontier chart by the [good/bad reduction](../ROUND-2.md). No local connectedness of the whole of $F$ is assumed.

Off the finite union of the closed material frontiers and true rims in the two tags, the unique open-owner identities hold. The excluded sets are nowhere dense but need not be Lebesgue null. Pull back by the finitely many frames $g^j$, $0\le j<q$. On the resulting open dense parameter set, subtraction and summation give
\[
 \sum_{j=0}^{q-1}\big[\mathbf1_U(g^ju)-\mathbf1_{hU}(g^ju)\big]
 =
 \sum_{j=0}^{q-1}
   \big[\mathbf1_{\operatorname{int}S}(g^ju)-\mathbf1_{\operatorname{int}T}(g^ju)\big].      \tag{1}
\]
Material 1 cancels term by term; the second material cancels by cyclic shift of the entire sum, including its closing step $g^q=1$. No material assignment on the exceptional sets is used.

**Proposition (no single closed-bad occurrence).** For every $x$ in the plane,
\[
 M_g(x):=\#\{j:g^jx\in C,\ 0\le j<q\}+\#\{j:g^jx\in hC,\ 0\le j<q\}\ne1 .                 \tag{2}
\]
The indices are counted as frames, separately in the two tags. At a physical stabilizer, several frames may have the same site. We do not assert that they form an actual bad-only cycle.

Suppose exactly one term of (1) is tested at a closed-bad point at $x$. All the other minority frontiers in the list are either absent in a neighborhood or there lie in individual compact embedded Jordan arcs, by the good chart. The finitely many polygon rims lie locally in finitely many compact straight segments, also at vertices. Pull these known arcs back to the parameter plane. Simultaneously choose a ball $V$ about $x$ and finitely many compact embedded arcs with union $A$, containing the known loci throughout $V$. Let $W$ and $F_W$ be the unknown open set and its frontier in the common parameter chart. At any point of $V\setminus A$, all terms other than $\mathbf1_W$ in (1) are constant on some ball. Thus $\mathbf1_W$ is constant on a dense open subset of that ball. If the value is zero, the ball misses $W$ since $W$ is open. If it is one, the ball lies in $\overline W$, hence in $W$ since $W=\operatorname{int}\overline W$. Therefore
\[
                              F_W\cap V\subset A.                    \tag{3}
\]
The known arcs are not required to constitute a finite graph, intersect transversely, or have finite length or zero area.

**Finite-arc lemma.** A finite union $A$ of compact embedded arcs in the plane is finitely Suslinian: it has no infinite family of pairwise disjoint subcontinua of diameter bounded below by a positive constant. If a continuum $F_0$ is locally contained in $A$ throughout an open ball $V$, then $F_0$ is locally connected at every point of $F_0\cap V$.

*Proof.* For one arc use its compact interval parametrization and uniform continuity. Induct on the number of arcs. Suppose disjoint continua $E_i\subset A$ have diameter at least $\delta>0$. Take a Hausdorff-convergent subsequence with limit a continuum $E$ of diameter at least $\delta$. If some $p\in E$ lies outside one arc $A_k$, choose a closed ball of radius $r<\delta/4$ around $p$ disjoint from $A_k$. For large $i$, $E_i$ meets the concentric $r/2$-ball and is not contained in the $r$-ball. A component of $E_i$ intersected with the closed $r$-ball and containing such a point hits the $r$-sphere by boundary bumping. This supplies disjoint continua of diameter at least $r/2$ in the remaining arcs, contrary to induction. Otherwise $E$ is contained in every arc, hence is a nondegenerate common subarc. Near a relative interior point of $E$ each entire arc agrees with that common subarc, by continuity of its inverse interval parametrization. Shrink the neighborhood for all finitely many arcs and repeat the small-ball bump, now contradicting the one-arc case.

For the local assertion take $p\in F_0\cap V$ and a sufficiently small closed ball $D\subset V$ centered at $p$. If $F_0\subset D$, it is itself a connected neighborhood. Otherwise every component of $F_0\cap D$ reaching the inner half-ball has diameter at least half the radius by boundary bumping in the continuum $F_0$. These components are disjoint compacta so there are only finitely many. The one containing $p$ contains a relative neighborhood of $p$ and lies in $D$. This works for arbitrarily small $D$. $\square$

Now (3) and the material frontier continuum yield local connectedness at **every** point of $F_W\cap V$. This contradicts $x$ being even in the closure of the non-locally-connected points, proving (2). On an open neighborhood meeting at most two of these pulled-back closed guards, their two bad germs therefore agree. They need not describe the same open set.

## 2. Involutions under an equal-majority hypothesis

Assume $B_1^S=B_2^S=B$. Then $C=B_3^S\subset B$ by double bad coverage. Put $Q=Z_T=B\cap gB\cap hC$. At the target double bad coverage gives the point-set identity
\[
                              hC=(B\triangle gB)\cup Q.             \tag{4}
\]
Suppose $Q$ has empty interior relative to $hC$. In particular this holds for finite $Q$, since $C$ is nonempty and has no isolated points in the three-wild reduction (closed bad points are approached by nondegenerate convergence continua in the bad set; see [closed bad supports](common_bad_support_crystallization.md)). The symmetric difference in (4) is disjoint from $Q$ and dense in $hC$; consequently
\[
                              hC=\overline{B\triangle gB}.          \tag{5}
\]
If $g^2=1$, (5) gives $g(hC)=hC$, and $g'=h^{-1}gh$ preserves $C$. Independent information from (2) now gives
\[
                              C\triangle gC\subset hC.             \tag{6}
\]
For $x\in C\setminus gC$ outside $hC$, neither $x$ nor $gx$ belongs to $hC$ and $gx\notin C$, contradicting (2). Applying $g$ gives the other half. This second inclusion is not (4) with the tags interchanged: the target majority supports need not be equal. It is a consequence of the **actual open matching**.

## 3. The half-turn and parallel-mirror exclusions

For every nonempty compact $A$ and nonzero vector $t$ one has
\[
          \operatorname{conv}\big(A\triangle(A+t)\big)
                     =\operatorname{conv}(A)+[0,t].               \tag{7}
\]
On each occupied coset of $\mathbb Zt$, the first occupied point of $A$ and the point one step beyond its last occupied point both belong to the symmetric difference. Their segment contains the points of $A$ and $A+t$ on that coset. This proves (7) before taking closures. The right-hand side has strictly larger planar Cauchy perimeter than $\operatorname{conv}A$: integration of widths gives an increase of $2|t|$, including for a degenerate segment or point.

Suppose $g$ is a half-turn about $o$. Its conjugate $g'$ is a half-turn about $o'=h^{-1}o$. Since $g'C=C$, we have $gC=gg'C=C+2(o-o')$. If $o'\ne o$, (6) and (7) place the convex hull of $C$ thickened by this nonzero segment inside $\operatorname{conv}(hC)$, contrary to the strict perimeter increase and congruence of $\operatorname{conv}C$ and $\operatorname{conv}(hC)$. If $o'=o$, both $g$ and $h$ fix $o$. The normalized group cannot then have plane-dense translations, contrary to the [three-core reduction](../ROUND-28.md). Both alternatives are impossible. Thus $Q$ contains a nonempty relatively open subset of $hC$. In particular it is not finite; by the [triple-bad dichotomy](../round-34/genuine_triple_bad_dichotomy.md) it contains a nondegenerate continuum.

For a genuine line reflection $g$ with mirror $L$, its conjugate $g'$ has mirror $L'=h^{-1}L$. If $L'=L$, the group generated by $g,h$ preserves a single line, again impossible. If the mirrors are distinct parallel lines, $gg'$ is a nonzero translation: (6) and (7) give the same contradiction. If the lines intersect at $p$ at nonzero angle, the conclusions of the relative-empty-interior hypothesis established here are that $hC$ is symmetric across $L$, $C$ is symmetric across $L'$, and
\[
                              C\triangle (gg')C\subset hC ,
\]
where $gg'$ is a nontrivial rotation about $p$. Such rotational returns have not all been excluded. No boundary regularity is assumed at any stage.