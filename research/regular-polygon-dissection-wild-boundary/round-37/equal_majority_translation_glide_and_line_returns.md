# A double dominant bad support excludes a translational pair; glide and line-return tests

**Partial exclusion, arbitrary opposite triple and arbitrary third motion.** In a hypothetical counterexample, suppose just one placement has two equal entire closed bad supports. Those two materials cannot move by a nonzero translation relative to each other. If the third material's bad support in this placement is contained in one straight line, their relative motion cannot have **any** infinite order. If the equal supports themselves lie in a countable union of parallel lines, no such witness is possible at all. These results do not assume equality of any supports in the opposite placement. In particular a zero signed defect, reflected third motion, or a continuum of opposite triple badness does not bypass the corresponding exclusion. They do not exclude all equal dominant pairs or all three-core witnesses.

## 1. A compact coboundary controlled by the minor material

Normalize the isometry of material 1 to the identity. Denote the other two motions by $g,h$. If $B_1^S=B_2^S=B$, double bad coverage implies $C=B_3^S\subset B$: any point of the third bad set needs another bad owner. Without any change of labels the three target bad sets are $B,gB,hC$. Double coverage in that tag yields the exact unconditional inclusions
\[
               B\mathbin{\triangle} gB\ \subset\ hC\ \subset\ B\cup gB.
               \tag{1}
\]
In fact the difference between $hC$ and $B\mathbin{\triangle} gB$ is exactly the opposite triple bad set $Z_T$. If $B=gB$, the target has the same equal majority pair and $Z_T=hC$; otherwise the symmetric difference has a nonempty piece relatively open in $B$ or $gB$. All individual bad sets are nonempty perfect compacta by the [common-support preliminary lemma](common_bad_support_crystallization.md); any nonempty relatively open piece is uncountable. Each individual bad support contains a nondegenerate continuum: at a non-locally-connected point use the sequence of distinct closed local components approaching that point and meeting a smaller sphere, as in [R2, §4.2](../ROUND-02.md). A nondegenerate subcontinuum of their Hausdorff limit within the smaller open ball consists of non-locally-connected points, by the same connected-neighborhood contradiction. The [plane-dense translation requirement](../ROUND-28.md) applies to the normalized group $\langle g,h\rangle$.

**Supporting caps.** Put $K=\operatorname{conv}B$, $J=\operatorname{conv}(hC)$, $H=\operatorname{conv}(K\cup gK)$. For each unit vector $u$ denote support functions by $h_K(u)$ etc. We have $J\subset H$ and $\operatorname{Per}J\le\operatorname{Per}K$ since $C\subset B$. Here and below use Cauchy perimeter, the integral of widths over unoriented directions, including twice the length for a degenerate segment. If $K\ne gK$, the equal-perimeter congruent bodies do not contain each other; the support functions show $\operatorname{Per}H>\operatorname{Per}K$. Consequently $h_H>h_J$ on some nonempty open interval of normals. For every such normal,
\[
                      h_K=h_{gK}=h_H>h_J .                               \tag{2}
\]
Indeed a strictly higher support for one set than the other is attained in its raw compact bad support outside the other set, hence in $hC$ by (1). More strongly $B$ and $gB$ agree **as actual sets** throughout the open cap $\{x:u\cdot x>h_J(u)\}$, by (1); the third bad owner is clear of that cap. The overlap may be supported by a shared corner for an interval of normals; no curved common arc is asserted. An infinite-order $g$ cannot preserve $K$: translation or glide iterates escape a compact body, and an irrational rotation would force a nondegenerate disk as $K$, putting its entire circle of extreme points in $B$. A non-Jordan two-domain cofrontier cannot contain a Jordan curve. Thus (2) is necessary for every infinite-order relative motion.

## 2. Translation exclusion and a glide width inequality

If $g(x)=x+v$ with $v\ne0$, on each orbit $x+\mathbb Z v$ that meets $B$ the set of occupied integer indices is finite. The first point of $B$ and one translate beyond its last point belong to $B\triangle gB$ and their segment contains all points of $B\cup gB$ on that orbit. By (1),
\[
                J=H=K+[0,v],\qquad \operatorname{Per}J
                 =\operatorname{Per}K+2|v| ,
\]
contrary to $C\subset B$. Equivalently (2) fails since $u\cdot v=0$ holds at only two unit normals. Relative identity is independently impossible: the normalized group would have just one generator. This argument uses true closed bad supports in both tags and does not treat the labels as unrestricted pieces.

For a glide reflection choose coordinates in which $g(x,y)=(x+s,-y)$, $s\ne0$. Let $F(x,y)=(x,|y|)$ fold onto one half-plane. The other fold gives the same perimeter. Since $F(gB)=F(B)+(s,0)$, and the difference of **folded** sets is contained in $F(B\triangle gB)$ (if a point is missing from one image, none of its preimages is in that set), the preceding orbit endpoint argument gives
\[
 \operatorname{conv}F(hC)=\operatorname{conv}F(B)+[0,(s,0)] .
\]
Folding cannot increase the perimeter of the convex hull of any compact plane set $X$. To see this, let $D=\operatorname{conv}X$ be two-dimensional. Each of the two convex pieces obtained by bisecting $D$ by the fold line is the convex hull of points on its original boundary, including the endpoints of the cutting chord. Therefore $F(D)\subset\operatorname{conv}F(\partial D)$. The folded parametrized convex boundary is a closed curve of length at most $\operatorname{Per}D$ and its convex hull has perimeter at most that length (integrate variations of scalar projections). A segment uses the same proof with the doubled traversal, with its fold point possibly intermediate. This shows
\[
 \operatorname{Per}(\operatorname{conv}F(B))+2|s|
          \ \le\ \operatorname{Per}(\operatorname{conv}C)
          \ \le\ \operatorname{Per}K .                                    \tag{3}
\]
In particular the glide axis must cut $B$ strictly, with $B$ extending a distance at least $|s|/2$ to **each** side. Indeed if $d$ is the smaller of the two one-sided depths (zero when one side is unoccupied), choose the fold that leaves the other side fixed. Then $B\subset F(B)+[0,2d]n$ for a suitable unit normal $n$; taking Cauchy perimeters gives the last difference in (3) at most $4d$. This is a constraint, not an exclusion of arbitrary glides. The unfolded convex-hull equality for translations cannot simply be asserted for glides.

## 3. If the minor support is collinear

Suppose $C\subset\ell$ and put $L=h\ell$. It contains a real segment in $\ell$ by the continuum observation in §1, so this line is determined. Set $X=B\triangle gB\subset L$.

If $g$ has infinite order, then $B\ne gB$. Every nonfixed $g$-orbit has no one-sided infinite consecutive run inside $B$: a translation or glide escapes, whereas for an irrational rotation such a run would be dense in its circle, forcing a Jordan curve in the closed bad frontier. At a point of $X$ there is a transition into or out of a finite consecutive run. Its other endpoint transition gives a *different* point of $X$ on the same orbit. Since $X$ is uncountable, the countable family $L\cap g^jL$ for $j\ne0$ cannot cover it by points; some $g^j$ preserves $L$. No power of an irrational rotation preserves a line. For a glide the line must be parallel to the glide axis (square the nonzero power). All points of $B$ also lie on such finite runs and so $B\subset\bigcup_{j\in\mathbb Z}g^j L$, here at most two parallel lines. The line $\ell$ of the minor segment must itself be parallel to these, and $h\ell=L$. Both $g,h$ consequently preserve the same **unoriented direction**, which is impossible for this two-generator group, as shown just below. Combined with the translation exclusion, this treats every infinite-order type.

For completeness, if $g$ has finite order $n$ and $B\ne gB$, its finite orbit cycles give the same transition pairing, with $1\le |j|<n$. Thus some **nonidentity** power preserves $L$. In the direct rotation case $n$ must be even and $L$ must pass through the rotation center. A reflection must carry $L$ to itself, but $L$ cannot be its own mirror axis since all points on that axis are fixed and hence outside $X$. It must be perpendicular to the mirror. These are necessary conditions only; if $B=gB$ the condition on $L$ is unnecessary.

**Why a common direction is impossible.** In coordinates along and perpendicular to that direction both linear parts are diagonal with signs. Project the action on either coordinate line. A two-generator subgroup of line isometries with at least one negative sign is discrete: if one generator is a translation the other reflection just inverts it; two reflections generate a cyclic translation subgroup and at most one extra coset. Plane-dense translations would project densely onto each coordinate. Hence both signs of both generators must be positive. But two plane translations generate at most a lattice or a group on one line, not a plane-dense subgroup.

More generally if $B$ itself is contained in countably many parallel lines in direction $d$, every nondegenerate subcontinuum of it lies on one such line, since its normal projection lies in a countable set. Both $B$ and $C$ therefore have nondegenerate straight intervals in direction $d$. If $g$ changed $d$, the intersection $B\cap gB$ would be countable, a countable union of single line intersections. Removing it from an interval of $B$ leaves uncountably many points in $hC$ by (1), forcing $h$ to preserve $d$ since $hC$ lies in countably many lines of direction $h d$. Applying the same argument to an interval of $gB$ would force $h d=g d$, a contradiction. Thus $g$ preserves $d$. Finally $hC\subset B\cup gB$ and $hC$ contains an interval of direction $h d$; hence $h$ preserves $d$ too, contradicting the direction test. This last exclusion does not require the minority support to be contained in a single line.

**Boundary of the result.** Relative half-turns, finite rotations and mirrors still have residual cases when the majority support is not carried by parallel lines. A general pair of dominating labels need not have equal bad supports. The note is not a general exclusion for every one-remote triangle chart or a proof of the desired component lower bound.