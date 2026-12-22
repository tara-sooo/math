# Actual foreign square corners and common unit bars with opposite-side hits

**Scope.** These are necessary conditions on the original connected
three-core problem for an equilateral triangle $S$ and equal-area unit
square $Q$. A closed material is $A_i=\overline{U_i}$ and $f_i$ is its
motion. Write $D_i=f_i^{-1}Q$, $K=\bigcap_i A_i$. A label is *remote*
when $A_i$, not just the inverse-square mask $D_i$, meets the true source
side opposite its own exclusive triangle tip $v_i$. A *foreign* square
vertex for $i$ is a square corner actually in $f_iA_i$ and different
from $f_i(v_i)$. A *double* holds two foreign square corners.
Sides, traces and badness below are not statements about a fractional
allocation. The full square problem is not settled by this note.

## 1. A remote label owns all interior seams; the other colors have forced caps

If $i$ is remote, $A_j\cap A_k=K\subset A_i$, by the
[exact opposite-side criterion](triangle_square_physical_source_arms.md).
Every actual material frontier point in $\operatorname{int}S$ has at least
two closed owners, hence
\[
       \bigcup_a(\partial A_a\cap\operatorname{int}S)\ \subset A_i.       \tag{1}
\]
In particular each connected component of $S\setminus D_i$ is
monochromatic in the remaining pair. There are exactly two, one about
each of $v_j,v_k$: a point of $S\setminus D_i$ is in the open cap cut
out by a violated support half-plane. Each nonempty cap contains a
vertex of the triangle by linearity; it contains neither $v_i$ nor both
of the other vertices since $D_i$ meets their joining side. All caps
containing the same vertex join. This proves a genuine open forcing
rule, not merely the exclusion of the color $i$. It requires no
setwise assumption on the third square mask.

In particular a single $i$ forces *both* other colors' own full tip sectors
out to radius $\rho=.8L-1>.215$, with $L=2/3^{1/4}$. Indeed its axis must
attain the altitude $h=3^{1/4}$ within the square. The extremal side
directions $w$ at its tip then have $\|w\|_\infty>.8$ by [the elementary
width estimate, §3](triangle_square_no_three_opposite_hits.md). The distance
from $v_j$ to $D_i$ is at least $L\|w\|_\infty-1$ for its corresponding
side direction. Apply the monochromatic component result. The radius from
individual directions is sharper. With two remote labels, all three tips
have these larger forced sectors: no width hypothesis on the nonremote
slot is needed. In particular two double-remote slots cannot have the same
far corner by the common-sector collision in §4 of the same note.
The [distinct remote corner tiles theorem](triangle_square_distinct_remote_corner_tiles.md)
now proves more: no two remote apices even occupy the same closed corner
tile, whether or not they are doubles.

## 2. Two remotes: saturated incidence and a unit segment in the *actual triple*

Suppose labels $i,j$ are both remote. There is no third remote by the
[opposite-side exclusion](triangle_square_no_three_opposite_hits.md);
denote that nonremote label by $k$. For a remote double, its two foreign
corners are adjacent. Making that side horizontal, its axis lies within
$30^\circ$ of the inward vertical from its apex towards the two
corners. The maximum of the axis projection on $Q$ is attained at one
of them; the value from the apex is exactly $h$, by actual remote
attainment and membership of both corners in its truncated triangle.
The maximum corner is unique (a vertical projection cannot span $h>1$).
Call it $c$. Its inverse is an actual opposite-side hit: any material point
attaining $h$ has image $c$. Thus the label is closed-bad at $c$, by the
[source boundary theorem §3](triangle_square_physical_source_arms.md).
A second label must be bad there by WILD-LOCUS, and is foreign since a
true apex is good. Distinct remote doubles have distinct such $c$'s: compare
§1 or use the separated corner tiles of the corresponding opposite hits.

Let $t$ be the number of doubles among $i,j$. At least $4+t$ foreign
incidences are required since every square corner has a foreign owner and
the $t$ corners just found each have at least two. There are at most
$3+t+\mathbf1_{\{k\ {\rm double}\}}$: each color has at most two foreign
corners, and two are adjacent by the diagonal-angle bound in the
[square incidence lemma](square_corner_tips_and_rim_sectors.md).
Thus **$k$ is double**. All three colors have at least one foreign corner;
each of the $t$ distinguished corners has exactly two foreign incidences,
and all other corners exactly one. This is a count of foreign incidences,
not a claim that there cannot be a further *own* apex at a square vertex.

Write $c,d$ for the two adjacent corners of $k$. Its two complementary
corners are absent from $f_k A_k$: no label owns a pair of opposite
vertices, including the case of a true target-corner apex, by the finite
altitude argument of [the domino lemma §2](actual_square_rim_dominoes.md).
Both $i$ and $j$ must own at least one of those complementary corners.
Otherwise a single remote slot alone would cover both as foreign vertices
(every corner has a foreign owner), becoming a remote double whose far
corner there nevertheless requires a second foreign owner. By the
four-point gap argument in [the domino lemma §1](actual_square_rim_dominoes.md),
the *entire* intervening true unit side $[c,d]$ belongs to $f_k A_k$.
This step does not require exclusive endpoints.

Consequently its pullback $E=f_k^{-1}[c,d]$ is a **closed unit straight
segment contained in $K$**. It lies on $\partial A_k$, because it is in
$A_k$ on a support of $D_k$. At each interior-host point it shares another
owner, while $A_i\cap A_k=A_j\cap A_k=K$ by the two remote hypotheses.
If the relative interior of $E$ meets $\operatorname{int}S$, it is entirely
in $\operatorname{int}S$ by convexity of $S$ (with endpoints allowed on the
rim); closure then proves the claim. Otherwise $E$ lies on one true source
side. It cannot be opposite $v_k$, since $k$ is nonremote. The line of an
incident source side contains $v_k\in D_k$, and its intersection with
$D_k$ is exactly $E$ because $E$ is a full inverse square side. Thus
$v_k\in E$; it must be an endpoint since a true triangle tip is extreme.
This would map the apex to $c$ or $d$, incompatible with both endpoints
being foreign.

Put $R=S\cap D_i\cap D_j$. Its complement in $S$ has exactly three corner
components, each monochromatic and containing its corresponding true tip.
Indeed (1) for both slots implies that interior seams are in $R$; the same
for shared rim points follows directly from
$A_i\cap A_k=A_j\cap A_k=K$. The convex set $R$ touches all three true
source sides by the [six true arms](triangle_square_physical_source_arms.md):
their switches lie in $A_i\cap A_j$ (on the side joining $i,j$) or even
in $K$ (on each side joining $k$ to a remote). Each of the finitely many
open support caps defining the complement therefore contains exactly one
vertex; each vertex is outside $R$ by $L>\operatorname{diam}Q$.
Thus $R$ simultaneously contains $E$ and all three switches, while
$R\cap D_k$ meets both sides incident to $v_k$ and contains $E$. All
three images $f_a(E)$ are true material unit segments in the square;
they are not asserted to coincide there.

If $c,d$ are both *exclusive* to $k$ in the square, its whole side has a
positive full-square-side collar there. In the triangular source the
open material $k$ then occupies the inner $D_k$ bank at each interior
point of $E$. Both other open materials approach the other bank since
both contain $E$ after closure. The shared-bank criterion implies that
both remotes are closed-bad along $E$, endpoints included by closedness.
This extra statement is not needed for the unconditional $E\subset K$.

## 3. With a single remote there is still a full foreign side of a nonremote color

Assume $i$ is the unique remote. There must be a nonremote foreign double:
if not, the total incidence is at most four, with equality requiring $i$
double, whose far corner already needs a second foreign owner, impossible.
Take such a nonremote double $j$ at adjacent corners $c,d$. If both other
labels have a mark at some complementary corner then $j$ covers all of
$[c,d]$ by the gap lemma. If not, exactly one remaining label covers
both complementary corners, then necessarily as sole foreign owner there.
That single color cannot be the remote ($i$ would be a double whose far
corner needed a second foreign incidence). It is the other nonremote
label $k$. Now the opposing two dominoes ($j$ and $k$) are in place, and
at least one of their full sides is covered, by [the opposing-domino
argument in §3](actual_square_rim_dominoes.md). It is on a nonremote
label and both endpoints are foreign for it. In the latter case note that
both complementary corners are indeed exclusive to $k$, so they are not
its own apex.

The same straight-support argument as in §2 shows that such a full
side, pulled back by its nonremote color $a$, has relative interior in
$\operatorname{int}S$; (1) gives the unit segment in $A_i\cap A_a$.
Here it need not be a triple segment.

**Use and limits.** For two remotes these are joint geometric tests on a
single convex intersection and the *same* nonremote full square side; for
one remote the common segment has only two guaranteed owners. They are
not regularity assumptions, proofs of nonexistence by themselves, nor
a license to add an arbitrary unit segment joining different tags.
