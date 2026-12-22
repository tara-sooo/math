# A half-unit right-angle wing must return to a true source side

**A new actual-material exclusion for the triangle–square problem.**
Suppose a remote color exists: its triangle material meets its own opposite
true side. If that color owns **no true square vertex** and the other two
colors own the opposing full square sides, then some true triangle tip
of a nonremote color must land at an ordinary square-side point, with a
triangle side *exactly tangent* to the square side there. In particular
the full open-apex stratum with a remote color holding no actual square
corner is impossible even if all three *infinite masks* contain square
corners. This is different from the [previous zero-cone-incidence
filter](square_open_apex_incidence_and_zero_corner.md). The opposing-side
hypothesis is automatic from zero **actual** vertex ownership, as proved
below. When there is genuine realignment, this note does not itself
exclude that stratum or the square theorem. Reflections are included.

## 1. The dimension-two geometric certificate

Normalize $Q$ to side one. Let $S$ have vertices
$V=(0,h), W=(-1/h,0), W'=(1/h,0)$, where $h=3^{1/4}$. A *remote square*
$D$ is a freely placed unit square containing $V$ and a point
$X=(x,0)$ of the opposite true side. Let a second square be
$D'=p+[0,1]u+[0,1]n$ with unit orthogonal $u,n$ of either handedness.
It is impossible to satisfy all of
\[
 W,X\in D',\qquad p,\ p+u,\ p+\tfrac12 n\ \in S\cap D.             \tag{1}
\]
Thus a perpendicular inward wing of length even $1/2$ at the endpoint of
the full side cannot fit in the remote intersection. Its straight
continuation **on a true source side but outside $D$** is not forbidden
by this geometry; making this distinction is essential.

For verification eliminate the translation of $D$ exactly. Some unit
square of a prescribed orientation contains
\[
        p,\quad p+u,\quad p+n/2,\quad V,\quad X
\]
if and only if their pairwise coordinate differences on each of its two
axes have absolute value at most one. Choose its unoriented axes
$a,Ja$, with $a$ in the first quadrant (endpoints allowed). The direction
of $u$ runs through four quadrants; $n=\pm Ju$. Only *two* angle
parameters and the three linear unknowns $(p_x,p_y,x)$ remain. Use the
linear constraints just described, the three triangle inequalities at the
first three points, the two coordinate inequalities per axis for
$W,X\in D'$, and $-1/h\le x\le1/h$.

The [checker at immutable commit dbce12a7](https://github.com/tara-sooo/math/blob/dbce12a71d228ff056373bf8543e02b93a61eb7f/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_half_unit_hook.py)
excludes these constraints on every two-angle box. Its numerical solver
is used **only to suggest integer certificates**. Here are the arithmetic
and error bounds for independent verification.

* Parametrize one quadrant by $v(t)=((1-t^2)/(1+t^2),2t/(1+t^2))$,
  $0\le t\le1$, then use quarter-turns. Its Euclidean derivative norm
  is $2/(1+t^2)\le2$. On each dyadic box the exact rational center
  coordinates are rounded down in fixed units $F=2^{17}$; the Euclidean
  vector error from this rounding is at most $2/F$, including after
  a sign or quarter-turn. The two angular parameter half-widths are
  $d_t,d_s$. The source coordinates $h,1/h$ use upper bounds within
  $1/F$, checked by fourth powers. In the triangle inequalities use
  the lower approximation to $\sqrt3$ and upper approximation to $h$,
  so the two bounds $\pm\sqrt3 x+y\le h$ remain relaxed together.
* Inequality coefficients and constants at the stored centers are integer
  multiples of $1/G$, $G=2F^2$. Give the point offsets $0,u,n/2,V,X$
  their moving-arm lengths $\alpha=0,1,1/2,0,0$, respectively.
  In a width row comparing two points the right side is increased by at
  least $(13/4)d_t+2(\alpha_l+\alpha_m)d_s+32/F$. Indeed the *actual*
  point differences have norm at most $2/h<1.52$ because they are in
  $S$; making the axis constant costs at most $2(2/h)d_t$. The moving
  offsets change by at most $2(\alpha_l+\alpha_m)d_s$. For the source
  triangle rows the upper allowance is $4\alpha d_s+32/F$, since each
  outward test normal has norm at most two. For the $D'$ inclusion rows
  use $(13/4)d_s+32/F$, as $W,p,X$ are in $S$.
  The extra $32/F$ also goes on the $x$ bounds. This dominates the
  constant rounding errors in every row: the axis rounding contributes
  at most $2(2/h)/F$, both point offsets at most $3/F$ together, source
  approximations at most $2/F$, multiplied by normal norms at most two.
  Rounded-axis norms are less than $1+2/F$.
* Every genuinely feasible $(p_x,p_y,x)$ obeys $|p_x|,|p_y|,|x|<2$.
  For the resulting padded integer system $A z\le B$, *any* integer
  array $\lambda\ge0$ with
  \[
                \lambda B+2\|\lambda A\|_1<0                         \tag{2}
  \]
  proves infeasibility. Exact stationarity of dual multipliers is not
  required. No floating-point assertion is used: the proposed entries
  are clipped to nonnegative integers and (2) is evaluated in Python's
  unbounded integers. Matrix coefficients use signed 64-bit integers;
  raw products of a stored normal with stored point coordinates, added
  in two dimensions, are bounded by $32F^2$; multiplications by the
  proposed multipliers use Python integers. A missed suggestion only
  triggers bisection, and reaching a depth cap without a certificate
  exits with an error, not success. The 8 roots cover both handedness
  choices and all quadrant endpoints. Two closed children cover each
  parent, and the count $2\cdot{\rm leaves}-1$ is checked per root.

Reproduce with Python 3, NumPy and SciPy:
~~~sh
OPENBLAS_NUM_THREADS=1 python3 check_remote_half_unit_hook.py
~~~
Quadrant, inward sign, total boxes, certified leaves and maximum combined
dyadic depth in the fixed-source replay:
~~~
0 -1 125 63 8
0 1 201 101 10
1 -1 91 46 8
1 1 783 392 15
2 -1 407 204 11
2 1 311 156 10
3 -1 739 370 14
3 1 87 44 7
~~~
Thus (1) is excluded, including closed endpoint coincidences. This is a
finite classical proof with an exact checker, not Lean.

## 2. Application to the true compact pieces

Assume a remote label $i$ has **no actual square corner, including its
own apex**. Each of the other two regularized labels $j,k$ then holds an
opposite pair of adjacent vertices relative to the other's pair:
no label can hold opposite square corners, by the [finite true-mask
proof](actual_square_rim_dominoes.md). All four corners are exclusive,
with $j$ holding the two on (say) the bottom side and $k$ both on the
top. The two entire opposing sides and their collars are then exclusively
$j,k$ by the connected exclusive-rim-arc lemma. Both $j,k$ are nonremote:
a remote double would have a far true corner with a second foreign bad
owner, contradicting the exclusive corners (or use the preceding
two-remote exclusion).

The open exclusive rim locus of $i$, if nonempty, is a single interval
and misses all four vertices. Hence there is at least one *gap* side
(left or right) without any $i$-exclusive point. This whole side is in
$A'_j\cup A'_k$, regardless of other closed contacts. Its opposite
exclusive endpoints, together with the no-inversion crosscut argument
from [the six true arms lemma §1](triangle_square_physical_source_arms.md),
give a switch: one closed initial interval belongs to $j$ from the bottom,
the terminal interval to $k$ from the top. There may be shared material.
One of those two intervals has length at least $1/2$. Call its color $a$.

Each full opposing square side of $j,k$ pulls back entirely into $A_i$.
In fact its relative interior is in $\operatorname{int}S$: otherwise
the whole side is along an incident source side (both colors are nonremote).
Its full inverse square support line then contains its own tip $v_a$;
since that tip is in its inverse square, it belongs to that full side
and must be an endpoint by extremality. But neither exclusive square
vertex can be an apex: a single $60^\circ$ material cannot own the whole
$90^\circ$ square germ. At the interior-host pullback points (1) of
[the remote caps theorem](remote_caps_and_actual_unit_triple_bar.md)
forces $i$ as closed owner, and closedness gives the endpoints.

The same interior-seam rule applies to the pulled-back perpendicular gap
wing if it is not collinear with a true source side. Let $p$ be the
pullback of their common true square corner, $u$ its unit vector along
the full side, $n$ its unit vector on the gap side. These are the two
inward square-coordinate directions for $D'=f_a^{-1}Q$. Take
$D=f_i^{-1}Q$ and let $X$ be a switch on the side opposite $v_i$:
$X\in K$ by the [exact opposite-hit criterion](triangle_square_physical_source_arms.md),
so the *same* $X$ belongs to $D,D'$. If the gap wing has any point
in its relative interior in $\operatorname{int}S$, all of its relative
interior does, since $S$ is convex; closing up, its first half-unit
belongs to $A_i\subset D$. This would give precisely (1), after a source
symmetry identifying $v_a$ with $W$. Therefore the long gap wing
lies on a true source supporting line. Nonremoteness of $a$ requires this
to be one of its incident true sides, so that line also contains $v_a$.
Its image is the supporting line of the selected square gap side and
$f_a v_a\in Q$; hence the tip lies on that square side. It cannot be a
square corner, since all four are exclusive to a material different
from the $60^\circ$ corner germ alternative. A triangle ray from that
tip towards its foreign bottom/top corner lies along this true gap
side, proving tangency.

More explicitly, if both possible gap sides have no remote-exclusive
point, the argument applies to *both*: the long donor on either gap must
land on that gap. These must be two different materials, since one
physical tip cannot lie on opposite supporting lines. In the one-gap
situation the remaining tangential nonremote tip stratum is not
disproved here. The certificate also applies to any comparable unit
and half-unit hook of a nonremote color in other incidence charts
whenever both its true pullbacks lie in $\operatorname{int}S$ off their
endpoints. The result does not constrain an arbitrary fractional split
by a topological physical-seam assertion.
