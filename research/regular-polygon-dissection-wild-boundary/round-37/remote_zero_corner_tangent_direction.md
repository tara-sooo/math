# The forced tangent points along the nonremote-to-nonremote source side

Continue [the zero-actual-square-vertex remote theorem](remote_zero_corner_forces_true_tangency.md).
Let $i$ be the remote, holding no square corner, and $j,k$ the two
nonremote colors, holding the bottom and top square sides exclusively.
At least one of the left/right gap sides has no exclusive point of $i$.
Take any such gap. The preceding theorem forces a donor of its portion
of length at least $1/2$ to have an ordinary tip landing tangent to that
gap. Then:

1. The donor's tangent source side is **the side between the two
   nonremote tips**. It cannot point towards the remote source tip.
2. There is **exactly one** gap with no remote-exclusive point. The
   other gap admits an actual open exclusive rim interval of $i$.
3. An entire closed unit side pulled back by the aligned nonremote donor
   belongs to the true triple continuum $K$. Its starting corner on
   the nonremote-to-nonremote source side is its unique true switch
   between the two endpoint colors, and $K$ extends past the other
   end along the next side germ of that inverse square.

These are actual restrictions, not all-pose exclusions of the surviving
tangential stratum. They hold with reflections.

## 1. Aligned donor geometry

Assume the tested gap is the left edge and the aligned donor $j$ holds
the bottom side, by square symmetries. Its apex is $y_j=(0,t)$,
$0<t<1$. Its true source sector contains the downward rim direction,
for $j$ holds $(0,0)$; the other wing goes inward at $60^\circ$ to it.
Since $(1,0)$ is also held, $t\ge1/\sqrt3$. Above $y_j$ on that side
$j$ is absent, while on an open segment immediately below $y_j$ the
true local apex sector gives an exclusive $j$ rim collar.

$k$ cannot have a tangent apex on this same gap. If so, its height
$s\le1-1/\sqrt3<t$, since it owns both upper corners. Bottom to top
we have: exclusive $j$ bottom; an exclusive $k$ point just above $s$;
an exclusive $j$ point just below $t$; exclusive $k$ top. This violates
the alternating relative-clearance crosscut test on the true rim.
Consequently the whole interval from $y_j$ to the upper-left corner
is covered by $k$ (the two donors cover this gap, and $j$ misses the
open interval above its apex); its inverse $k$ arm is not collinear
with any true source side. Such alignment would have to be with an
incident side of $k$ by its nonremoteness, and would put its apex on
the same gap with the corresponding tangent. Its pullback therefore
lies in $D_i=f_i^{-1}Q$ by the one-remote interior seam rule, closing
up at endpoints.

Suppose now the downward tangent source direction at $j$ goes to the
remote tip $V$. Use coordinates $V=(0,h)$, $V_j=(-1/h,0)$,
$V_k=(1/h,0)$ with $h=3^{1/4}$. The two source directions corresponding
to downward tangent from $y_j$, and horizontal-right from its lower
corner, are respectively
\[
       e=(1/2,\sqrt3/2),\qquad w=(\sqrt3/2,-1/2).
\]
The second choice is forced by the side of the triangle into which that
square corner must point. Put $p_j=V_j+t e$. The incident entire
protected bottom side pulls back to $[p_j,p_j+w]$.
The inverse $j$ square is $p_j+[0,1]w+[0,1](-e)$. For $k$, write $p$
for the upper-left corner pullback, $u$ the top side direction, and $n$
the downward gap direction. The freely placed $k$ square is
$p+[0,1]u+[0,1]n$; both handedness choices of $u,n$ occur.

A point $X=(x,0)$ of the closed base lies in $K$ by the remote criterion,
hence in both inverse squares. The $k$ square contains $V_k$ as well.
A *single* freely placed unit square of slot $i$ must contain
\[
      V,\ X,\ p_j,\ p_j+w,\ p,\ p+u,\ p+(1-t)n,                      \tag{1}
\]
and all named points are in $S$. For the last point use the complete
upper remainder of the gap proved above, not an assumed good switch.
These necessary inequalities are impossible on the entire angular
continuum by the certificate below. Thus the tangent actually points
along the side towards the *other nonremote tip*.

## 2. Exact arithmetic verification

[Immutable checker fbdac834](https://github.com/tara-sooo/math/blob/fbdac834b7c2534b13b2954bf942ba64f9aec1e8/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_aligned_towards_remote.py).
Use exactly the dyadic rotation charts, $F=2^{17}$ rounding, $G=2F^2$
integer matrix scale, $H,R,Z$ host bounds, and untrusted numerical
multiplier/fully integer Farkas test of the [half-unit certificate](remote_zero_corner_forces_true_tangency.md).
The linear unknowns are now $(p_x,p_y,x,t)$, all of absolute value below
two. Eliminate the translation of $D_i$ by taking all pairwise widths
of (1) in its two axis directions. Use the triangle bounds at each
of the two $j$ endpoints and the three $k$ endpoints, the $k$-square
bounds on $V_k,X$, and the $j$-square bounds on $X$. A conservative
lower bound $.577\le t$ is enough here. The point $X$ is bounded by
the exact enclosing base endpoints. At most one $k$ unit vector changes
each of the last two points in (1), by at most $2d_s$ in a parameter
half-width $d_s$, because $0\le 1-t\le1$. All other points in (1)
are fixed in the angular parameters. Width padding for a pair thus
uses $(13/4)d_t+2(\alpha_l+\alpha_m)d_s$ with $\alpha=1$ for the
last two points and zero otherwise. Triangle tests on these last
two points use $4d_s$; $k$-mask tests use $(13/4)d_s$.
The remaining fixed-orientation constraints need no continuous angular
padding. All have an additional $64/F$ to allow rounding: the
directions formed from $Z/(2F)$ and $1/2$ have error below $2/F$,
and occur at most twice in a point (\(t\le1\)) and once in a dot
product with a pair distance at most $2/h<1.52$. The host and moving
axis errors are already bounded as in the preceding checker. Matrix,
padding and root-shape products in signed 64-bit arrays stay below
$128F^2$; all products with the proposed certificate multipliers are
in unbounded Python integers. A box is excluded only by
$\lambda B+2\|\lambda A\|_1<0$ with actual integer $\lambda\ge0$.
A depth-limited unresolved box raises an error.

Fixed-source replay, columns
quadrant, inward sign, visits, certified leaves, maximum combined depth:
~~~
0 -1 565 283 13
0 1 57 29 7
1 -1 289 145 14
1 1 181 91 8
2 -1 83 42 7
2 1 559 280 13
3 -1 265 133 10
3 1 469 235 14
~~~
No unexamined angular box remains. This exact finite certificate has
paper scope, not general polygon Lean scope.

## 3. The other gap and the true triple bar

If both gaps lacked remote-exclusive points, the long donor on the other
gap would be $k$, since one tip cannot lie on opposite square supports.
It too has a true tangent pointing along the common $j,k$ source side,
by §§1–2. Let its distance from its marked upper corner on the right
gap be $s$. On the left gap the interval from the lower corner up to
just below $y_j$ is wholly exclusive $j$: the terminus collars and the
single exclusive-rim arc give the intervening interval, since the other
circular route crosses exclusive upper corners. The inverse is also
exclusive on the open true source rim (the two true host half-planes
agree locally there). Similarly the open length $s$ from the opposite
source tip is exclusive to $k$. Thus $t+s\le L=2/h$.
The target $j$ triangle lies below $Y=t-X/\sqrt3$ while $k$ lies above
$Y=1-s+(1-X)/\sqrt3$ (square coordinates $0\le X\le1$). Since
\[
                  t+s\le2/3^{1/4}<1+1/\sqrt3
\]
(the last inequality is $(3^{1/4}-1)^2>0$ after multiplying by
$\sqrt3$), an open vertical interval on *each* gap is outside these
two true masks, hence exclusively remote. The intervals meet the
interiors of the sides: $1/\sqrt3\le t,s<1$ and the two displayed line
heights are in $[0,1]$ at both gap edges. This contradicts even the
chosen gap assumption, proving claim 2.

In the remaining one-gap case let $p_j$ now be the aligned donor's
bottom-corner pullback on the *common nonremote source side*. The
source rim from $V_j$ to $p_j$, except $p_j$, is exclusively $j$ by
the same target rim and aligned collar argument; immediately past
$p_j$ the $j$ inverse square ends on that source ray. The complete
end-label source arms thus give $p_j\in A_j\cap A_k=K$. It is the
unique simultaneous end-label switch on that side. The set $K$ is a
continuum by [R14](../round-14/finite_contact_ledger.md), since every
source tip is exclusive and all pairs meet. It contains a point of
$B_j\cap B_k$ by the [two-placement bad-pair necessity](six_bad_contacts_and_tame_rim_cuts.md).
In particular $K$ is not contained in any subarc on which $j$ is
locally good everywhere.

The entire protected unit side from $p_j$ to its other endpoint, and
both corner germs, are good for $j$: in the square it owns the full
compact side and its two corner collars exclusively. In a neighborhood
of its pullback this is a simple polygonal $j$ frontier. Of the two
branches at $p_j$ only the unit side is available to $K$, since the
other branch lies on the exclusive source rim towards $V_j$. Connectedness
therefore forces $K$ along that entire unit side and around the other
corner onto the next good side germ. More explicitly, if a point of
this arc before its first departure from the good collar were missing
from $K$, a cut there and another on the exclusive rim branch would
trap the $p_j$-component of $K$ on an open-and-closed subarc in the
frontier chart. This would put all of $K$ in a $j$-good arc,
contradicting its $B_j\cap B_k$ point. This is a statement about closed
actual material, not about areas or arbitrary measurable transports.
