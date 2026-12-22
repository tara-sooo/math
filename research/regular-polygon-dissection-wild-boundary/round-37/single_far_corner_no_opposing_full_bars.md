# A single far corner cannot coexist with both full opposing sides

Continue the [single far-corner dichotomy](distinct_bad_dominants_and_single_far_corner.md).
In a hypothetical unrestricted triangle–square witness, let \(i\) be its
unique actual remote, suppose its apex is not a square vertex, and suppose
its only actual square vertex is its *far* corner \(c\). **Its two
nonremote labels cannot both contain their entire opposite square sides.**
Consequently only the second branch in the quoted dichotomy can remain:
the nonremote \(j\) sharing \(c\) fails to cover its full side, has
two closed rim components, and \(f_j^{-1}f_i\) is a pure reflection
preserving \(B_i=B_j\). The other nonremote \(k\) owns its opposite side
exclusively. This is not a contradiction to the pure-reflection case or
to the adjacent-corner case.

## 1. Find which true triangle side is aligned

In the source the preimage \(p=f_i^{-1}c\) is the only point of
the **whole inverse square** \(D_i=f_i^{-1}Q\) on the supporting line
of the side opposite the remote tip. Indeed the optimum of the true
normal functional on the square is uniquely at \(c\): remoteness
attains the true altitude there because \(c\) lies in the transported
triangle. We have \(p\in K\), so all three inverse squares contain it.

Suppose both opposite sides are full. Each has two foreign endpoints for
its owning nonremote. Each pulls back into \(D_i\): a full side cannot
lie on a true source side, since a nonremote cannot hit its opposite
side and an incident side would place its own true tip at an endpoint.
Its interior therefore lies inside the triangle, where all frontier
points of either nonremote share the remote, using \(A_j\cap A_k\subset A_i\).
Use closure at the endpoints.

The open exclusive rim locus of \(i\) is absent or one arc. It avoids
both full sides, including their endpoints (even \(c\) is shared).
Thus one of the two gap sides has no exclusive \(i\) point, and is
covered by the two nonremotes. At its two endpoints the respective
nonremotes are *relatively* exclusive of the other, even if one also
contains the remote. There is a switch on the gap between an initial
closed interval of one color and a terminal interval of the other.
For precision, on the linearly ordered gap an inversion of two
relative-only points would give a crosscut between the first endpoint
and a later point of its color, avoiding the other color. At its
endpoints use balls disjoint from the other color and join inward to
the named open material; at the true square vertex total exclusivity
is unnecessary. The other connected closed core would meet both sides
of that crosscut and miss the cut, exactly as in the [six-arm argument](triangle_square_physical_source_arms.md).
At least one of the two closed wings has length \(\ge1/2\).

Call this donor \(a\) and the other nonremote \(b\). The half-unit hook
in [the unit-hook theorem, §1](remote_zero_corner_forces_true_tangency.md)
has no zero-corner-ownership hypothesis: it only uses a remote square
through the remote tip and \(p\), and the donor's square through its
own tip and \(p\), with a full side and a perpendicular half-unit
wing in their common true host intersection. Hence the wing pulled
back by \(a\) must lie on a *true source side*, since otherwise its
interior shares the remote. That side is incident to its tip. The
donor apex is thus at an ordinary gap point, with a tangent wing
along the gap. None of the actual corner owners here can have its
own apex at a corner, as shown in the previous dichotomy.

Normalize the gap to the left side and the donor's side to the bottom.
Its tip is \((0,t)\) with \(1/\sqrt3\le t<1\): the downward true ray
and the opposite true bottom corner must both be within its \(60^\circ\)
source sector. Immediately below \((0,t)\) there is a genuinely exclusive
donor interval, and the donor is absent above \(t\) on that gap.
The other donor cannot also be tangent there. Otherwise its apex height
would be at most \(1-1/\sqrt3<t\), with an upper exclusive interval,
producing alternating relative-only marks between the opposite end
marks. Hence the other donor holds the complete gap remainder of
length \(1-t\), and its inverse is not on a true source side. Its
full pullback is consequently in \(S\cap D_i\) by the same
interior-seam argument.

The true source ray corresponding to the downward alignment goes
**toward the other nonremote**, not the remote. Indeed the opposite
alternative is exactly the seven points in
[the tangent-direction theorem, §1](remote_zero_corner_tangent_direction.md):
both full foreign bars and the \(1-t\) remainder have just been
verified, the same \(p\) belongs to all three squares, and the
source tip labels and full-side handedness are arbitrary in that
fixed two-angle certificate. Its use here does not presuppose
exclusive collars along the entire donor side.

## 2. The anchored unit-square certificate

Put
\[
 V=(0,h),\quad J=(-r,0),\quad N=(r,0),\qquad h=3^{1/4},\quad r=1/h ,
\]
where \(J,N\) are the donor and other nonremote tips. The aligned
bottom corner of the donor pulls back to \((t-r,0)\). Its full bar
is in \(D_i\), so its baseline endpoint is **exactly \(p\)**, by
the unique contact of \(D_i\) with this line. Write \(p=(w,0)\);
the donor bar is \([p,p+(0,1)]\), since it is perpendicular to the
baseline and cannot point out of the source triangle, and \(t=w+r\).

From \(p\) the two inward axes of \(D_i\) point strictly upwards.
The right-hand one is \(a=(\cos\theta,\sin\theta)\) with
\(0<\theta<\pi/2\); its perpendicular is \(b=(-\sin\theta,\cos\theta)\).
Thus \(D_i=p+[0,1]a+[0,1]b\). The endpoints of this parameter
range can safely be included. For the other nonremote write \(O\)
for the inverse upper-left corner, \(u\) for the inverse rightward
direction, \(n=\pm Ju\) for the inverse downward direction (quarter
turn in this formula). Its inverse square is \(D_b=O+[0,1]u+[0,1]n\).
The following purely geometric necessary conditions are impossible:
\[
 \begin{gathered}
 V,p,p+(0,1),O,O+u,O+(1-t)n\in D_i,\\
 p,p+(0,1),O,O+u,O+(1-t)n\in S,\qquad p,N\in D_b,\\
 t=w+r,\qquad 1/\sqrt3\le t\le1 .
 \end{gathered}
\]
In particular this test needs no conjecture about the badness of the
whole donor side, and no compulsory-cap area computation.

[Fixed checker da7410f8](https://github.com/tara-sooo/math/blob/da7410f888aa2c3e2a0c8c4865672baeb08afb6b/research/regular-polygon-dissection-wild-boundary/round-37/check_single_far_corner_two_bars.py)
uses the neighboring [fixed Bernstein routines 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py).
The only effective linear unknowns are \(w,O_x,O_y\). The two free
angles specify \(a,u\), with four quadrants and two choices of \(n\)
for the latter. Every displayed condition is a closed affine row for
fixed angles. The square tests are the two projections from its
indicated origin, the source tests are \(y\ge0,\ \pm\sqrt3x+y\le h\).
All are polynomial of bidegree at most \((2,2)\) after clearing one
positive rational half-angle denominator per angle. The code includes
a conservative rational lower bound \(t\ge0.577\), and the coordinates
are enclosed by \([-13,13]/16\) for each abscissa, \([0,22]/16\) for
\(O_y\). The imported \(40/2^{18}\) radical allowance suffices: the
only moving scalar offset error is \(<1/2^{18}\) in \(t\), and the
positions are in the true source triangle. All arithmetic and
Bernstein–Farkas certification use the [previously detailed enclosure](single_remote_must_hold_square_corner.md);
floating linear programming only suggests bounded integer multipliers.

Fixed readback output: quadrant, sign, (visited nodes, max combined
depth, certified leaves):
~~~
0 -1 675 14 338
0  1  33  7  17
1 -1 183 14  92
1  1  79  7  40
2 -1  37  7  19
2  1 259 12 130
3 -1  77  7  39
3  1 193 12  97
~~~
Every closed chart was discharged, including all quadrant endpoints.
This proves the announced exclusion of the two-full-side branch.
