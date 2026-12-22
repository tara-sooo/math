# A unique opposite-edge hitter must actually hold a square corner

**Theorem.** Let the three regularized connected-open-interior cores realize
an area-one equilateral triangle to unit square dissection, with arbitrary
compact original pieces and arbitrary Euclidean motions. Suppose exactly
one triangle core \(i\) meets its own opposite true triangle edge. Then
\(f_i A_i\) contains at least one true vertex of the square.

"Contains" refers to real material, not only the enclosing transported
triangle. The vertex could be the material's own transported triangle
tip, or a foreign square corner. This result does not eliminate a single
opposite-edge hitter owning a corner, the zero-hitter case, or all
triangle–square dissections.

## 1. Two genuinely bad unit intervals

Suppose to the contrary that this unique remote \(i\) holds no true
square corner. By the [zero-corner unit hook](remote_zero_corner_forces_true_tangency.md)
and [forced tangent direction](remote_zero_corner_tangent_direction.md),
choose the following source/target coordinates:
\[
 h=3^{1/4},\ r=1/h,\quad V=(0,h),\ J=(-r,0),\ N=(r,0),\qquad Q=[0,1]^2 .
\]
The remote tip is \(V\); the other two tips are \(J,N\) for materials
\(j,k\). Color \(j\) owns the bottom square side and \(k\) the top square
side exclusively. On the left gap the tangent tip \(f_jJ=(0,t)\) points
down the gap toward the bottom-left corner along the source \(JN\)
direction. In particular \(1/\sqrt3\le t\le 1\), and
\[
 E(s)=(t-r,s),\quad 0\le s\le1,\qquad f_j(x,y)=(y,t-r-x).
\]
The **whole closed unit interval \(E\)** is contained in the actual
triple continuum \(K=A_i\cap A_j\cap A_k\). The right gap has an open
actual remote-exclusive interval. These are stronger than a geometric
intersection with the enclosing unit squares.

Write \(D_l=f_l^{-1}Q\). By the single-remote
[bad continuum theorem](single_remote_bad_continuum_and_corner_transfer.md),
\(K\subset B_i\), with \(B_i\) the intrinsic closed bad frontier of the
remote. The material \(j\) is good on all of \(E\), including its
endpoints, by its exclusive bottom edge and both square corner collars.
At each bad site there is a second bad label (the local two-or-more
rule; see [six bad contacts](six_bad_contacts_and_tame_rim_cuts.md)).
It follows that
\[
                    E\subset B_i\cap B_k.                 \tag{1}
\]
All source bad sites belong to \(A_i\subset D_i\): on the interior
every shared site is in \(A_i\) since \(A_j\cap A_k=K\);
on the rim a bad site requires two bad owners and the same argument
applies. In fact \(B_i=B_j\cup B_k\) on the triangle: if a bad point of
\(j\) or \(k\) were outside \(B_i\), the other nonremote would have
to be bad there, putting it in \(K\subset B_i\).

For a potential bad label \(l\) in the target put
\[
                   C_l=Q\cap f_l(S\cap D_i).
\]
These are compact convex sets (possibly empty). They contain all
respective target bad sites. Thus
\[
 f_iE\subset C_j\cup C_k,\qquad f_kE\subset C_i\cup C_j.     \tag{2}
\]
This is a necessary **full-segment** test, not just testing the two
endpoints. If two closed intervals (including singleton or empty
intervals) cover \([0,1]\), either one covers the whole, or after an
exchange there is \(s_*\) belonging to both with the left end in one
interval and the right end in the other. Apply this to the preimages
of the two convex masks along each unit segment. Each of the two
covers (2) has four possible cases, with its own switch parameter.

There are two separate ways to complete the obstruction:
* **True right gap:** Let \(X\) denote the first square coordinate.
  Since \(f_iV\in Q\) and \(f_i S\) meets \(\{X=1\}\) along a
  nondegenerate interval, \(\max(X(f_iJ),X(f_iN))\ge1\).
  If both were less than one, affine convexity would leave at most
  the single tip \(f_iV\) on that line.
* **Bad inverse word without the right gap:** From any \(x\in B_i\),
  \(f_i x\) has a bad partner \(l=j\) or \(k\), and the corresponding
  source site \(f_l^{-1}f_i x\) is in \(B_l\subset B_i\).
  Starting at \(E(3/4)\), this gives a word of length three in the two
  maps \(f_l^{-1}f_i\). Each of its successive sites must lie in
  \(S\cap D_i\). Repetitions are permitted. We use none of the
  right-gap inequalities in this second run.

## 2. Seven linear unknowns at two free angles

Let \(P=f_k^{-1}(0,1)\), let \(u\) be the preimage unit right vector
along the top edge, and let \(n\) be the preimage unit downward
vector. The two signs for \(n=\pm Ju\) are allowed (here \(J\) denotes
a quarter turn only in this formula). Then, with \(Y=f_i V\in Q\),
\[
 f_k x=(u\cdot(x-P),\,1-n\cdot(x-P)),\qquad
 f_i x=Y+R_i(x-V),\quad R_i\in O(2).
\]
Include the following necessary geometric facts from the two unit-hook
papers:
\[
 V,E(0),E(1),P,P+u,P+(1-t)n\ \in S\cap D_i,\qquad
 N,E(0),E(1)\ \in D_k.                                      \tag{3}
\]
Indeed the entire top side and its upper-left gap continuation of
length \(1-t\) give the last three source sites in the first list.
Also require the two tip rays at distance \(0.09\) from \(V\), and
at distance \(0.20\) from each of \(J,N\), to be in their respective
inverse unit squares. The first bound follows from the triangle side
length \(2/h\) exceeding the square diameter by \(>0.10\). The other
two follow from the [one-remote compulsory caps](remote_caps_and_actual_unit_triple_bar.md),
whose forced radius is \(>0.215\). These are finite real necessities,
not a uniform collar assumption at an arbitrary bad point.

For fixed angles and handedness, the unknown real coordinates are
\((P_x,P_y,t,Y_x,Y_y,s_0,s_1)\), where the last two are the switches
in (2). They enter every row affinely. Their enclosing coordinate
box is
\[
 [-13/16,13/16]\times[0,22/16]\times[9/16,1]\times[0,1]^4.
\]
For involved sources use \(y\ge0,\ \pm\sqrt3 x+y\le h\). Membership
in \(D_l\) is the four coordinate tests on \(f_lx\). In checking
\(C_i\) it suffices to test \(f_i^{-1}z\in S\) since both original
bad image segments lie in \(Q\) already. In the default test, which
of \(J,N\) maximizes \(X(f_i\cdot)\) depends only on the quadrant
of the first row direction of \(R_i\).

## 3. Exact joint angular certificate

[Fixed checker, 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py).
No floating answer of a solver is taken as a proof.

In each quadrant use the rational unit vector
\[
            d(a)=((1-a^2)/(1+a^2),\,2a/(1+a^2)),\quad 0\le a\le1.
\]
The first row of \(R_i\) and the direction \(u\) have independent
parameters \(a,b\); each has four choices of quadrant and an
independent sign for the perpendicular row. All 64 charts, and all
16 cover orders inside each, are used. For the second test all eight
words of length three are also included. Clearing the common positive
denominator \((1+a^2)^p(1+b^2)^q\), the maximal degree pair is
\((2p,2q)=(4,2)\) in the first test, \((8,6)\) in the second. For
example the final \(D_i\) test of a length-three word uses four
remote rotations and at most three \(k\) rotations. This clearing
is done explicitly on polynomial arrays; it is not interpolation
from numerical samples.

**Radicals.** With \(F=2^{18}\) replace \(h,r,\sqrt3\) by their
lower integer multiples of \(1/F\). Each has error less than
\(1/F\). The affine maps themselves are exact rotations/reflections
for the given rational angle functions. In a map \(f_i\) or its
inverse the error from the distinguished source tip \(V\) is at most
\(1/F\); \(f_j^{\pm1}\) contributes at most \(1/F\) from \(r\);
\(f_k^{\pm1}\) has no radical error. Each use of a map thus adds at
most \(1/F\) in Euclidean norm. \(E(s)\) starts with error \(<1/F\).
A three-step inverse path followed by the last \(f_i\) test therefore
has position error at most \(8/F\); the first test is shorter. The
rational sub-ray endpoints for the tip tests have initial position
error \(<4/F\), including the tip and coordinate truncations, and
undergo only one rigid map. For a host test the exact terminal point
is in \(S\), so its abscissa has absolute value \(<1\); replacing
the source normal and \(h\) and using the preceding position errors
costs \(<20/F\). Thus subtracting \(40/F\) from **each** inequality
before clearing denominators is a safe relaxation. The rounded
lower \(t\)-bound is relaxed even before this subtraction.

**Integer enclosure of all angles.** The code forms every polynomial
coefficient with arbitrary-precision integer arithmetic up to
conversion to a checked fixed-point representation. In one coordinate,
for a power polynomial \(\sum c_k t^k\) the Bernstein controls of
degree \(d\) are \(\sum_{k\le i}c_k\binom ik/\binom dk\). Apply this
in both coordinates, flooring at each conversion. The first flooring
costs \(<1\) in row units \(F^2\). Because each entry of the next
change-of-basis matrix lies in \([0,1]\), after both conversions the
cost is \(<d_b+2\le8\) in those units. When stored at scale
\(H=2^{23}\), the net error per coefficient is below 2 integer units.
At each dyadic bisection, de Casteljau averaging with downward integer
rounding adds at most \(d\) units. At independent depths \(k,l\)
each true child coefficient consequently differs from the stored one
by at most \(\eta=2+2pk+2ql\).

SciPy proposes nonnegative multipliers \(\lambda\); the checker
rounds them, rejects invalid suggestions, and only uses integers
with sum at most 1,000,020. For each Bernstein index take the
weighted row, minimize its affine expression over the displayed
seven-coordinate interval by choosing its lower or upper endpoint
according to sign, and round the result **down**. A certificate is
accepted only if the least of these lower bounds is strictly greater
than \(\eta(1+\sum_a W_a)\sum\lambda\), where \(W=(1,2,1,1,1,1,1)\)
bounds the absolute unknowns. The Bernstein basis is nonnegative
and sums to one at every point of the cell. Thus the actual weighted
sum of relaxed inequalities is strictly positive everywhere, while
a feasible realization would make every summand nonpositive.
The stored coefficients have absolute value below \(10^{11}\), checked
before conversion; all later integer products and sums are below
signed 64-bit range (in particular the multiplier sums bound each
coefficient of their combination by \(1.00002\cdot10^{17}\)).
No unresolved branch is silently dropped: infeasible base families
and full cover or word branches can be deleted only by this sign test,
and a surviving branch at the depth limit raises an exception.

The default check gave 64 charts, 3,386 angular boxes, 1,725 certified
leaves, maximum combined depth 15. Separately, omitting the right-gap
test and invoking `--words` gave 64 charts, 6,158 angular boxes, 3,111
leaves, maximum combined depth 20. The shared angular boundaries are
included. Either computation proves the stated contradiction. The
reason this can constrain arbitrary compact pieces is (1)–(2) and
the preceding actual-rim topology, not an assumption that their
boundaries have finite length, finite perimeter, or zero area.
