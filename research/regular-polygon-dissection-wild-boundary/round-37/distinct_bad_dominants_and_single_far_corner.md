# Different dominant bad labels across tags; a single far square corner

## 1. Compact symmetry from two different dominant labels

In the source suppose \(B_i=B_j\cup B_k\); in the target suppose
\(f_jB_j=f_iB_i\cup f_kB_k\). Then, with \(g=f_j^{-1}f_i\),
\[
 B_i=B_j=:B,\qquad gB=B,\qquad f_iB_i=f_jB_j,\qquad
 B_k\subset B_i\cap B_j,\quad f_kB_k\subset f_iB_i\cap f_jB_j. \tag{1}
\]
Indeed \(gB_i\subset B_j\subset B_i\). An isometric self-embedding of
a compact metric space is onto: a point at positive distance \(\delta\)
from the compact image would have forward iterates pairwise separated
by at least \(\delta\). This proves equality at both inclusions. The
third material's entire bad locus is thus *simultaneously triple bad*
in either of its placements.

These hypotheses apply if in each placement the indicated dominant
label has disconnected physical rim trace. In fact the
[R14 lemma](../round-14/finite_contact_ledger.md) gives
\(P_{ab}\cap\operatorname{int}H\subset A_d\) for the other two labels
when \(r_d=2\) in host \(H\). If a point of \(P_{ab}\setminus A_d\)
lay on the rim, a small relative ball missing \(A_d\) would meet both
open colors, and could not be covered with no interior pair contact by
these two closed sets. Hence \(P_{ab}\subset A_d\). Every interior
seam is consequently in \(F_d\). At a good point of \(F_d\) the local
Jordan arc and the true rim form a locally finite embedded graph:
their intersection consists of finitely many intervals or points by
R14. Every other frontier there is contained in that graph. Each
open face is either entirely in or entirely outside a given closed
material, and regular closure recovers the latter from its open
faces. It follows that the other frontiers are locally good there
as well, including at a true vertex. Away from \(F_d\) there are
no inner seams and the true rim is locally polygonal. Thus the other
two bad sets are contained in \(B_d\); the reverse inclusion is
the usual two-bad-label rule.

In the surviving three-wild-core model each individual non-Jordan
frontier has a nondegenerate continuum in its closed bad locus.
Indeed a locally connected two-domain common frontier is Jordan by
the underlying reduction. At a failure of local connectedness take
infinitely many distinct components of a small closed ball in the
frontier approaching one point. Boundary bumping and a Hausdorff
sublimit give a nondegenerate continuum reaching the smaller sphere,
locally disconnected at each point in its interior portion; restrict
once more by boundary bumping. See the same component argument in
the [R34 triple-bad alternative](../round-34/genuine_triple_bad_dichotomy.md).
Thus (1) forces a nondegenerate continuum of genuine triple badness.
It does not say all three bad sets coincide.

More particularly, if \(B\) contains \(p\) and is contained in a
closed convex angle of opening \(\alpha<\pi\) based at \(p\), every
direct symmetry \(g\) in (1) is a finite rotation of order
\(n\le2\pi/(\pi-\alpha)\), including the trivial case. A translation
has a bounded orbit only when trivial. A nonidentity rotation about
\(p\) cannot preserve a nondegenerate compact subset of a strict
half-plane cone based there: the orbit of a different point is a
regular polygon about \(p\) or dense on its circle. For a different
rotation center the orbit of \(p\) itself is either dense on a
circle (its chords from \(p\) cannot fit in that angle, even after
closure) or has regular \(n\)-gon convex hull with interior angle
\(\pi-2\pi/n\) at \(p\). A reverse symmetry in (1) must be an actual
reflection, not a nontrivial glide, since its square has bounded
orbits.

## 2. Exactly one foreign corner, the one *far* from the remote apex

Assume in the equilateral triangle to square three-core model that
the unique remote \(i\) has a non-square-vertex apex and holds just
one actual square corner, its **far** corner \(c\) diagonally opposite
the apex tile. Then either

1. both nonremote labels actually contain the entire opposite unit
   sides between their respective pairs of square corners; or
2. \(g=f_j^{-1}f_i\) is a **pure reflection**, with (1), where \(j\)
   is the nonremote label sharing \(c\). In this case the nonremote
   label \(k\) still owns its entire opposite side exclusively.

This dichotomy is not an exclusion of the far-corner case. The sole
foreign corner adjacent to the near tile instead of opposite is a
different case.

Use the [remote tile and cap lemma](triangle_square_distinct_remote_corner_tiles.md).
The apex axis points strictly toward \(c\) in both coordinates after
a symmetry of the square. Its maximum at \(c\) is unique. A physical
opposite hit in the square reaches altitude \(h=3^{1/4}\), and every
point of the transported triangle including the actual \(c\) has
height at most \(h\). Thus \(p=f_i^{-1}c\) is the **unique** opposite
hit, and belongs to the closed triple \(K\): the end-label switch on
that side belongs to \(K\) by the [six-arm theorem](triangle_square_physical_source_arms.md).
The remote is bad at \(p\), so a second label is bad at \(c\).
Every square vertex needs a foreign owner, and each label has at most
two foreign corners, adjacent if two. There are at least five incidences
(count the additional bad owner at \(c\)) and at most \(1+2+2=5\).
The two nonremote pairs therefore form opposite dominoes, with \(c\)
the only shared mark. In this count any additional *own* apex mark on
another corner would give one of the nonremotes an opposite actual
pair, forbidden by the [actual domino theorem](actual_square_rim_dominoes.md).
Use target square coordinates \(c=(1,1)\), with the other corner of
its second owner \(j\) at \((0,1)\); \(k\) owns both bottom corners
exclusively. Its whole bottom side is exclusive by R14 (the complementary
rim arc meets the exclusive upper-left corner). Its inverse \(E\) is
a full source segment, both endpoints foreign, with relative interior
in \(\operatorname{int}S\). Indeed a full inverse-square side contained
in the true triangle rim would either be opposite the nonremote \(k\),
or contain the exclusive \(k\) tip at an endpoint. Interior points share
a second owner, and \(A_j\cap A_k=K\subset A_i\). Hence
\[
                           E\subset F_i\cap F_k.                \tag{2}
\]

If \(j\) covers all of its top side this is the first outcome.
Otherwise a missing point of its top side separates the two \(j\)
marks along the top; an exclusive \(k\) bottom corner breaks the
other route. Thus \(r'_j=2\) and the two placements have the
*different* dominant bad labels required in §1 (source \(r_i=2\)
by remoteness). Apply (1) with \(B\subset D_i=f_i^{-1}Q\) and
\(p\) a corner of \(D_i\). The cone has angle \(\pi/2\), so a
direct relative motion has order at most four. Identity would give
\(D_j=D_i\) containing two distinct source tips, farther apart
than the square diameter. It remains to exclude direct rotations
of orders 2, 3, 4 in this second branch.

## 3. Orbit and full-unit-bar tests for the direct alternatives

Set \(r=1/h\), \(V=(0,h), J=(-r,0), N=(r,0)\) for the three source
tips, respectively \(i,j,k\), and \(p=(x,0)\).
Write \(a=(\cos\theta,\sin\theta)\), \(b=(-\sin\theta,\cos\theta)\)
with \(0\le\theta\le\pi/2\). The two directions from the far corner
of \(D_i\) into that square are \(a,b\), possibly interchanged as
preimages of target left and down. Indeed the true triangle baseline
supports \(D_i\) exactly at \(p\): its inward normal in these source
coordinates points up and has positive projection on both directions.
So \(D_i=p+[0,1]a+[0,1]b\). Let \(D\) denote the orthogonal matrix
with those vectors as its two rows in the chosen order. Put
\[
 P=f_j^{-1}c,\quad O=f_k^{-1}(0,0),\quad
 E=[O,O+u],\quad n_k=\pm Ju
\]
(\(J\) in the final formula denotes quarter turn). For a candidate
rotation matrix \(T\) of order \(s\in\{2,3,4\}\), one has
\[
 g(x)=P+T(x-p),\quad f_i x=\mathbf1-D(x-p),\quad
 f_jx=\mathbf1-D T^\top(x-P),\quad
 f_kx=(u\cdot(x-O),\,n_k\cdot(x-O)).
\]
There is no missing translation: \(gp=P\). Use these closed necessary
conditions:
* \(V,p,P,O,O+u\in D_i\), and \(p,P,O,O+u,P+TD^\top(1,0)\in S\).
  Here \(P\in B\) by (1), and the last point is the actual upper-left
  corner for \(j\).
* \(J,p\in D_j\) and \(N,p\in D_k\). Include the compulsory true tip
  rays of lengths \(0.09,0.20,0.20\) at \(V,J,N\), as in the
  [single-remote zero-corner verifier](single_remote_must_hold_square_corner.md).
* \(g^d p\in S\cap D_i\) for \(0\le d<s\), since \(B\) is invariant.
* \(gE\subset S\). To see this last condition, \(f_iE\) lies in the
  remote frontier. Its relative interior is in \(\operatorname{int}Q\):
  otherwise the complete unit segment is exactly a square side and
  \(i\) would own both of its true corners. A second target owner
  there forces \(j\), since \(P'_{ik}\subset A'_j\). Close up at the
  two endpoints to get \(gE\subset F_j\).

When \(T=-I\) an additional support alternative is used. Either
\(gE\subset D_i\), or \(gE\) is on one of the incident source sides
\(JN,JV\) of \(j\); the opposite side is impossible by nonremoteness.
Indeed if its relative interior is in \(\operatorname{int}S\), it
must have a second owner and \(P_{jk}\subset A_i\) forces \(A_i\),
including the endpoints by closure.

In either supporting-line alternative let \(m\) point into \(S\)
normal to that line. **Necessarily \(m\cdot n_k\le0\).**
The direction \(u\) of \(E\) is parallel to the line since \(g\)
is a half-turn. Now \(P=g(p)\in S\) while \(g(O)\) is on the line,
so \(m\cdot(O-p)\ge0\). But \(p-O=\lambda u+\mu n_k\) with
\(0\le\lambda,\mu\le1\) as \(p\in D_k\).
If \(m\cdot n_k>0\), necessarily \(\mu=0\) and \(p\in E\).
For the horizontal line this would put the entire horizontal \(E\)
on the true baseline, already impossible by (2). For \(JV\), the
inward normal is \((\sqrt3,-1)\); the perpendicular unit vector
\(n_k\) with positive dot product with it has **negative** vertical
component. Since \(E\subset S\) and is nonhorizontal, \(p\in E\)
on the baseline would be one of its endpoints. It is then a pullback
of an *exclusive* bottom corner of \(k\), with a solid quadrant collar
along the ray \(n_k\). That ray leaves the source triangle immediately,
a contradiction. Thus the sign condition holds without taking a limit
at a possible alignment.

## 4. Complete finite rotation checks

[Fixed checker 15648c30](https://github.com/tara-sooo/math/blob/15648c30ea856bb65fffc3fa5ec958eed75c5331/research/regular-polygon-dissection-wild-boundary/round-37/check_far_corner_direct_domino.py)
imports the polynomial and exact integer bounding routines of the
[fixed Bernstein checker 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py).
For the fixed relative turn there are two continuous quadrant
half-angles (source square direction \(a\), direction \(u\)), two
orders of the remote axes, four quadrants of \(u\), and both inward
signs. This gives 16 charts for each of the five nonidentity
quarter-, third-, or half-turn matrices. The affine unknowns are
\(x,P_x,P_y,O_x,O_y\); the last two implementation columns are fixed
zero. The containing coordinate ranges are
\([-13,13]/16\) for each abscissa and \([0,22]/16\) for both
ordinates. The two angular denominators \(1+t^2,1+v^2\) each occur
to power at most one in every row. Endpoint tests suffice for each
closed segment inclusion. In the half-turn case the two supporting
equalities are each represented by both inequalities, together with
the justified normal sign.

The \(0,\pm1,\pm1/2\) turn entries are exact; the third-turn sine
uses \(\pm\lfloor F\sqrt3\rfloor/(2F)\), \(F=2^{18}\). This slightly
contracting matrix differs from the true turn in operator norm by
less than \(1/(2F)\). In the orbit recursion all true points lie in
\(S\), so their distances from \(p\) are \(<2\); each step adds less
than \(1/F\). There are at most three intermediate steps. The
remaining source and square coordinates and true normals are
approximated exactly as in the two-segment verifier; the \(40/F\)
relaxation on every row covers their errors, including the signed
normal dot products (unit vectors and normals of norm \(\le2\)).
For a candidate that does not satisfy a supporting-line alternative
no estimates for that alternative are required.

With the arbitrary-precision construction and dyadic integer
Bernstein–Farkas sign test of the imported checker, each run returned
columns (order, exponent, charts, angular boxes, certified leaves,
maximum depth):
~~~
2 1 16 1126 571 15
3 1 16  906 461  9
3 2 16  428 222  6
4 1 16 1176 596 12
4 3 16  264 140  6
~~~
Thus all 80 direct charts in the separated branch are excluded. No
restriction was placed on the third isometry's determinant, and a
pure reflection in (1) remains a distinct, unresolved alternative.
