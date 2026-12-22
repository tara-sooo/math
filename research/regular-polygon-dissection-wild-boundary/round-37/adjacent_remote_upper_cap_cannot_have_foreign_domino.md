# A remote square with an adjacent geometric corner forbids a foreign domino at the opposite cap

**One-remote equilateral-triangle–square result; reflections allowed.** Give the target square coordinates \(O=(0,0),c=(1,0),F=(1,1),C=(0,1)\), with \(O\) the near apex tile of the unique actual remote \(i\). Suppose \(c\) belongs even just to the image **triangle** \(f_i S\), and let \(W\) be the *upper* of the other triangle tips in these coordinates. Then **the material with tip \(W\) cannot own two foreign true square vertices**. “Upper” is the tip on the upper of the two incident rays, not an assumed square orientation for its own material. The other nonremote is the one with the two compulsory caps on the bottom and right when \(i\) actually owns \(c\), in [the adjacent cap analysis](single_remote_bad_continuum_and_corner_transfer.md). Interchanging the coordinates interchanges the adjacent corners and the corresponding two nonremotes. The assertion does not require that \(i\) owns \(c\), that its apex misses every square vertex, or that the cap contacts are fully owned arcs. It does not rule out a lone foreign vertex at \(W\).

## Four-variable geometric lemma

In **source** coordinates let \(h=3^{1/4}\), \(r=1/h\) and
\[
   S=\operatorname{conv}\{V=(0,h), W=(-r,0), Z=(r,0)\}.
\]
Choose a unit vector \(a=(\cos\phi,\sin\phi)\) with \(0\le\phi\le\pi/2\), \(b=(-\sin\phi,\cos\phi)\), and let \(D=O_*+[0,1]a+[0,1]b\) be a unit square with \(O_*=d a+e b\). Let \(u\) be any unit vector, \(n\) either unit perpendicular to \(u\), and \(D'=P+[0,1]u+[0,1]n\). The following weak closed requirements are incompatible:
\[
 \begin{split}
 &V\in D,\qquad (O_*)_y\le0,\qquad O_*+a\in S,\\
 &P,\ P+u\in S\cap D,\qquad W\in D'.                         \tag{1}
 \end{split}
\]
Here the square only reaches the *supporting line* of the baseline. The point \(P\) need not have prescribed coordinates, neither corner of the bar need be accessible, and no common switch in \(D'\) is required.

The [fixed integer proof 1f5572cb](https://github.com/tara-sooo/math/blob/1f5572cb97134e23b6c571218c62b4fbc4dd8209/research/regular-polygon-dissection-wild-boundary/round-37/check_upper_cap_no_foreign_domino.py) contains precisely the inequalities (1), and imports the [fixed positive-denominator Bernstein routines 1da37ddf](https://github.com/tara-sooo/math/blob/1da37ddf68e006e1948abb351a72c95f725d0de6/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_zero_corner_bad_segments.py). There are four affine variables \(P_x,P_y,d,e\). Since \(P\in S\), they have bounds \(-13/16\le P_x\le13/16\), \(0\le P_y\le22/16\); \(V\in D\) and \(|V|<2\) give \(-3\le d,e\le3\). One entire quadrant for \(a\) and four for \(u\), with both signs of \(n\), cover every unit square under consideration. The two half-angle substitutions have positive denominators and degree at most two in each variable. Removing an angular subinterval based on the earlier \(25^\circ\) estimate is unnecessary.

The [previous interval proof](single_remote_must_hold_square_corner.md) gives the downward-rounded Bernstein matrices and integer Farkas test. Here the only input constants with radical floors at \(F=2^{18}\) are \(h,r,\sqrt3\); each source candidate subjected to the host test lies in \(S\), of radius less than two, so the allowance \(40/F\) is conservative. The four coordinates above give the absolute affine bounds \(1,2,3,3\); the other helper variables are identically zero. No floating infeasibility decision is used. The fixed replay (rows \(q=0,1,2,3\); columns the two signs; entries visited nodes/max depth/leaves) is
~~~
     minus          plus
0  189/11/95      339/13/170
1   37/ 7/19      467/17/234
2  411/13/206     231/11/116
3  461/17/231      49/ 7/ 25
~~~
All 2,184 nodes and 1,096 certified leaves cover the eight full closed charts.

## Why the lemma applies to the opposite cap

Take \(D=f_i^{-1}Q\) in source coordinates with \(V\) its remote tip. Its far corner is the one of least ordinate, \(O_*\), because some baseline point and \(V\) lie in \(D\) with vertical difference \(h>1\). In the two ascending axes the vertical increase forces strictly positive changes in both projections: otherwise it is at most one. Each change has magnitude at least \(\sqrt{h^2-1}>.85\), so these projections also identify the marked near and far corner tiles, without ambiguity. In particular \((O_*)_y\le0\). If necessary mirror the whole source about its vertical axis so that the adjacent tested square vertex has preimage \(O_*+a\), not \(O_*+b\). Reflections of the target or of the individual other materials are unrestricted.

In the target coordinates of the theorem an explicit source-to-remote-square chart is
\[
   x\longmapsto (1+e-b\cdot x,\ 1+d-a\cdot x).
\]
The near (upper) source square corner maps to \((0,0)\), and \(O_*+a\) to \((1,0)\). The image inward angle bisector at \(V\) has direction \((\cos\phi,\sin\phi)\); the true ray \(VZ\) makes angle \(\phi-30^\circ\), and \(VW\) angle \(\phi+30^\circ\). Thus \(W\) is exactly the upper source tip as stated. Membership \(c\in f_iS\) is exactly \(O_*+a\in S\).

If the nonremote with tip \(W\) held two foreign square vertices, they would be adjacent by the square's four-mark lemma. Write their inverse corners under this nonremote motion as \(P,P+u\), its inverse unit square as \(D'\); then \(W\in D'\). The [pointwise foreign-corner gate](single_far_corner_excluded.md) puts **both endpoints** in the actual \(A_i\): if the inverse point missed \(A_i\) its small relative source neighborhood would be filled by its one remaining owner because \(A_j\cap A_k\subset A_i\), and a full or half disk cannot fit in a square corner. Thus \(P,P+u\in S\cap D\). The lemma proves the claimed contradiction. In particular two nonremote foreign dominoes force **both geometric adjacent square corners** outside \(f_iS\), independently of which actual square corners the remote owns.

## Incidence consequences

* Suppose the remote holds exactly one **foreign** square vertex, the adjacent \(c\). Four true square vertices need foreign owners. With upper capacity at most one, the only possible foreign-incidence counts are remote one, lower two, upper one, with **no repeated foreign mark anywhere**. The other corners are \(O,F,C\). Since \(O,F\) are opposite they are held by different nonremotes; \(C\) belongs to the lower material together with either \(O\) or \(F\). A further shared point that is its owner's **own** apex is not counted as foreign. If no apex is a square vertex, all four listed vertex assignments are completely exclusive. In particular the earlier [shared-adjacent exclusion](single_adjacent_corner_no_second_foreign.md) is recovered without using any actual gap tangency.
* If the remote holds both \(c,F\) as foreign vertices, \(F\) is at its unique baseline hit, which is bad. Consequently \(F\) has a second foreign owner. The same capacities now give exactly five incidences, with the **sole duplicated foreign mark at \(F\)**; \(c\) has no second foreign owner. Again the two lower marks are \(C\) and one of \(O,F\); the upper material holds the other. This does not exclude the two-corner case. It does distinguish mere ownership from geometric inclusion, and does not assume that a marked domino is an exclusive unit side.