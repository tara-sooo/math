# One-bank asymmetry along actual bad escaping rays

**Classical lemma, full-plane-dense research.** In the regularized exact three-core problem, use a D3 stationary germ law on an actual oriented affine-line orbit. Consider an escaping actual ray whose nonterminal states avoid full triple contact and true rims (the usual arclength-null exclusions apply when full triple contact has no straight intervals on the relevant carriers) and whose labels are all bad. At each nonterminal point the two actual edge labels are precisely the two closed owners. This note concerns these **actual escaping points**, not their limit sets.

At a generic regular true-side root the actual edge owner misses a whole outward open half-disk on the supporting line. Track this half-side by the orthogonal part of every actual move (reflections allowed). Then at every internal ray point there is a sufficiently small open half-disk of this tracked side which is full in exactly one closed owner's interior and absent from the other's closed set. The other half-side is genuinely shared: both owners have interior points approaching the center from it. In particular one owner accesses the point from an open half-disk, while, after another arclength-null seed exclusion, the other owner cannot access it. Positive-area supports of bad escaping limits can therefore have neither owner accessible without contradicting this asymmetry along the actual rays.

## 1. Exact transport and one-side clearance

The closed cores are closures of their interiors, the interiors are disjoint, and the host \(P\) is their union. In particular \(U_j\) is disjoint from every other closed core (otherwise a ball in \(U_j\) would meet its open interior). Consequently for distinct \(i,j,k\)
\[
       \mathbb R^2\setminus U_j
            =(\mathbb R^2\setminus\operatorname{int}P)\cup A_i\cup A_k .
\]
The nontrivial inclusion follows because an interior host point outside both other closed cores has a ball in the host missing them, and hence that entire ball lies in \(A_j\).

For a point \(x\) on an oriented line and its tracked open half-plane \(H^+(x,n)\), define an absent radius for \(A_i\) and a full radius for \(U_j\) by
\[
 \begin{split}
 D_i(x,n)&=\operatorname{dist}\bigl(x,A_i\cap H^+(x,n)\bigr),\\
 R_j(x,n)&=\operatorname{dist}\bigl(x,(\mathbb R^2\setminus U_j)\cap H^+(x,n)\bigr).
 \end{split}
\]
Use \(+\infty\) for an empty obstacle. The identity above gives the exact formula
\[
 R_j(x,n)=\min\{D_i(x,n),\
          \operatorname{dist}(x,A_k\cap H^+(x,n)),\
          \operatorname{dist}(x,(\mathbb R^2\setminus\operatorname{int}P)\cap H^+(x,n))\}.
\]
Thus at an interior pair-only contact an absent half-neighborhood of \(A_i\) gives a full half-neighborhood in \(U_j\), with radius lost only to the third closed owner or the exterior. Conversely a full half-neighborhood in \(U_j\) is absent from \(A_i\). The absent or full radius of the chosen actual moving label is transported exactly by its rigid motion when the half-side is moved by the orthogonal part. Starting at the outward empty half-side at the true support line, induct along the D3 word: congruences transport the absent/full status of the moving label, and switches exchange it. All required half-disk radii are positive at the corresponding pair-only points. No fixed lower bound for the full ray is asserted.

On a bad ray the opposite half-plane must have both owners accumulating the center with interior points. If one owner were absent there on a small half-disk, the other half would also be full in one owner. If both full halves lay in the same owner, the center would be an interior point of that core, impossible for an active frontier. If different, each frontier would be the separating straight arc locally, with no closed badness there. Regular closure lets one make the same argument if we know only absence of interior points on the open half-disk.

The full owner accesses the point by a short straight spoke. For the other owner any access arc, once in a small disk, must come from the opposite shared bank: the local straight segment is in its frontier and it has no interior on the full side. On each full straight carrier, away from its finitely many bank signature marks on compact subarcs, the R16 slit-bank theorem permits at most one access from each owner on a constant shared bank interval. There are countably many actual line states and countably many full carriers per such line, and one can exhaust their relative interiors by countably many compact subarcs. Thus the access exceptions and their actual pullbacks to the seed sides are arclength-null. After this exclusion, a generic actual bad escaping ray has **one accessible and one inaccessible owner at every internal vertex**.

## 2. Quantitative degeneration under R20 area domination

Suppose now the finite-angular projected-rank-at-most-two hypotheses of R20 hold on the actual affine orbit and a positive-mass measurable family of such bad rays escapes. For every \(\epsilon>0\) the average, over ray depth and the escaping germ measure, of visits with a full half-disk of radius at least \(\epsilon\) tends to zero.

To see this, tag each internal sampled state by its full owner and the tracked half-plane normal (the possible normals are finite, or use the compact direction circle). The set of bounded configurations \((P,i,x,n)\) such that \(x\in F_{P,i}\) and the closed radius-\(\epsilon\) half-disk is contained in \(A_{P,i}\) is closed. Its position projection is compact and planar-null: the relative open half-disk lies in \(U_i\), so the frontier at \(x\) has area density at most one half in small balls, incompatible with the density theorem for almost every point of a measurable frontier. A full radius \(\ge\epsilon\) implies this closed half-disk inclusion by closedness. Every time-averaged weak limit of the sampled positions is absolutely continuous by the R20 line sum domination. Portmanteau therefore makes the recorded average of such visits tend to zero; otherwise a subsequence with positive average would have an absolutely continuous limit charging that compact null projection. The same proof works on any positive measurable subfamily of escaping rays.

In particular almost every such ray has \(\liminf\) of its full half-opening radii zero (a positive-measure family staying eventually above some \(\epsilon>0\) would have positive average there). This does not mean the radii necessarily converge pointwise, or that the area-positive limiting support is accessible. It isolates precisely one local geometric feature that must be lost under the planar-area creation in R20. No proof here rules out this degeneration.

### Record minima and an individual third-owner fence

In the radius recursion above, a full-to-absent switch does not decrease the applicable opening radius. At an absent-to-full switch the new opening is at least the minimum of the incoming opening and the half-side clearance to the third tag and to the host exterior. Thus if these clearances have a uniform lower bound \(\delta>0\), the propagated openings retain the minimum of \(\delta\) and the initial radius. Equivalently a degenerating forced sequence of opening radii needs a subsequence of third-tag or host exterior clearances tending to zero. By compactness and the two current closed incidences, the first type has a full-triple limit; the second has a true-rim limit. The half-side distance (not the whole-plane distance at the vertex) is what is needed. Even at an individual triple vertex the two selected owner's switch can be fenced if the third tag misses the tracked open half-neighborhood with positive clearance. This says nothing about arbitrary triple vertices where that clearance vanishes.
