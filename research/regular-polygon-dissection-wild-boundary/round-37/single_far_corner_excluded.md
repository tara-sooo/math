# A remote with just one actual square corner cannot own the far corner

**Theorem.** Suppose a triangle–square three-core witness has a unique
remote material \(i\), its own apex is not a square corner, and \(i\)
owns just one actual (foreign) square corner. That corner must be
**adjacent to the near tile**. In particular the far-corner pure
reflection left open in the [two-dominant-label analysis](distinct_bad_dominants_and_single_far_corner.md)
is impossible as well. This is an exclusion for **all** isometries
in this incidence class, not just the direct, finite-angle, or
two-actually-full-edge charts. It does not eliminate a lone adjacent
corner, a remote owning a different number of corners, or the full
triangle–square problem.

## The pointwise corner gate

Put \(P_{jk}=A_j\cap A_k=K\subset A_i\), as follows from one actual
opposite-edge hit by \(i\). Then for either other label \(a=j,k\),
\[
 y\text{ an actual square corner for }a,\quad y\ne f_a(v_a)
       \quad\Longrightarrow\quad f_a^{-1}y\in A_i.                 \tag{1}
\]
Indeed if \(x=f_a^{-1}y\notin A_i\), take a small ball missing that
closed set. Its intersection with the source triangle is connected and
is covered by the two remaining closed, mutually disjoint materials
there. Since \(x\in A_a\), this whole neighborhood relative to the
triangle lies in \(A_a\). The point \(x\) is not a true triangle
vertex: an actual true vertex could only be the material's own exclusive
apex. Thus a full disk or an ordinary true-rim half-disk at \(x\) would
be sent into the closed \(90^\circ\) square quadrant at \(y\), which
is impossible. No accessibility, boundary measure, or Jordan assumption
is involved. In particular (1) does not require \(y\) to be exclusive.

Consequently, if \(a\) has two foreign adjacent square marks, the
two ends of its inverse unit side lie in the **actual** remote \(A_i\).
The entire *geometric* segment between them is in the **convex**
intersection \(S\cap D_i\), where \(D_i=f_i^{-1}Q\). Its interior
has **not** thereby been proved to lie in either actual core. The
subsequent geometric hook tests need only this weaker conclusion.

## Application to the far corner

Suppose the sole corner is the far one \(c\). The positive inward
bisector has its unique maximum on the square at \(c\), and the actual
opposite hit attains the triangle altitude. It follows that
\(p=f_i^{-1}c\) is the unique point of \(D_i\) on the true source
baseline opposite \(v_i\). It is genuinely bad for \(i\); thus \(c\)
has a second, foreign, bad owner. Each square true corner has a foreign
owner. The resulting five foreign incidences saturate \(1+2+2\);
each nonremote owns an adjacent pair and their pairs are opposite,
as in [the far-corner count, §2](distinct_bad_dominants_and_single_far_corner.md).
All four corner preimages in these two marked pairs are in \(S\cap
D_i\) by (1). For the nonremote that shares \(c\), this includes its
*other* true square corner even if its intervening top side is not
actually covered.

The true exclusive rim locus of \(i\) misses every square corner,
including \(c\), and is empty or a single open arc. Therefore at
least one of the two gap sides between the opposing marked pairs
has no exclusive \(i\) point. This does **not** require actual
coverage of the two marked sides. The two nonremotes cover that
whole gap and are relatively exclusive of each other at its two
ends, even at \(c\). The gap thus has the actual one-switch
decomposition of [the anchored-hook proof, §1](single_far_corner_no_opposing_full_bars.md).
In particular one nonremote owns a perpendicular closed wing of length
at least \(1/2\). Its two marked side endpoints give a geometric
full unit bar in \(S\cap D_i\), by (1). If the wing is not on a
source supporting line, its relative interior is a physical inward-host
seam in \(A_i\), and closedness gives the entire half-unit wing in
\(S\cap D_i\). This is the impossible [geometric half-unit hook](remote_zero_corner_forces_true_tangency.md).
So that donor must be tangent to the gap at an ordinary true tip
landing. The other donor cannot be tangent to the same gap (the
two obligatory near-root exclusive subarcs would alternate between
the opposite relative-only endpoints). It covers the full gap
remainder beyond the aligned donor's tip. The nonaligned remainder
therefore has its inverse in \(S\cap D_i\), while the other donor's
two marked endpoints are in the same set by (1).

At this point all inputs of the seven-point [reverse-alignment
certificate](remote_zero_corner_tangent_direction.md) hold: the
two geometric bars, the actual gap remainder, the two source
donor tips in their respective squares, and the common true switch
\(p\) on the side opposite \(v_i\). Its geometric part makes no
hypothesis on whether the full square sides are physical intervals.
The long donor must therefore point along the common nonremote source
baseline. Its aligned corner's inverse is in \(D_i\) by (1), hence
is exactly \(p\). The other endpoint of its unit side is \(p+(0,1)\)
in the source orientation used in the [anchored certificate, §2](single_far_corner_no_opposing_full_bars.md).
All geometric conditions there now hold verbatim. The immutable
[three-linear-variable, two-angle checker da7410f8](https://github.com/tara-sooo/math/blob/da7410f888aa2c3e2a0c8c4865672baeb08afb6b/research/regular-polygon-dissection-wild-boundary/round-37/check_single_far_corner_two_bars.py)
rules them out on all 8 closed charts (1,536 visited boxes,
772 certified leaves, maximum combined depth 14). The sums and
each complete binary tree can also be read off the preceding paper.
This proves the theorem without assuming the upper-side fullness that
was used in the first application of that same exact certificate.

For the other possibility of a **shared single adjacent** corner
whose second owner is also foreign (in particular, if no apex lands
on any true square corner), the same five-corner count and pointwise gate still give opposing
pairs of marks, the actual gap switch, and a nonremote tangent
along the other nonremote's true baseline. This is a necessary
reduction, not an exclusion: the baseline section of \(D_i\) is no
longer forced to be a singleton, so the far-anchored contradiction
cannot be carried over. If the single adjacent corner is exclusive,
the incidence count need not yield opposing doubles at all. The same
caution applies when its only extra owner is that material’s own apex.
The far-corner proof above already forces this extra owner to be bad
and hence foreign.
