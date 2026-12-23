# Three strictly interior triangle-tip images force all actual opposite-side hits to vanish

**Theorem (actual connected cores).** In a hypothetical three-core dissection from an equilateral triangle to an equal-area square, if all three true triangle tips land strictly inside the square, then no closed triangle core meets its own opposite side. Equivalently, if a core *actually* reaches its opposite triangle side, some tip lands on the true square boundary. The conclusion is about a true material, not its containing inverse square. All isometries, including mirrors, are allowed. The no-remote regime is not excluded.

Here is a two-half-edge argument that finishes the remaining two-corner chart without any classification of the relative motions. The topology used below is valid for the original regularized connected open interiors and their closed cores, not merely for Jordan pieces.

## 1. The last incidence chart

Use the [previous top-domino theorem and its stated dependencies](interior_tips_single_remote_requires_west_and_far.md). With all three tips strictly interior, assuming any remote occurs, there is exactly one, denoted \(i\), and the only remaining lists at the four **true** square corners are
\[
      O=(0,0):Z,\quad C=(0,1):Z,\quad c=(1,0):i,\quad F=(1,1): i,W .
\]
Here \(Z,W\) are the lower/upper nonremote triangle tips in the forward placement of \(i\). The far corner \(F\) is genuinely shared and may be bad. In more detail, [two remotes are impossible](triangle_square_at_most_one_opposite_contact.md), [a remote must own a true corner](single_remote_must_hold_square_corner.md), a sole far or sole adjacent mark has been excluded under the stated hypotheses, and opposite square marks cannot both belong to one label. Its near mark \(O\) is outside the true forward triangle of \(i\) since its apex is strictly inside and both incident rays point to the right (in these coordinates). Thus the last case has two marks \(c,F\). The previous direct/reflected top-domino exclusion leaves precisely the table above.

## 2. Two geometric holes, and one actual hook

Write \(Y=(x,y)\) for the true image of the tip of \(i\). The [adjacent cap calculations, §§2–3](single_remote_bad_continuum_and_corner_transfer.md) place the inward axis at \(25^\circ<\phi<30^\circ\) from the positive horizontal, with \(0<x<.059,\ 0<y<.13\). Equality at \(30^\circ\) would force \(y=0\) because \(c\) lies in its true triangle. The lower incident ray enters the bottom at \((s,0)\). Since the **far mark also belongs to the remote**, the same cap-area inequality gives \(s>1/2\). In particular the entire bottom half-unit
\[
                       I_0=[O,(1/2,0)]
\]
is absent from the true forward triangle \(f_iS\). On the top, any point \((X,1)\) of that triangle must obey the *upper* incident-ray inequality
\[
 X\ \ge x+(1-y)\cot(\phi+30^\circ)
       > \frac{87}{100\sqrt3} > \frac12 .
\]
The last comparison is exact: \(174^2>3\cdot100^2\). Thus the full top half-unit \(I_1=[C,(1/2,1)]\) is absent as well. This test does not rely on whether the forward true triangle actually reaches the corresponding ray line before its true boundary. If it does not, there are only fewer admissible points.

The open **exclusive** rim trace of \(W\), meaning the rim points with \(W\) as their sole actual owner, is empty or a single open arc by the [finite-contact ledger](../round-14/finite_contact_ledger.md). It misses \(O\) and \(c\), since neither corner has this owner. Those two points separate the open bottom from the open top in the rim circle. Hence \(W\) cannot have an exclusive point on both \(I_0\) and \(I_1\); at their west endpoints the owner is \(Z\). On both half-units \(i\) is geometrically impossible. It follows pointwise that **one whole closed half-unit belongs to \(Z\)**: otherwise each would have a point without \(Z\), which would be exclusive to \(W\) on each. This inference allows shared contacts and neither supposes that the exclusive locus of \(W\) is closed nor assumes that \(F\) is accessible.

The whole west side \([O,C]\) is genuinely in \(A'_Z\) as well. For example, the unique connected exclusive-rim arc for \(Z\) contains \(O,C\) but not \(c\) or \(F\), so must contain the short intervening west side. Alternatively the missing-\(Z\) crosscut used in the preceding paper applies using an anchor of the other owner when available. The arc argument on its own suffices here. Consequently \(Z\) owns a unit side and a **perpendicular half-unit** at one of its endpoints.

## 3. Contradiction from the fixed-source hook

Let \(G_Z=f_Z^{-1}\) and \(D_i=f_i^{-1}Q\), \(D_Z=G_ZQ\). The three endpoints of the resulting hook pull back into \(S\cap D_i\). For the positive-length square-rim segments just proved to belong to \(Z\), their inverses are in its source frontier. If a full pullback supporting line were a true triangle-side line, it could not be the side opposite the true \(Z\)-tip by nonremoteness. On either incident side the line contains that tip, so its image tip, which is in the unit square, would be on the square boundary, contrary to strict interiority. Thus the segment interiors are in \(\operatorname{int}S\). Every such frontier point belongs to \(A_i\): it has another closed owner, and \(A_Z\cap A_W\subset A_i\) by [the one-remote identity](triangle_square_physical_source_arms.md). Closedness supplies the segment ends. Only this argument, not convexity of \(A_i\), is used for the half-wing.

Finally \(D_i\) contains the remote tip and a true switch \(p\) on the opposite side, and \(D_Z\) contains its own nonremote tip and that **same** \(p\), by the [true source arm theorem](triangle_square_physical_source_arms.md). These are precisely the hypotheses of the [absolute half-unit hook obstruction, §1](remote_zero_corner_forces_true_tangency.md), a fixed two-angle certificate for freely positioned squares. The implication of its geometric lemma does **not** assume the remote has zero square corners. It forbids the three inverse hook endpoints in \(S\cap D_i\), giving the contradiction. Its [immutable checker](https://github.com/tara-sooo/math/blob/dbce12a71d228ff056373bf8543e02b93a61eb7f/research/regular-polygon-dissection-wild-boundary/round-37/check_remote_half_unit_hook.py) covers both signs and all quadrants. No new numerical search is used in this final chart.

**Scope of the shortcut.** Given the four actual lists in §1 and a remote interior apex, the double-half-unit argument itself needs only that the lower \(Z\)-apex is not tangent to its owned half-wing's supporting line (foreign-corner endpoints already satisfy the pointwise gate). In particular the method identifies a compulsory lower tangency if one tries to evade the hook with the same lists but a non-interior tip. The full theorem proved here assumes all three interior to make the earlier top-domino elimination applicable. It does not rule out zero-remote witnesses, all instances with a boundary tip, other pairs of polygons, or complete the main problem.