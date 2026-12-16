# Finite full triple contact is impossible in the transcendental direct lanes

**Paper exclusion of a conditional lane, not the general theorem.** Take distinct equal-area regular polygon hosts in the all-three-wild exact model. Suppose both complete closed triple contacts are finite, all actual moves are direct, and their rotation subgroup is torsion-free. Assume one of the two transcendental motion-field hypotheses of [Round 18](../round-18/transcendental_direct_angle_charge.md): two algebraically independent unit rotation multipliers, or the indicated purely one-transcendental-unit rotation field. Then **no such three-core dissection exists**, for any two different side counts and any orientations of the hosts. This includes square against dodecagon and does not impose any condition on the area of the frontiers, mismatch capacity, or the rank of the translation subgroup.

Normalize one actual move to the identity, the center of a nonidentity rotation to zero, and the other generator's offset to \(v>0\) real. If there is no nonzero offset, the common-center obstruction already applies. Let \(K_{\rm rot}\) denote the complex field of the rotation multipliers (distinct from the geometric triple sets). As in Round 18,
\[
             \Lambda\subset vK_{\rm rot},\qquad
             \overline{K_{\rm rot}}^{\,\mathrm{conj}}=K_{\rm rot},\qquad
             K_{\rm rot}\cap\overline{\mathbb Q}=\mathbb Q.
\]
The real coordinates of \(K_{\rm rot}\) are in a purely transcendental real rational function field \(\mathbb Q(\mathbf u)\) by the Cayley formulas. In particular any nonidentity actual rotation multiplier \(\alpha\) is transcendental, so \(\alpha+\alpha^{-1}\) is irrational and \(\alpha-\alpha^{-1}\) is a nonzero pure imaginary number. The actual translation group is closed under sums and conjugation by the actual isometries, so both \(\alpha+\alpha^{-1}\) and \(\alpha-\alpha^{-1}\) act on it by multiplication.

## 1. Most tangent directions cannot carry an actual translation

Call an unoriented direction present if \(\Lambda\) contains a nonzero vector parallel to it. If present, its exact subgroup of parallel translations is nondiscrete: for one such vector \(\lambda\), it also contains \((\alpha+\alpha^{-1})\lambda\), an irrational real multiple, and their integer span is dense in that line. The perpendicular direction is also present by multiplication by \(\alpha-\alpha^{-1}\). We call a direction absent if its exact tangential translation subgroup is zero.

Inside one regular \(n\)-gon, if two side directions \(j,k\) are present then the quotient \(z\in K_{\rm rot}\) of two nonzero parallel vectors has phase \(2\pi(j-k)/n\) modulo \(\pi\). Consequently
\[
                    z/\overline z=\zeta_n^{\,2(j-k)}\in K_{\rm rot}.
\]
This rational root of unity is \(1\) or \(-1\). The two directions are therefore identical or perpendicular. At most two different unoriented side directions can be present, and if the number of sides is not divisible by four there can be at most one. In particular any even \(n\ge6\) has at least two nonparallel absent side directions. Indeed \(n/2\ge3\), with at most one present direction for \(n\equiv 2\bmod4\), and \(n/2\ge4\), with at most two for \(n\equiv0\bmod4\).

An odd host is immediately impossible. Its oriented outward normal cannot lie in the same actual rotational orbit as a negative outward normal of that host: such a rotation would be a nontrivial root of unity of even order, contrary to torsion-freeness. Thus every side's outward orbit has nonzero same-parent signed count. The irrational length ratio of two different equal-area regular hosts (CORE §6/D3) implies every such orbit has nonzero signed charge even if it also meets sides of the other host. But there is at least one absent side direction, whose actual line orbit has zero charge by [exact tangential discreteness](tangential_discreteness.md). Contradiction. Both hosts must be even.

## 2. Use two absent directions when both hosts have them

For an even host \(D\), any actual oriented orbit of an absent side has zero charge. By the irrational side-length ratio it has zero signed count in that host separately. Any linear rotation identifying two signed normals of \(D\) is a root of unity, hence is the identity; the only negative-sign occurrence of the same normal is the opposite side. The actual orbit thus identifies their two oriented support lines by a translation in \(\Lambda\). This gives
\[
                      2r_D=\eta\cdot\lambda_\eta,\quad
                      \lambda_\eta\in\Lambda
\]
for every outward unit normal \(\eta\) of an absent side.

Take two nonparallel absent directions in each host, making each of their phase ratios \(\zeta_n^j\) a root of unity different from \(\pm1\), hence not in \(K_{\rm rot}\). The two real rows \(\lambda_{\eta_0}/v\) and \(\zeta_n^{-j}\lambda_{\eta_j}/v\) are independent by the argument of Round 18: they have the same nonzero scalar product with \(\eta_0\), so proportionality would make them equal and put \(\zeta_n^j\) in \(K_{\rm rot}\). Solving these equations, \((2r_D/v)^2\) is the reciprocal of a sum of two squares in the common real motion function field enlarged by the real trigonometric constants. Thus \(r_S^2/r_T^2\) is an algebraic constant in this real rational function field and is totally positive, by extending every embedding of its finite real cyclotomic constants and specializing the independent real variables. CORE §6 leaves only \(\{3,6\}\) and \(\{4,12\}\) among distinct possible pairs. The odd case is already excluded. If \(\{4,12\}\) has two absent square directions, any perpendicular pair in the square and an absent perpendicular pair in the dodecagon give rows already over \(\mathbb Q(\mathbf u)\); the latter exists because the dodecagon has three perpendicular pairs and at most one present pair. The algebraic ratio would then be rational, unlike \(3(2-\sqrt3)\).

This settles all even pairs except a square with at least one present direction. By perpendicularity noted above it then has **both** directions present.

## 3. A square with present directions forces whole opposite-side returns in the other host

Let \(D\) be the other even host, of side count \(n\ge6\). Choose any absent side \(e\) of \(D\). Its actual oriented line orbit cannot contain a square side: the property of having a nonzero actual tangential translation is invariant across the actual line orbit by conjugacy, and all the square's side directions are present. Among signed occurrences in \(D\), the only possibilities on this orbit are \(e\) itself and its opposite \(e'\), by the torsion-free rotation restriction. Zero charge forces both. By the [whole side-pair consequence of tangential discreteness](tangential_discreteness.md), the full \(e\) is transported to \(e'\) by the unique actual normal translation \(2r_D\eta\) up to its sign.

Take two nonparallel absent side directions of \(D\). These full normal translations have the same length \(2r_D\), and their complex quotient (changing a sign if necessary) is the corresponding nonparallel root of unity \(\zeta_n^j\notin\{1,-1\}\). Their membership in \(vK_{\rm rot}\) would put that root of unity in \(K_{\rm rot}\). This is impossible. It completes the exclusion including a square with present directions. The proof uses the full arclength finite-return theorem here; the weaker projected support equations would not give the last contradiction.

The conclusion is a new necessary topological condition in these generic/dependent-transcendental direct lanes: a hypothetical witness must have a **nondegenerate component** of full closed triple contact in at least one placement, because the R14 contact ledger gives finitely many components. The result does not prove finiteness of those triple sets, exclude reflections, or cover arbitrary algebraic motion fields.
