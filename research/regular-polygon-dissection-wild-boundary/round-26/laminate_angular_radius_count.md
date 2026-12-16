# Exact angular–radius area formula for straight-carried frontier

**Classical supplement to the straight-laminate/focal note.** Work on the full-area Borel, actual-owner-saturated straight-carried set \(\mathcal L^*\) constructed there, with unique unoriented direction \(\theta\in\mathbb R/\pi\mathbb Z\), approximate transverse angular derivative \(q\), and invariant radius \(\rho=1/|q|\) on the nonzero locus \(Z\). The approximate derivatives, direction and radius are equivariant along **all actual closed-owner edges** after the null exclusions. In particular there need not be a pair-only assumption, and the full triple contact may have positive area.

For any Borel subset \(E\subset Z\), with placement tags counted separately, set
\[
 N_E(\theta,r)=\#\{\,x\in E:\theta(x)=\theta,\ \rho(x)=r\,\}.
\]
Then the following **exact counting formula** holds (Lebesgue \(d\theta\) is ordinary angle, not normalized probability):
\[
                    |E|=\int_{\mathbb R/\pi\mathbb Z}\int_0^\infty
                                      r\,N_E(\theta,r)\,dr\,d\theta . \tag{*}
\]
The count is a measurable function up to null sets, as also follows from the countable chart proof.

## 1. Proof of the area formula without joint smoothness assumptions

Partition into countably many disjoint Borel pieces of the laminate atlas from the preceding note (use the first chart containing each point, and split the window as needed). Null exceptional parameters can be discarded. For a noncrossing chart use the graph
\[
          (x,s)\longmapsto (x,s+m(s)(x-x_0))
\]
where \(s\) is reference height, \(m(s)\) is Lipschitz, and \(D=1+(x-x_0)m'(s)>0\) at a.e. chart point on an inner window. The graph map is bi-Lipschitz on the actual parameter set; one may use Lipschitz extensions and the planar area formula, or ordinary one-variable substitution in \(s\) for each fixed \(x\), to obtain area element \(D\,dx\,ds\). On \(q\ne0\) one has \(m'(s)\ne0\) and, in the chosen axes,
\[
 \theta(s)=\arctan m(s),\quad
 |\theta'(s)|=\frac{|m'(s)|}{1+m(s)^2},\qquad
 \rho=\sqrt{1+m(s)^2}\left|x-x_0+\frac1{m'(s)}\right|.
\]
First apply the one-dimensional Lipschitz area formula in \(s\) for the angular map, summing over its preimages of \(\theta\). The integrand \(D/|\theta'|\) becomes
\[
                (1+m(s)^2)|D/m'(s)|
                 =\rho\sqrt{1+m(s)^2}.
\]
For each of the resulting line codes, the radius has \(|d\rho/dx|=\sqrt{1+m(s)^2}\) along the window, so the second substitution gives \(r\,dr\) per actual point. The interval may be split at its focus if needed; multiplicity is then counted by the two pieces. This is a sequence of one-dimensional substitutions and does **not** require Lipschitz regularity of \(m'\) or of the joint coordinate map \((x,s)\mapsto(\theta,\rho)\). For a Borel subset of the chart use its indicator in the calculation.

In a pencil chart use \((x,m)\mapsto(x,p_y+m(x-p_x))\) away from its center abscissa. The area element is \(|x-p_x|\,dx\,dm\); after \(m\mapsto\arctan m\) it is \((1+m^2)|x-p_x|\,dx\,d\theta\). Here \(\rho=|x-p_x|\sqrt{1+m^2}\), giving again \(r\,dr\,d\theta\). Summing the disjoint Borel chart contributions yields (*). Orthogonal coordinate changes only translate or reverse the angular variable, hence the local formulas use the same invariant measure.

## 2. Consequences for infinite physical closed-owner orbits

Take \(E=Z\) over both placements. It has finite planar area, so \(N_Z(\theta,r)<\infty\) for \(d\theta\,dr\)-almost every pair with \(r>0\). Delete the angular-group saturation of the parameter-null exceptional set; this is still null because the actual orthogonal group is countable, angle actions are isometries, and radius is unchanged. Formula (*) says the corresponding deleted **area** set is null as well. On the rest, every actual physical orbit stays in the union of the finite fibers over its invariant radius and the actual orthogonal orbit of its direction.

It follows that an infinite physical orbit on the nonzero locus must use infinitely many distinct through-directions, for area-almost every starting point there. In particular:

**Finite orthogonal group.** On the positive-area infinite-orbit straight-carried frontier, the transverse derivative satisfies \(q=0\) almost everywhere. No assumption of pair-only dynamics, ergodicity, finite focal stabilizers, or plane-null full triple contact is needed. In this regime every fixed pencil still contributes zero area to the infinite-orbit set, as an immediate special case (pencils have nonzero derivative away from their centers). The same conclusion holds on any invariant sublocus where individual direction orbits happen to be finite, even when the full orthogonal group is infinite.

**One irrational angular generator.** On the nonzero locus, any actual infinite orbit uses unbounded angular exponent for area-a.e. starting point. This is conditional on being in the nonzero locus of the actual derivative; the statement does not alone rule out infinite orbits with \(q=0\).

For completeness, the set of angular directions attained on the zero locus outside a null area subset can itself be taken angular-null. In noncrossing charts, \(q=0\) selects \(m'(s)=0\), and the one-variable Lipschitz area formula gives \(\mathcal H^1(m(\{m'=0\}))=0\); countably many charts suffice. Pencil charts are nonzero away from centers. Consequently an absolutely continuous planar sample whose angle marginal is absolutely continuous (such as the positive slope-times-window sample from a one-irrational unbounded-angular whole-carrier construction) is concentrated in the nonzero locus, even though that need not hold for all straight-carried frontier area.
