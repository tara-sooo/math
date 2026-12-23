# Open, position-uniform exclusions with independent normal bearings

There is no need, even for the position-uniform application of the [rank-two discrepancy theorem](rank_two_fractional_rim_discrepancy.md), to tie the two host normals to one another. In a fixed finite angular family of real cyclotomic degree at most two, the compatible bearings for **two unequal even regular polygons** have nowhere dense closure; indeed the set is closed and nowhere dense. The exclusions are uniformly open against perturbation of the relative angles, including perturbations to infinite angular groups. These are not uniform radii over all bearing triples, and the result does not prove that the remaining closed set is empty.

## 1. Normalization and statement

Fix distinct side counts \(n,m\ge3\) and common area \(1\), allowing general sizes later by similarity. Normalize one material map to the identity. In an oriented orthonormal frame write
\[
 f_2 z=e^{i\theta}z,\qquad
 f_3 z=e^{i\psi}z+b\ \hbox{or}\ e^{i\psi}\overline z+b .
\]
The origin is the actual center of the nonidentity proper rotation \(f_2\); the frame axes may be chosen freely but are used consistently. Write \(b=\ell d\), \(\ell\ge0,\ |d|=1\), retaining an arbitrary bearing parameter \(d\) at \(\ell=0\). Parametrize each host's orientation by one specified outward unit normal \(w_S,w_T\); choosing that side from its finite normal star merely repeats equivalent parameters. The independent bearing space is \((S^1)^3\) for \((d,w_S,w_T)\).

Fix a reference rotation \(\zeta\) of some order \(q=2,3,4,5,6,8,10\) or \(12\), primitive at that order, with \(q\ne1\). Take reference linear parts \(f_2^{\rm lin}=\zeta,\ f_3^{\rm lin}=\zeta^j\) or \(\zeta^j\operatorname{conj}\) for any \(j\). For the reflection case this is no restriction on the choice of global axes, since the reference reversing linear map determines its axis. The primitive generator may be chosen about *any* pivot in the original common plane.

**Theorem A (all centers and all offset lengths).** If \(n,m\) are both even, then at these reference linear parts an open dense subset of the bearing space excludes every fractional allocation, simultaneously for **all** source and target centers and all \(\ell\). Moreover this subset is the intersection of the reference slice with an **open subset of the full angle/bearing parameter space** (actual \(f_2,f_3\) linear parts can vary), still excluding every choice of both centers and \(\ell\). The same conclusion holds if at the reference group each host's normal test is balanced through a common nonidentity linear rotation of its normal star and the group, apart from the scale pair \(3,6\) in a real quadratic test. The main even-even assertion has no exception.

## 2. Independent arithmetic directions

For \(q\ge3\) put \(K=\mathbb Q(\zeta)\subset\mathbb C\), \(F=K\cap\mathbb R\). For \(q=2\) use \(K=\mathbb Q(i)\) and \(F=\mathbb Q\). In all cases \(K\) contains a nonreal number, is stable under conjugation, and \([F:\mathbb Q]\le2\). The unit-norm elements
\[
            U=\{z\in K:|z|=1\}
\]
are dense in the ordinary circle. Indeed \(K\) is dense in the plane since it contains \(\mathbb Q+\mathbb Q\xi\) for a nonreal \(\xi\); the continuous map \(z\mapsto z/\bar z\) on \(\mathbb C^\times\) is onto the circle and maps \(K^\times\) into \(U\).

Select \(d,w_S,w_T\) **independently** in \(U\). The reference linear group preserves \(K\) and \(U\), also in the reversing case. For either test \(w=w_S,w_T\), every actual projected offset is zero or
\[
                    (Qw)\cdot b=\ell\,\Re\big((Qw)\bar d\big)\in\ell F .
\]
No requirement \(w_T\in H w_S\), or exact alignment of either polygon with the third motion, was used. For \(\ell>0\), the two finitely generated projected groups thus lie in the same \(\ell F\), while their rank is at most two. The exact [charge identity](rank_two_fractional_rim_discrepancy.md#3-apothem-and-normal-consequences) on both balanced true hosts puts \(r_S/r_T\in F\), impossible by the [complete even-pair square test](fractional_apothem_charge_excludes_balanced_even_pairs.md#3-elimination-for-two-balanced-hosts), including \(4,12\). If \(\ell=0\), the charge of a tested even host is its apothem times a positive integer, inconsistent with the zero projected group. This excludes the whole dense set \(U^3\) uniformly in the *choice* of centers and \(\ell\); no uniform positive numerical separation on all of \(U^3\) is claimed.

## 3. Closedness after eliminating the unbounded nuisance parameters

It is important not to infer a position-uniform neighborhood just from closedness of the *unprojected* feasibility relation. We give the additional compactness argument.

Let \(R_S,R_T\) be the hosts' fixed circumradii and \(D=R_S+R_T\). Every candidate fractional allocation must use each of the three labels with positive mass. Otherwise the two remaining maps give both solid closed-host covers: an uncovered host point has a relative neighborhood of positive area, contrary to the marginal identities. This is ruled out by the [two-isometry mutual-solid-cover theorem](no_two_isometry_mutual_solid_covers.md). For this argument one can also start with any limit having one unused label and apply the same exclusion to that limit.

Write \(c_S,c_T\) for the centers relative to the rotation pivot. Positive overlap for each of the first two maps implies
\[
              |c_S-c_T|\le D,\qquad |e^{i\theta}c_S-c_T|\le D .
\]
For angles \(\theta\) in any sufficiently small closed neighborhood of the reference nonzero angle we have \(|e^{i\theta}-1|\ge\kappa>0\), giving \(|c_S|\le2D/\kappa\) and then a uniform bound on \(|c_T|\). Positive mass for label 3 then yields \(\ell\le |c_T|+D+|c_S|\). These bounds are uniform over bearing triples, centers, and the approaching linear parts, not just over a fixed subsequence of offsets. All admissible density supports stay in a common bounded region.

If any sequence of feasible parameter tuples converges in its angle and bearing variables, the bounds give a subsequence along which the two centers and \(\ell\) converge too. For a full proof of the closure step, regard \(p_i(x)\,dx\) as finite positive measures with uniformly bounded support and \(0\le p_i\le1\). They have subsequential weak limits still absolutely continuous with densities between 0 and 1. The two true uniform polygon measures converge to the uniform measures of the limiting hosts, since rigid placements converge, and for each \(i\) the pushforwards by \(f_{i,\ell}\) converge to the pushforward by the limiting \(f_i\), by uniform convergence on the common compact support. Both marginal identities survive. Therefore the feasible set projected onto the angle/bearing variables is closed in this neighborhood of the reference angle. Its complement is open and contains every arithmetic-bearing triple at the reference linear parts, proving Theorem A. In particular bearings just off the excluded closed exceptional set have angle/bearing neighborhoods on which all fractional allocations are impossible, even when the perturbed linear group is infinite and the offsets have no low-rank projected group.

No explicit neighborhood radius or global uniform positive deficit is obtained here. The common area can be changed by rescaling **all lengths including the offsets** (the theorem already quantifies over all offsets and all centers). An open dense set is not a full-measure conclusion, and it does not certify nonemptiness of the remaining closed set.

## 4. Generic fully positioned poses for every side-count pair

Even without balanced hosts there is a related, weaker result if the centers, offset length and true orientations are kept as parameters rather than eliminated. For any distinct regular pair and any reference angular data above, the feasible *fully positioned* poses form a closed nowhere dense set in that reference sheet. Indeed choose bearings as near as desired in \(U^3\) and take \(\ell>0\). On any one tested host, its charge is \(M r+V\cdot c\) with \(M>0\) and must lie in \(\ell F\). If \(V\ne0\), move \(c\) arbitrarily slightly so the charge avoids that countable set. If \(V=0\), \(M r>0\) is fixed and one can perturb \(\ell>0\) slightly so \(M r\notin\ell F\). This constructs forbidden poses densely for every pair, also near \(\ell=0\), while the weak compactness argument gives closedness. The resulting forbidden open neighborhoods in the full space again need not have finite angular group. This fully positioned statement does **not** eliminate the centers for unbalanced hosts; Theorem A does so for the even ones.
