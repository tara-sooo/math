# Exact zero of every pointed rim defect is dense in the unrestricted pose space

**Strategy control, not a dissection.** For every pair of regular polygons and in **every prescribed direct/reversing sign chart** for the three allowed isometries, the following poses are dense in the angles, offsets and both host placements, with the two host shapes and sizes kept fixed:

* the actual normalized isometry group has full-plane-dense translations;
* the half-turn about the midpoint of **every individual true side of both hosts** belongs to that generated group.

In particular all bounded invariant odd pointed rim integrals vanish separately on every side. This is exact vanishing for every Borel test, not a small defect in a limit or merely a zero total after forgetting positions. The moves realizing the half-turns are **words of the actual three isometries**, with no assertion that their intermediate points are legally carried by hypothetical materials. Dense means dense in the full pose sign chart; it does not mean dense in every prescribed exact subgroup, true-mirror class, or fixed-angle sheet.

For a mixed sign chart the approximations can all have **finite** dihedral angular image. For an all-direct normalized triple the construction in general uses an infinite angular image with an algebraic relation adapted to the two apothems. For the two exceptional equal-area pairs \(\{3,6\}\) and \(\{4,12\}\) the direct approximations can instead all have finite angular image. Together with [the hybrid endpoint theorem](endpoint_flags_force_a_physical_signed_rim_defect.md), this distinguishes precisely the exceptional pairs admitting these all-zero controls with finite **direct** angular image: in every other pair complete vanishing is impossible in that restricted class. There is no contradiction between a defect surviving at all poses of an arithmetic angular class and its complete disappearance in poses approaching that class from outside. The actual generated group and its invariant tests change.

As a real-geometry consequence, for **each** fixed \(m\ge25\) there is a square versus equal-area regular \(m\)-gon pose with zero of all the pointed rim tests and full-plane-dense translations, passing the geometric one- and two-site Hall tests generically in **both** directions, yet with the strict positive-area three-to-two obstruction of [R34](../round-34/square_disk_requires_three_site_hall_tests.md). This combines zero signed defect with an independently certified rank-two survivor. The compatibility is only with the *weak tests*, not with a fractional allocation, much less three connected compact interiors.

## 1. Two elementary approximation facts

Write \(O_q=\mathbb Z[\zeta_q]\), \(K_q=\mathbb Q(\zeta_q)\). Fixing any integer \(M\), a primitive \(q\)th root with \(M\mid q\) can be chosen arbitrarily near any prescribed unit phase. For instance put \(q=Mp\) for a large prime \(p\nmid M\), and take one of the nearby numerators \(a\equiv1\bmod M\) with \(p\nmid a\). Then \(a/q\) approximates the desired angle fraction and \(\gcd(a,q)=1\). Other, not necessarily primitive \(q\)th roots can simultaneously approximate any fixed finite list of phases.

Always impose \(8,n,m\mid q\), where \(n,m\) are the side counts. Then \(i,\sqrt2\in O_q\). The real additive group \(\mathbb Z+\sqrt2\mathbb Z\) is dense in \(\mathbb R\), by irrationality; multiplying by \(i\) gives a second independent dense axis in \(O_q\). In addition the modulus-one elements of \(K_q\) are dense on the unit circle: as \(z\in K_q^\times\) varies, \(z/\bar z\) is such a phase, and \(K_q\supset\mathbb Q(i)\) is dense in \(\mathbb C\). Arbitrarily chosen nearby phases need not be algebraic *integers*. We clear their denominators explicitly below. Every element of \(K_q\) is in \(\mathbb Q O_q\).

Normalize the three maps to \(1,g,h\) by a common target isometry and relabeling, choosing the original same-determinant pair as the first two when signs are mixed. The relative \(g\) is direct. It suffices to approximate the dense open cases in which it is a nonidentity rotation: the other direct relative moves can first be perturbed to such a pose within any given neighborhood. Use its pivot as origin and hold that pivot fixed while approximating its unit multiplier \(u\). In a mixed triple also use the axis of the *linear* reversing part of \(h\) as real direction so \(h(z)=\bar z+b\). In a direct triple write \(h(z)=v z+b\). One may first arrange \(b\ne0\). At the end undo the fixed normalization and coordinates, preserving the original signs and closeness. The hosts' orientations and centers may be chosen arbitrarily close to the desired ones.

## 2. All-direct normalized triples

Put \(\lambda=r_T/r_S>0\), the ratio of the fixed apothems. Choose \(v\), the phase of \(h\), primitive of order \(q\) as in §1 near its original phase. Choose the other phase \(u\) arbitrarily close to its desired value with
\[
                       u+\bar u=A+B\lambda,\qquad A,B\in\mathbb Q,\ B\ne0.
\]
This is possible by choosing the trace in \((-2,2)\) near the desired trace and taking the appropriate sign of the sine. If desired \(u\) is not a root of unity: at fixed \(B\), the rational \(A\)'s for which \(A+B\lambda\) is an algebraic integer lie in at most one coset of \(\mathbb Z\), since two such values differ by a rational algebraic integer. Avoid that set. In particular take \(u\ne1\). For the regular inputs \(A+B\lambda\) is algebraic, though only the displayed trace identity is needed.

For \(g(z)=uz\), \(h(z)=vz+b\) the commutator \(g h g^{-1}h^{-1}\) is the translation with vector \(t=(u-1)b\). Conjugating translations by \(g,h\) and their inverses, and multiplying translations, shows
\[
                    tR\ \subset\ \mathrm{Trans}(G),
                 \qquad R=\mathbb Z[u,u^{-1},v,v^{-1}]\supset O_q .
\]
We identify the translation subgroup with its vectors. This inclusion suffices; no equality with \(tR\) is required. One also has \(\lambda\in\mathbb Q R\) by construction.

Keep the nonzero direction of \(b\) fixed for now, so the bearing \(e=t/|t|\) is fixed. Approximate the two hosts' chosen starting outward normals by \(e a_S,e a_T\), where \(a_S,a_T\) are modulus-one elements of \(K_q\), and use these as their true first normals. Choose an integer \(N>0\) with \(N a_S,N\lambda a_T\in R\); this is possible by \(a_S,a_T\in\mathbb Q O_q,\ \lambda\in\mathbb Q R\). Set
\[
                |t|=\frac{2 r_S}{N z},\qquad
            z\in\mathbb Z+\sqrt2\mathbb Z,\quad z>0 ,
\]
arbitrarily close to its desired positive value, which is possible by density and continuity of the reciprocal. This changes \(|b|=|t|/|u-1|\) arbitrarily little. Now \(2r_S e a_S\) and \(2r_T e a_T\) **belong to** \(tR\). All other vectors \(2r_P\nu_j\) in the same true star do too, since \(\zeta_n,\zeta_m\in O_q\). This chooses one common offset while realizing the two different support scales, not independent offsets for each host.

Since \(q\) is even, \(h^{q/2}\) is the half-turn about its pivot \(o=b/(1-v)\). The plane group \(tR\) is dense. Choose each true center \(c_P\) arbitrarily near its required value with \(2(c_P-o)\in tR\). Hence \(2(c_P+r_P\nu_j-o)\in tR\) at every side midpoint. Composing the half-turn about \(o\) with this actual translation gives the half-turn about that exact midpoint. A pivot far from the host poses no problem: no bound on the word lengths is used.

When \(\lambda\in K_q\), the variable trace of \(u\) is unnecessary. Choose \(u\ne1\) itself among \(q\)th roots near the desired phase. Then \(R=O_q,\ \lambda\in\mathbb Q R\) and the same argument applies. For equal-area regular hosts,
\[
          r_6/r_3=\sqrt{3/2},\qquad
          r_{12}/r_4=(3\sqrt2+\sqrt6)/6.
\]
Both and their reciprocals belong to \(\mathbb Q(\zeta_{24})\), so include 24 in \(M\). In contrast, for other side-count pairs the finite-direct hypothesis gives the nonzero second-flag obstruction and hence no such all-zero pose, by [R34](../round-34/endpoint_flag_moment_and_infinite_corners.md) and the [R37 endpoint-to-rim theorem](endpoint_flags_force_a_physical_signed_rim_defect.md).

## 3. Mixed triples: a two-scale construction with finite angular image

Choose \(g(z)=uz\) with \(u\) primitive of order \(q\) approximating the desired direct phase, and \(h(z)=\bar z+b,\ b=x+iy\), with their common coordinate frame as in §1. The initial \(x,y\) can be approximated by nonzero values. The word \(g h g h^{-1}\) is the translation \((u-1)b\), since \(hgh^{-1}\) is the inverse-angle rotation about \(b\). Rotation and reflection conjugation give
\[
 (u-1)(bO_q+\bar bO_q)\subset\mathrm{Trans}(G).
\]
Here \((\bar u-1)O_q=(u-1)O_q\) since their ratio is the unit \(-u^{-1}\). In particular the group contains both \(2x(u-1)O_q\) and \(2iy(u-1)O_q\). This is the reason **two** generally incommensurate support scales can be used while the linear group is only finite dihedral. It would not be justified to infer, from finite rotational order alone, that the two scales are in a single previous cyclotomic module.

Take \(e_1=(u-1)/|u-1|\), \(e_2=i e_1\) and choose first normal orientations \(e_1 a_S,e_2 a_T\) arbitrarily near the desired ones, using unit phases in \(K_q\). Choose \(N\) with \(N a_S,N a_T\in O_q\). Put
\[
      x=\frac{r_S}{|u-1| N z_1},\qquad
      y=\frac{r_T}{|u-1| N z_2},\qquad
      z_1,z_2\in\mathbb Z+\sqrt2\mathbb Z,\quad z_1z_2\ne0 .
\]
The two real quantities can approximate their required values independently, including either sign. Then \(2r_S e_1 a_S\in2x(u-1)O_q\) and \(2r_T e_2 a_T\in2iy(u-1)O_q\); the entire two normal stars also satisfy the corresponding memberships. The full translation subgroup is dense since it contains a nonzero scalar multiple of \(O_q\). The base half-turn is now \(g^{q/2}\) about zero. Choose \(2c_S,2c_T\) in the dense translation subgroup near their desired values. The individual true midpoint half-turns follow. This can and generally does use a true **glide** for \(h\); it is not a density statement in the submanifold with a prescribed true relative mirror.

## 4. What the zero controls test

For a true edge \(e\) of midpoint \(p\) and outward normal \(\nu\), let \(R_p\in G\) be its midpoint half-turn. It preserves its full closed segment and takes \(\nu\) to \(-\nu\). For every bounded invariant odd pointed Borel test \(\phi\),
\[
       \int_e\phi(x,\nu)\,ds
         =\int_e\phi(R_p x,-\nu)\,ds
         =-\int_e\phi(y,\nu)\,ds=0.
\]
Thus each side cancels itself *before* adding other sides or tags. The true polygon corners have zero arclength for this computation. These are exact planar algebraic controls in the genuine ambient group, not assertions that an edge is physically transferred to itself by a legal sequence of compact-material moves. In fact no dissection or area matching was used.

For the advertised simultaneous Hall control, fix \(m\ge25\). The [R34 square/regular-\(m\) certificate](../round-34/square_disk_requires_three_site_hall_tests.md) uses finitely many boxes and **strict** inner/outer membership inequalities for the one- and two-site checks, with the explicit cell-radius buffer. Its positive-area three-to-two star also uses finitely many strict inequalities with fixed disk radius; its receiver and source centers are continuous expressions in the perturbed maps, as in its §3. Thus these checks persist on an open neighborhood of the certified mixed pose. More explicitly one may keep the square in the original global coordinates by a common rigid re-coordinatization if it has moved slightly; the maps then differ only slightly and all strict box-center word checks still hold. The regular target at that fixed finite \(m\) is strictly between the two bounding circles in the R34 proof, so slight movement or rotation keeps it in the admitted family. Distinct-map coincidences are removed anew by saturating the finitely many pairwise fixed loci, still a null set. Apply §3 in that neighborhood. The resulting actual regular polygons and three isometries have all-zero pointed rim, both generic rank-two Hall passes and the movable positive-area rank-three failure. The pose can depend on \(m\).

This proves that a universal strategy that simply deduces a nonzero pointed signed rim defect from the edge counts, poses and full-plane density cannot be correct in unrestricted angular classes. Even imposing the two weak Hall tests on these mixed controls does not repair it. The obstruction does **not** invalidate the physical signed-localization theorem when its defect really is nonzero, and does not supply connected pieces or a counterexample to the desired lower bound.

## 5. The hosts can be kept exactly fixed, and no fixed Hall rank repairs the all-zero branch

There is no need to move a prescribed pair of true hosts in the final controls. If the construction has produced nearby hosts \(S',T'\) and maps \(\tilde f_i\), choose near-identity direct isometries \(P,Q\) taking the respective hosts back to the prescribed \(S,T\). Use \(f_i'=Q\tilde f_iP^{-1}\), still arbitrarily close to the requested three maps. After using slot 1 as base the new normalized three maps are \(P(\tilde f_1^{-1}\tilde f_i)P^{-1}\); the normalized pair of hosts is likewise the \(P\)-image of \(S',\tilde f_1^{-1}T'\). Thus the exact midpoint half-turns, plane density, all-zero tests and the angular-image assertions survive. This step is conjugacy of the **normalized** representation, not invariance under changing a single slot separately.

It follows that even *all* the pointed signed rim information together with **arbitrarily high prescribed finite Hall rank** does not suffice to detect every infeasible regular-polygon pose. In detail, prescribe any distinct equal-area regular pair with \(k=\min(n,m)\), and an integer \(1\le N\le k^2/480\). There is a pose, entirely direct with dense relative translations, for these fixed true hosts with the following three properties simultaneously:

1. Every invariant odd pointed Borel rim integral vanishes on each individual true side by an actual group midpoint half-turn.
2. Every at-most-\(N\)-site Hall test on the closed hosts passes in either direction. More strongly, after normalizing area to \(\pi\), every union of at most \(N\) Borel packets of respective diameters at most \(1/(120N)\) has an injective transport into the other host, piecewise by the named three motions.
3. Nevertheless measurable Hall fails strictly in one direction on a union of at most \(256N^2\) pairwise disjoint true open disks, so even a fractional allocation does not exist.

Indeed [the fixed R34 high-rank control](../round-34/no_uniform_hall_rank_for_regular_pairs.md) gives a **nonempty open neighborhood** of direct poses where 2 and 3 hold for those exact fixed hosts. Its local inward-motion estimates are strict; on the other side what is stable on perturbation is the strict **area** deficit for small balls with slightly enlarged receiver disks, not necessarily the same point-count failure at a prescribed finite orbit. Choose an all-zero control from §2 and the fixed-host conjugacy above inside that neighborhood. The non-torsion \(u\) and primitive torsion \(v\) may be chosen different from one another and from the identity. This use of R34 does not assert the open neighborhood itself has zero defects: the constructed dense subset is sufficient. Arbitrary independent placements of the true hosts follow by the same two-tag rigid changes of coordinates. There is no assertion that one pose works for unbounded \(N\), nothing about actual connected materials in this control, and no refutation of the full lower bound.
