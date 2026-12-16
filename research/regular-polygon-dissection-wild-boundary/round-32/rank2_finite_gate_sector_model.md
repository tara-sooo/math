# Rank-two local sector model with actual affine words

**Sharp limitation on cyclic angular arguments, NOT a dissection or a rank-two annular-gap counterexample.** This realizes the sector-control walk with the exact algebraic three motions, in compact synthetic bad tags and finite geometric masks. The masks are not required to be regular convex hosts; the tags are not claimed to be actual piece boundaries. In particular this does not prove an infinite orbit around a finite orbit in any genuine distinct-host dissection.

## 1. Two exact independent return words at the finite base site

Use \(g(z)=u z,\ h(z)=v z+1\), with the two unit-circle roots
\[
 u+u^{-1}=(1-\sqrt{13})/2,\qquad
 v+v^{-1}=1-\sqrt2,
\]
taking positive imaginary parts. They have primitive reciprocal polynomials \(X^4-X^3-X^2-X+1\) and \(X^4-2X^3+X^2-2X+1\), and are multiplicatively independent by the conjugate-modulus argument: flip \(\sqrt{13}\) alone in the biquadratic trace field and extend the embedding to the two roots, so \(u'\) has nonunit modulus while \(v'\) has unit modulus; then also \(v\) is not torsion by its other conjugate.

Let \(C=ghg^{-1}h^{-1}\), the translation by \(u-1\). The word
\[
 T_1=g^3 Cg^{-3}\cdot gC^{-1}g^{-1}\cdot C^{-2}
\]
is translation by \((u-1)(u^3-u-2)=1\). Thus \(V=T_1^{-1}h\) is pure rotation by \(v\) about 0. Its ordinary letter length in \(g,h\) and inverses is at most 25. Take the return words
\[
 H_1=g^{124},\qquad H_2=g^{1066}Vg^{1066}.
\]
Their actual rotations about 0 have signed angles \(+\alpha\), \(-\beta\), with \(0<\alpha<252/100000\) and \(0<\beta<166/100000\). The [exact angle checker](rank2_sector_angles.js) computes outward intervals at scale \(2^{120}\) by integer square roots and complex multiplication: both real parts are positive, \(0<\Im(u^{124})<251/100000\), \(0<-\Im(u^{2132}v)<165/100000\). The angle bounds follow from monotonicity of sine for acute angles and \(\sin x\ge x-x^3/6\) at these rational upper endpoints. The displayed phases are approximately \(0.00250633\) and \(0.00164485\). Also \(\alpha/\beta\) is irrational, since an integer relation would give a multiplicative relation between \(u^{124}\) and \(u^{2132}v\), whose exponent vectors are independent.

Each word is representable as an even alternating owner word with consecutive labels different, first label \(g\) forward and last label id backward. For \(H_1\) use \([g,\mathrm{id}]^{124}\). For \(H_2\) freely reduce the \(g,h\) expression in chronological order. It starts and ends in positive \(g\) because the two far longer positive shells cannot be canceled by \(V\). Insert one identity placement between successive nonzero steps of the same sign, and append an inverse identity at the end. Where two consecutive nonzero signs differ their labels differ by free reduction. There are at most \(2132+25\) nonzero steps, at most that many inserted zeros, and no single label occurs more than \(2132+25\) times. Concatenating either word after either other produces no backtrack across the gate.

## 2. Finite geometric masks and closed synthetic tags

List the finitely many tagged source/target center points along these words starting at 0. For each placement choose disjoint equal small closed disks around its distinct listed centers, and take their unions as geometric masks. Choose the common radius so small that no possible image of a center outside the listed next-site set lies in a disk of that placement. This is a finite positive separation condition. The physical geometric orbit of the base **center** is therefore finite in these masks, though both independent rotation words fix it and are available in its graph. Every prefix maps its own disk precisely to the correct equal-radius disk.

Inside the chosen disk radius take a compact perfect nowhere-dense set of radii \(D\), including 0 and small positive-area Cantor sets tending to 0; for example a disjoint sequence of scaled fat Cantor sets in shrinking annular intervals plus the limit 0. On the root use the closed angular interval \([0,\alpha+\beta]\) at each radius in \(D\). Choose \(H_1\) on \([0,\beta]\) and \(H_2\) on \([\beta,\alpha+\beta]\). The two images are respectively \([\alpha,\alpha+\beta]\) and \([0,\alpha]\), so all root points have both a predecessor and a successor, with either choice allowed at the boundary where appropriate. Modulo the length \(\alpha+\beta\), the iteration is the irrational interval rotation by \(\alpha\). At every nonzero radius in \(D\) its exact return orbit is infinite with proper arc closure, and both branches are used infinitely often. The walks in the two angular exponents have uniformly bounded steps and use both independent directions; unlike the integer-line proof, their angular closures do not have to be the entire circle.

To see an exact double-incidence model, for each label \(i\) take \(B_i^S\) to be the union over all occurrences of that edge in the two words of its appropriate source prefix copy of the corresponding closed branch sector. Define \(B_i^T=f_iB_i^S\). At internal sites the two successive labels are distinct; at the gate the first and last labels are distinct and the return sectors cover the gate. Hence these compact sets obey the R02-style double bad coverage in both placements. Each is nowhere dense, and each nonempty relative neighborhood contains a nondegenerate continuum: use a circular subarc, with small positive radii near a centre when necessary. Every label has positive-area infinite-orbit sites, since both branches have positive angular length and \(D\) contains fat Cantor subsets.

A full circle cannot occur in a tag. Within one disk, one label has total angular measure at any radius bounded by
\[
       124\beta+(2132+25)\alpha < 6 <2\pi.
\]
This bound simply counts all occurrences, even those at other sites, so no equality-of-centers enumeration is needed. Distinct disks in a placement are separated. Every continuum in a tag therefore lies in one disk and at one radius, because the radial set is totally disconnected. It cannot be a Jordan curve. Thus the model satisfies circle-free, compact perfect tags, and infinite three-label dynamics arbitrarily close to a finite-center orbit, using actual words in this direct dense group.

## 3. Scope

The tags are declared by geometry, not derived as the non-LC sets of three actual connected cores. The masks are finite disk unions, not the regular polygon hosts of the problem. This model disproves a bounded-jump-*alone* angular claim and realizes the sector dynamics in the concrete rank-two stabilizer, but it intentionally has Cantor radii. It does NOT disprove that actual rank-two dissection orbits may still admit open annular gaps; the generic cyclic proof of that conclusion used finite-shift whole-circle filling, which is unavailable here.

A weaker useful replacement: if, for each infinite-orbit radius in a finite-site neighborhood, the closure of some pulled-back angular path contains a nondegenerate arc, then the exceptional radii are **meagre**. Indeed the finite union of pulled-back compact frontiers contains such an arc at each radius; for each rational closed arc the set of radii where it is present is closed nowhere dense (an interval would fill an open sector). Take the countable union. If there is a uniform positive lower arc length, finitely many rational subarcs suffice, giving a closed nowhere-dense bound and open annular gaps. The sector model supplies a whole arc, and hence is consistent with this replacement. We do not prove its arc hypothesis for all rank-two paths.

The independent [arithmetic replay](rank2_sector_angles.log) records the verified strict angle inequalities. The [double-rotation Cantor model](rank_two_cantor_rotation_trap.md) separately shows that the phase closure of an abstract infinite rank-two path need not contain an interval; it does not use the particular algebraic angles of this fixture.
