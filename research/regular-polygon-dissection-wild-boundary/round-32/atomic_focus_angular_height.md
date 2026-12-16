# Atomic focal orbits admit a nearest-neighbor angular height in ambient rank two

**Classical dense-regime theorem.** Normalize three direct actual motions to \(1,g,h\). Assume the complex linear parts \(u,v\) of \(g,h\) are algebraically independent over \(\mathbb Q\), and that the two rotations have different centers. Write \(G=\langle g,h\rangle\); its angular exponent homomorphism \(e:G\to\mathbb Z^2\) is defined by linear part \(u^{e_1}v^{e_2}\). Work on the synchronized nonzero-transverse straight-through actual bad locus of [R26](../round-26/straight_laminates_focal_factor.md). Its focal point \(c(x)\) is equivariant, and \(r(x)=|x-c(x)|=1/|q(x)|>0\). Both plane placements remain separately tagged. Discard the previously justified saturated area-null exceptions. No triple-nullity hypothesis and no whole-carrier escape are made.

For the part lying over **any one countable orbit** \(O=G c_*\) of focal points, almost every infinite actual component has exactly two ends. Each such component has a normalized angular height with step at most **one**, although the ambient projective angular group has rank two. Every fixed Borel vertex class occurring in a typical component recurs in both ends. In particular the conclusion applies simultaneously to all actual components lying over the atomic part of the focal pushforward area, up to area zero. For a non-atomic focal measure the result does not assert the existence of a Borel selector for uncountably many nonsmooth focal group orbits.

## 1. Bounded gauge using the cyclic point stabilizer

The [generic affine-group calculation](../round-31/generic_short_words_and_stabilizers.md) shows that \(H=\operatorname{Stab}_G(c_*)\) is trivial or infinite cyclic, with \(e|_H\) injective. In the cyclic case choose a generator \(s\) and write \(e(s)=(m,n)=v_H\ne0\). Define the real linear functional on exponent coordinates
\[
 \lambda(x_1,x_2)=\frac{\operatorname{sgn}(m)x_1+
                             \operatorname{sgn}(n)x_2}{|m|+|n|}.
\]
Here \(\operatorname{sgn}(0)=0\); \(\lambda(v_H)=1\) and
\(|\lambda(e(f_i))|\le1\) for the three normalized moves, which have exponents \(0,(1,0),(0,1)\). For each \(z\in O\) choose one \(k_z\) with \(k_z(c_*)=z\), and multiply it on the right by a suitable integral power of \(s\) so that \(\lambda(e(k_z))\in[0,1)\). Choices over the countable orbit are Borel. For a source edge \(f_i\) with given focal point \(z\), put \(z'=f_i(z)\). Its pulled-back motion
\[
              k_{z'}^{-1} f_i k_z
\]
fixes \(c_*\), so equals \(s^{d_{i,z}}\). The exponent satisfies
\[
 d_{i,z}=\lambda(e(f_i))+\lambda(e(k_z))-\lambda(e(k_{z'})).
\]
It is an integer strictly between \(-2\) and \(2\), so belongs to \(\{-1,0,1\}\). If \(\lambda(e(f_i))=0\), its exponent is zero for every \(z\). In the trivial-stabilizer case use any \(k_z\); all these pulled-back actions are the identity.

The angular step of \(s\) is irrational modulo \(2\pi\), since algebraic independence rules out \(u^{km}v^{kn}=1\) for nonzero integers \(k\). The normalized angle used here is the **oriented radial angle** \(\varphi(x)=\arg(k_z^{-1}(x)-c_*)\in\mathbb R/(2\pi\mathbb Z)\). It is well-defined without choosing a sign for the projective straight carrier. On each edge it changes by \(d_{i,z}\alpha\) for the single irrational angle \(\alpha\) of \(s\), and \(r(x)\) does not change.

## 2. Physical finite sheets and graph ends

For each focus \(z\), the map from its physical sheet to \((\varphi,r)\) is just polar coordinates after a rigid motion. In particular a fixed pair has at most one site per tag at that \(z\). By summing polar area over the countably many \(z\), any Borel \(D\) in the locus over \(O\) satisfies the exact counting formula
\[
       |D|=\int_0^\infty\!\!\int_{\mathbb R/2\pi\mathbb Z}
                    r N_D(\varphi,r)\,d\varphi\,dr .
\]
Since the tagged host area is finite, almost every \((\varphi,r)\) has only finitely many such sites. In the cyclic case remove the angular \(\alpha\)-saturation of the parameter-null exceptional set before taking physical preimages. All remaining fibers met by an actual component are finite. When \(H\) is trivial, angles and radii are invariant, so almost every physical component is finite.

When \(H\) is cyclic, root an actual component at \(x\). At a vertex \(y\) the integer height is defined by \(\varphi(y)=\varphi(x)+s_x(y)\alpha\); the integer is unique by irrationality, regardless of whether several legal paths reach \(y\). Its fibers are finite, and every edge has height jump at most one. Changing the root merely subtracts a constant. On an infinite component a one-sided bound or any finite nonempty fixed marker would give a Borel equivariant finite marker via the finite extremal fiber. The area mass-transport argument of [R30](../round-30/rank_one_angular_two_ends.md) excludes this on a positive-area saturated family. Thus almost all infinite components are unbounded on both sides; deleting the finite height-zero fiber separates the two directions. The general [measured at-most-two-ends theorem](../round-30/measured_at_most_two_ends.md) then gives exactly two ends, and the same extremal marker argument gives recurrence of each fixed Borel vertex class in both ends whenever it occurs.

Over a generic full angular orbit at one \(r\), each infinite component meets height zero based at any chosen angle \(\varphi\), hence there are at most \(N_E(\varphi,r)\) such components, where \(E\) is the infinite locus over \(O\). Enumerate the finite fiber and count connected components as in [R30](../round-30/rank_one_angular_component_count.md). The count is Borel and invariant under rotation of the base, therefore a function \(c_O(r)\) for almost every pair. Integrating the pointwise bound gives
\[
                        |E|\ge2\pi\int_0^\infty r\,c_O(r)\,dr .
\]
The use of oriented radius here gives \(2\pi\), and the gauge yields one angular level rather than a band. Different focus orbits have disjoint physical loci and the estimate may be summed over countably many focus orbits.

## 3. Pivot case and conditional flux

For the focus orbit of the coincidence center of a single relative pair, renormalize that pair to be \(1,g\). The other direct motion and \(g\) still have algebraically independent linear parts, by the invertible monomial change of angular exponents. The stabilizer of this center is exactly \(\langle g\rangle\) by the primitive-vector assertion in the generic affine-group note. Choose its generator \(s=g\). Then \(e(s)=(1,0)\), the gauge makes the first coordinates of **all** \(e(k_z)\) zero, and the \(g\)-label increases height by one on every source-to-target edge. The identity and \(h\)-label preserve height. Every crossing of a signed height cut therefore uses the \(g\)-label; each bridgeless two-ended component has at least two crossings. The crossings are actual closed-owner incidences, not necessarily the edges carrying a chosen matching's positive weight.

If the actual graphing is restricted to any saturated sublocus with the R30 fractional matching, summing its label weights in the oriented polar fibers gives functions \(w_d(\varphi,r)\) for the amount sent with \(d=-1,0,1\). The signed sheet difference is
\[
 H_S-H_T=(I-U)w_1+(I-U^{-1})w_{-1},\qquad
     U\psi(\varphi)=\psi(\varphi-\alpha).
\]
Thus it is a rotation coboundary with real transfer \(w_1-U^{-1}w_{-1}\), and subtracting its invariant constant fractional part gives an integer-valued \(L^1\) transfer a.e. in radius, as in [R31](../round-31/angular_sheet_coboundary.md). In the pivot case only \(w_1\) remains. If it vanishes on a positive-angle set at this radius, its constant fractional part is zero, so the total weight \(w_1\) is integer-valued a.e. If a fiber has only one such available incidence, its fractional weight is then \(0\) or \(1\) there; no full integral matching is claimed.

The focus argument concerns planar area on a synchronized straight-carrier locus, not singular D3 opening laws. It is compatible with dense actual translation closure and with positive-area triple contact. It supplies no theorem eliminating all non-atomic focal behavior or arbitrary all-three-wild witnesses.
