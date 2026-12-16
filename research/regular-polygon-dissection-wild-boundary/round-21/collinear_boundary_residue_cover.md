# Infinite collinear same-host orbits require a large horizontal boundary section

**Classical same-host obstruction.** Let both hosts be the same rectangle \([0,W]\times[0,H]\). Take three exact regular-closed cores with connected nonempty interiors, with motions \( \mathrm{id},(x,y)\mapsto(x+a,y),(x,y)\mapsto(x-b,y)\) where \(a,b>0\), \(a/b\) is irrational, and \(L=a+b\). Write \(C=A_2\cup A_3\) in the source. The same union appears in the target. For \(0<y<H\) write \(D_y\subset\mathbb R/L\mathbb Z\) for the mod-\(L\) projection of the section of the **planar boundary** \(\partial C\) at height \(y\), and write \(R(r)=r+a\pmod L\).

If an actual physical closed-owner orbit at height \(y\) is infinite, necessarily
\[
       D_y\cup R^{-1}D_y=\mathbb R/L\mathbb Z,
       \qquad
       \mathcal H^1\bigl(\partial C\cap\{(x,y):x\in\mathbb R\}\bigr)\ge L/2 .
\]
Consequently plane-null \(\partial C\) is enough to make the set of all infinite physical orbits, including bad-only, plane null. More quantitatively, for the planar set \(I\) of points of infinite physical closed-owner orbit in either placement,
\[
                           |I|_{\rm area}\ \le\ \frac{2W}{L}\,|\partial C|_{\rm area}.
\]
This concerns physical orbits, not D3 charges or finite witness words. It allows arbitrary \(W\). In this same-host model \(C=\overline{P\setminus A_1}\) because \(U_2,U_3\) avoid \(A_1\); the same argument in the target proves the asserted equality of moved unions.

## 1. Stable row slots and the unique sorted matching

Suppose \(r_0\notin D_y\cup R^{-1}D_y\). This complement is an open subset of the circle. Shrink to a small open phase interval \(J\) avoiding the finitely many residues of the endpoint lifts \(x=0,W\) on both the source phase \(r\) and the target phase \(Rr\). Represent \(r\) and \(Rr\) on fixed branches, with \(Rr=r+a-cL\) for a fixed \(c\in\{0,1\}\). At \((r_0,y)\), every physical source lift \(r_0+nL\) and every physical target lift \(Rr_0+n'L\) is either strictly inside \(C\) or outside the closed set \(C\). There are only finitely many such lifts. Thus on a small open product box \(J\times I_y\) about \((r_0,y)\), the lists of slot indices inside \(C\) are constant for both placements. All other physical slots are outside \(C\) and consequently in the interior of the fixed label by exact cover and clearance. Slots in the interior of \(C\) cannot belong to the fixed core by regular closure and disjoint interiors.

Use the dense generic complement of all actual group images of the physical boundaries. The actual horizontal group contains \(L=a+b\) and \(a\), so membership in that generic set for the base \((r,y')\) implies it simultaneously for all its physical lifts and the shifted target lifts. Pick a generic point in the open product box. There is an actual matching by the two moving labels between **all** source and target slots in \(C\), so the two lists have the same cardinality. A source at index \(n\) can only be sent to a target at index \(n+c\) or \(n+c-1\). This makes any bijection strictly order-preserving: if \(n<n'\), the largest output index from \(n\) is at most the smallest from \(n'\), and equality of outputs is prevented by injectivity. The possible matching is therefore the unique map pairing the two sorted lists in order. Its selected label at each source slot is fixed because its two candidate target indices are distinct.

The same matching must hold at every generic point of this open box. Closedness and density imply whole open slot boxes in the corresponding specified cores, hence in their ambient interiors. This holds for the target forced labels as well. Thus every physical source point in the open phase interval \(J\) at height \(y\), including in inactive slots, belongs to just one interior owner and has a mate in that corresponding interior. Its physical orbit is a single edge. No inference about additivity of arbitrary closed slices was needed.

## 2. Apply density of phases on an infinite physical path

An infinite locally finite physical owner component has a simple infinite path. Follow its successive source positions at the fixed height. In a two-step source-to-source transition the mod-\(L\) residue changes by \(0,+a,-a\): both nontrivial translations induce \(R\) in the forward direction and \(R^{-1}\) in the reverse direction. Thus the integer phase index has jumps \(0,\pm1\). If that index were bounded, only finitely many physical lifts could be visited in a bounded row. Otherwise its attained indices contain a half-line, giving dense residues by irrationality. Any open stable slot interval from §1 would therefore meet the path, which is impossible. Since the compact union \(D_y\cup R^{-1}D_y\) would leave an open interval if it were proper, it must be the entire circle.

Circle measure now gives \(2\,\mathcal H^1(D_y)\ge L\). Mod projection cannot increase the measure of a subset of the bounded row, giving the stated lower bound for its section of the planar boundary. The endpoint rows \(y=0,H\) do not affect area. Fubini over the measurable set of heights whose section length is at least \(L/2\) bounds its height measure by \(2|\partial C|_{\rm area}/L\); the infinite-orbit locus is Borel by the finite legal-word tests and lies over those heights. Its area is therefore bounded as claimed.

This extends the [narrow-width obstruction](narrow_collinear_same_host.md): at any height interior to the projection of \(C\), the residues with a unique geometrically possible lift lie strictly inside \(C\) there, by the circle-coverage argument, so when both consecutive residues have unique lifts the stable slot condition applies. It does not exclude positive-area infinite orbits in a wide host whose moved-union boundary covers each row in the required way, and it does not concern noncongruent hosts.
