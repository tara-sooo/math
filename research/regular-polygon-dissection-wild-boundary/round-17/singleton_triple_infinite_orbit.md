# Singleton full triple contacts do not bound physical owner orbits

**Exact same-square obstruction, not a dissection of distinct hosts.** Both placements may be all-three-non-Jordan with exactly one full closed triple point in each, yet have infinite physical closed-owner orbits. A version has a closed-bad point in such an orbit. The construction uses only the identity and two collinear translations, so it does not refute an assertion special to noncongruent regular hosts or full-plane-dense groups.

## 1. An exact exchange above a horizontal seam

Fix \(a,b>0\) with \(a/b\) irrational, put \(L=a+b\), and choose \(W,u,h\) with
\[
                     0<u<u+L<W,\qquad 0<h<W.
\]
In the square \(P=[0,W]^2\), put
\[
 A_2^0=[u,u+b]\times[h,W],\qquad
 A_3^0=[u+b,u+L]\times[h,W].
\]
The fixed core \(A_1^0\) is the regular closure of the lower band and the two upper margins. Its open interior includes the lateral corridor neighborhoods across \(y=h\) in those margins; equivalently it is the closure of the open core whose complement in the host interior is the closed upper central strip. All three interiors and plane complements are connected. In particular the fixed core is a polygonal Jordan disk, and its complement connects the upper central region to the true exterior along the top side.

Use \(f_1=\mathrm{id}\), \(f_2(x,y)=(x+a,y)\) and \(f_3(x,y)=(x-b,y)\). The two upper rectangles are exactly exchanged, with label 3 on \([u,u+a]\times[h,W]\) and label 2 on \([u+a,u+L]\times[h,W]\) at the target. Both closed covers are exact. The only full triple contacts are \((u+b,h)\) in the source and \((u+a,h)\) in the target.

On the horizontal seam, reduce coordinates to \([u,u+L)\). Use the upper owner's forward edge (label 2 for \(x<u+b\), label 3 for \(x\ge u+b\)), then the inverse fixed edge. These edges are all legal, including the half-open convention at the common endpoint since the appropriate upper rectangles are closed. The two-step map on source seam coordinates is exactly
\[
                    x\longmapsto u+((x-u+a)\bmod L).
\]
The irrationality gives infinitely many distinct physical source vertices for every such starting point. A path may approach the finite triple set indefinitely without ever reaching it. Both seam endpoints \(x=u,u+L\) are strictly inside the square, so full true rim contact is not needed for the infinite portion of the example.

## 2. Add one wild cycle without changing any orbit on the horizontal seam

Fix \(y_0\in(h,W)\). Use three source centers
\[
   s_0=(u+b,y_0),\qquad s_1=(u+L,y_0),\qquad s_2=(u,y_0)
\]
and three target centers
\[
   t_1=(u+L,y_0),\qquad t_2=(u+a,y_0),\qquad t_3=(u,y_0).
\]
The actual six-edge cycle is
\[
   s_0 \xrightarrow{2} t_1
       \xrightarrow{1^{-1}} s_1
       \xrightarrow{3} t_2
       \xrightarrow{2^{-1}} s_2
       \xrightarrow{1} t_3
       \xrightarrow{3^{-1}} s_0 .
\]
An inverse superscript means traversal from target to source. At the source centers the two available labels are respectively \((2,3)\), \((3,1)\), \((1,2)\); in each tuple the first owns the left half of a sufficiently small chart disk and the second the right half. At target centers the left/right tuples are respectively \((2,1)\), \((3,2)\), \((1,3)\). Thus the two side assignments are the two alternating matchings of the cycle.

Take six equal-radius round disks, disjoint within each placement, avoiding the horizontal seam and the true rim and with the unlisted core absent. Every listed translation carries the entire disk to its matched disk. In each disk use the same centered copy of the [R12 two-color slit modification](../round-12/triple_slit_dense.md), §1. That map is a homeomorphism of a punctured disk onto the disk minus a nondegenerate straight slit, is the identity near the disk boundary, and transforms the two half-disks into two connected open colors each non-locally-connected at interior slit points after closure. This follows there from the nested ellipses and the alternating angular phases. The exact translations commute with the choice of centered copies.

Apply the modified ambient maps to the original open interiors, then take their closures. The modified covers are exact and use the original \(f_i\): on a listed edge the local modifications agree by transport, and unlisted owners have clearance. Off all local windows both modifications are the identity on a core and its mate. Original interiors are connected, miss the deleted centers and have connected open images; these images together are dense, so regular closure gives exact covers with disjoint connected interiors. Original open complements minus their finite deleted sets remain connected; their images are dense in the new open complements, which are therefore connected too. Each label participates in at least one slit and is now non-Jordan.

No edit window contains a third color, so no new triple contact is introduced. The horizontal seam is unchanged, including all of its old infinite physical orbits. The bad slits themselves have just the finite physical six-cycle. This already rules out a purely topological extension of finite full-triple component counts to finite physical orbit counts in the all-wild class.

## 3. A variant in which the singleton triple belongs to an infinite orbit and is closed-bad

Instead of one height, take distinct \(y_n\downarrow h\), for example \(y_n=h+(W-h)2^{-n-1}\). Perform the same six-cycle replacement at each of these heights. Choose the equal template radius at each height less than one tenth of the separation to the neighboring heights, the horizontal seam, all unlisted materials and the true rim. Thus the disk families have vertically separated bands, radii tend to zero and their only accumulation points are the six limiting positions on \(y=h\) in their respective placements.

For precision remove the disk centers **and their limit points** in each old plane, and remove the corresponding slits and limit points in each new plane. Patching the punctured-disk maps with the identity is a homeomorphism between these complements: away from the finitely many accumulation points the family is locally finite. The removed sets are closed, and the slit set is nowhere dense because it is the countable union of straight segments and the limit points. The original interiors avoid all the removed old points (including those on \(y=h\)). On each material interior the maps still intertwine with its actual translation because every window is listed and matched as above; taking regular closures gives exact assignments.

For connected complements, deletion of a countable set from an open connected planar domain preserves path connectedness. For instance cover an old path by a finite chain of small open balls with overlapping interiors and perturb polygonal joining points in the overlap balls to avoid the countably many forbidden lines through deleted points. This gives paths avoiding the deleted set. The modified connected complements off the closed slits and limit points are dense in the whole modified open complements. The same connectedness and regular-closure argument as in §2 applies.

On \(y=h\) the old closed label incidences remain unchanged: at each accumulation point the same upper colors approach through gaps between successive edit heights, and the lower color is unchanged. Any originally absent label has positive clearance from sufficiently nearby windows. Away from these points a neighborhood of a seam point misses all windows. At a slit point there are still just the listed two colors. Hence the two full triple contacts are still singletons.

At the source triple point \((u+b,h)\), labels 2 and 3 are now **closed-bad** by limits of their corresponding actual non-LC slits, while label 1 is still good there; it retains its ordinary closed lower-half collar. Likewise at \((u+a,h)\) in the target. The actual half-open exchange path from \((u+b,h)\) is unchanged and infinite by §1. Thus even one isolated full triple contact can be closed-bad and lie in an infinite **physical closed-owner** orbit. This variant has good-owner leakage at that triple. It does not give an infinite orbit restricted just to bad-owner edges: the latter statement needs a different construction, with a nondegenerate triple bad interval instead of an isolated point.
