# Rotation-pivot outer annuli: a forced third-label extreme vertex

**Classical local exclusion valid in plane-dense, finite-angle, and general rotation-pair settings.** Use exact compact regular-closed three-core covers, disjoint ambient interiors in each placement, all reflections permitted. The normalized maps are \(1,g,h\), where \(g\) is a nonidentity rotation about \(o\); no assumption on \(h\)'s determinant or linear part is needed. This does not assert that arbitrary infinite physical orbits return, or solve the plane-dense case.

Let \(R\) be the maximal distance from \(o\) to either host. Except for the exact local triangle–hexagon configuration described below, at least one outermost host vertex, i.e. a vertex at distance \(R\), belongs to the **third** closed owner \(A_h\) (source) or \(hA_h\) (target). In particular the statement can exclude configurations even if every host vertex has a geometrically eligible mate under one of the three actual maps. The stronger statements below quantify the radial burden and combine multiple pivots.

## 1. Cyclic-window radial Hall inequality, even with positive-area frontiers

For a nonnegative bounded compactly supported radial weight \(w(|x-o|)\), write \(S_w=\int_S w\), \(T_w=\int_T w\). Then
\[
 \int_{S}w-\int_Tw\ \le\ \int_{A_h}w,\qquad
 \int_Tw-\int_Sw\ \le\ \int_{hA_h}w.                              \tag{1}
\]
Indeed, choose \(x\) in the dense generic set whose whole \(g\)-orbit avoids the host and core frontiers. Put \(x_j=g^j x\) and let \(a_j\) denote the indicator of the \(g\)-owner at \(x_j\) on the source. Exact unique ownership there gives
\[
 1_S(x_j)-1_T(x_j)=a_j-a_{j-1}+1_{A_h}(x_j)-1_{hA_h}(x_j).
\]
Sum for \(-N\le j\le N\). To upper bound the host difference drop the last negative term and bound the telescoped term by 1; for the other direction drop the other third-owner term. The resulting upper bound is upper semicontinuous, as a finite sum of indicators of closed sets plus 1. The host difference on the left is locally constant off the finitely many rotated host rims, so the inequalities extend off those null rims by density. Integrate against \(w\); every rotated weight is unchanged. Divide by \(2N+1\), then let \(N\to\infty\). This works even if the linear part of \(g\) has finite order, by counting the formal indices. No seam is assumed null. If a supported fractional area allocation is used, (1) holds with its third-label measure and the pushed-forward measure instead of the closed areas.

If neither third owner reaches radius \(R\), compactness gives an outer annulus on which they are both absent. Equation (1) for all weights on that annulus forces equal radial angular widths there (at first a.e., then everywhere in a smaller annulus by continuity). In particular both hosts have the same extremal radius \(R\), since otherwise the larger one has a positive-width open terminal band.

## 2. Analytic profile of a farthest vertex

Translate \(o\) to zero. At a farthest vertex \(v\) of radius \(R\), write each inward unit edge ray as
\[
  \omega(\beta)=-\cos\beta\,\hat r+\sin\beta\,\hat\theta,\qquad
  -\pi/2<\beta_1<\beta_2<\pi/2 .
\]
The strict interval follows because an adjacent vertex \(u\ne v\) satisfies \(|u|\le |v|\), whence \(v\cdot(u-v)\le-|u-v|^2/2<0\). Set \(s_j=\sin\beta_j\). For radii \(r<R\) sufficiently close to \(R\), the two edge–circle intersections bordering the tip have angular offsets
\[
  \theta_j(r)=\arcsin((R/r)s_j)-\beta_j .
\]
In fact the edge line is \(r\sin(\theta+\beta_j)=R\sin\beta_j\), and the chosen branch is the one at \(v\). All near-extreme circular portions of the convex host are these finitely many disjoint tip arcs. Thus the angular profile is the sum of \(\theta_2-\theta_1\) over its farthest vertices.

Suppose the two profiles agree on an outer interval. Put \(z=R/r\). Each arc-sine function is real analytic on a common interval about \([0,1]\), since \(|s_j|<1\). Subtract profiles and analytically continue the identity down to \(z=0\). There the arc-sines vanish. Hence the sums of the **interior angles at the farthest vertices** agree. In fact the signed coefficient of each distinct positive magnitude \(|s_j|\) agrees separately, treating \(\arcsin(-s z)=-\arcsin(s z)\). For if a finite linear combination of distinct positive-magnitude arc-sines is zero, its odd Taylor coefficients, after dividing by their nonzero universal factors, give a Vandermonde system on the distinct squares, with weights multiplied by the respective positive magnitudes.

## 3. Classify the only unequal regular-host tail profile

For a regular \(n\)-gon the number of farthest vertices from \(o\) is 1 or 2 adjacent vertices unless \(o\) is its center, when it is \(n\). The interior angle is \(\pi(1-2/n)\). If neither host is centered at \(o\), equality of summed extreme angles for different side counts therefore requires \(2(1-2/m)=1-2/n\), hence \(m=3,n=6\), with two triangle tips and one hexagon tip. If just one host is centered at \(o\), its total is \((m-2)\pi\), and since the other total is less than \(2\pi\), only \(m=3\) is possible. The other host must then have two tips and \(n=4\). Both centered is impossible for distinct side counts.

In the centered triangle, each extreme tip has \(\beta_j=\pm\pi/6\), giving total coefficient 6 at \(|s|=1/2\). The two square tips have only four endpoint terms, so cannot match. For the two-tip triangle versus one-tip hexagon, the reflection through the reference point and triangle center interchanges the two triangle tips, so every triangle coefficient is even. The one hexagon tip has two endpoint terms. By strict \(\beta_1<\beta_2\), the only way both coefficients can be even is opposite \(\beta\)'s, giving coefficient 2. Thus the radial direction bisects its tip and \(\beta_1=-\pi/3,\beta_2=\pi/3\). For one triangle tip the two endpoint terms must yield coefficient 1 at magnitude \(\sqrt3/2\) and zero elsewhere. This forces one zero \(\beta\) and the other \(\pm\pi/3\). The inward radial ray at each of the tied triangle tips therefore follows one of its sides. By reflection symmetry those sides either are both the common edge, putting \(o\) at its midpoint (impossible, since the third apex would be farther), or are the two other edges, putting \(o\) at their third apex.

If both third owners avoid the extreme radius, the two triangle extreme vertices must correspond to the single hexagon extreme vertex by the two direct maps. This uses one occurrence of each map since both are injective. Thus the rotation angle of \(g\) is \(\pm\pi/3\), with the alignment of the participating extreme vertices. If the bare radial profiles agree but this direct alignment fails, some farthest triangle vertex has neither direct image in the hexagon (use inverses when the triangle is target); compactness then forces the entire sufficiently small triangle tip neighborhood through the third map.

The local exception is real, although no global cover follows. With triangle \(o=(0,0)\), its other tips \((1,0)\), \((1/2,\sqrt3/2)\), choose a regular hexagon of circumradius \(1/\sqrt6\) with center \((1-1/\sqrt6,0)\) and single farthest tip \((1,0)\). Rotating the second triangle tip through \(-\pi/3\) exactly fuses its outer annular sector with the fixed first sector into the hexagon's sector, up to the common dividing ray. The hosts have equal area. This is a local matching only.

## 4. Quantitative burden if profiles are different

If one maximal radius is strictly larger, the angular width of its farthest tips is linear to first order with positive coefficient in \(R-r\) (the difference of the two tangents of the ordered \(\beta\)'s is positive); its tail area is at least \(C\varepsilon^2\) for sufficiently small \(\varepsilon>0\). By (1) the corresponding third owner has at least this much closed area in the outer radius-\(\varepsilon\) cap.

For equal \(R\), let \(M\) count distinct *nonzero* \(|\sin\beta_j|\) among the two hosts' farthest tips. If the two arc profiles differ, their difference \(F(z)\) vanishes at \(z=1\) and has vanishing order at most \(M\). Indeed \(F'(z)\) is a linear combination of \(s(1-s^2z^2)^{-1/2}\) for these positive \(s\). Taking the first \(M\) derivatives in \(t=z^2\) at \(t=1\) gives a Vandermonde system on \(s^2/(1-s^2)\): the derivatives of order \(j\) supply that node to power \(j\) times \(s(1-s^2)^{-1/2}(1/2)_j\). They cannot all vanish for a nonzero coefficient vector. The analytic sign is therefore fixed near \(R\), and integrating (1) gives a burden at least \(C\varepsilon^{M+1}\) in the corresponding placement for small \(\varepsilon\). The constant depends on these actual geometries. Here \(M\le8\) if neither is centered, \(M\le5\) if one is centered, and \(M\le2\) if both are centered. This argument only claims closed-area or supported fractional mass; it does not silently replace that by area of an interior.

## 5. Simultaneous relative pivots

For any actual pair \(i,j\) whose relative motion is a nonidentity rotation, let \(o_{ij}\) be its source coincidence center and \(z_{ij}=f_i(o_{ij})=f_j(o_{ij})\) its target coincidence center. Normalizing by \(f_i\) brings this pair into the preceding proof. Define the maximal source and target radii \(R_S^{ij},R_T^{ij}\) about these respective centers. In particular all points of
\[
 S\setminus\overline B(o_{ij},R_T^{ij})
\]
are geometrically forced to the missing third label, since both pair images have that preserved radius; similarly all points of \(T\setminus\overline B(z_{ij},R_S^{ij})\) are forced in the target. Overlap of two such strict regions in one placement for two distinct missing labels is impossible, without any wild-boundary assumption.

If all three relative pairs are rotations and all three strict comparisons favor the same host, then their farthest vertex sets in that host must be pairwise disjoint. This gives a robust angular exclusion: if those three pivot points, as viewed from the favored \(n\)-gon center, all lie in an angular interval of length strictly less than \(2\pi/n\), at most two distinct extreme vertices occur. Indeed farthest-vertex directions partition the circle into equal sectors of width \(2\pi/n\), with two farthest vertices at a common endpoint. Thus two distinct omitted labels would be forced at the same vertex. If one pivot at the favored host's center instead, its whole vertex set is extreme and already conflicts with any other strictly favored comparison in that placement. These restrictions are sufficient rejection tests, not a claim that one of their hypotheses is automatic for every triple of plane-dense motions.


## 6. Joint radial Hall cuts for all pivots

The simultaneous constraint is not limited to a whole forced tip. Fix at most one radial cut \(r_p\) for each actual rotation pivot pair \(p\), with omitted label \(k_p\). Let \(S_p,T_p\) be the two physical outer caps at that cut, centered at \(o_p,z_p\) respectively, and let \(\Delta_p=|S_p|-|T_p|\). The exact supported fractional allocation \(\mu_i\) of R08 §2.1 is valid also in the plane-dense group: the proof uses only Følner finite generic matching and compactness, and a subgroup of plane isometries is amenable as an abstract group (abelian translations and a virtually abelian orthogonal quotient). Distinct graph maps can be split measurably; isolated or line coincidences have zero first area marginal and pose no issue. In particular \(\sum_i\mu_i\) is area on \(S\) and each \(\mu_i\) is supported in \(S\cap f_i^{-1}T\).

The paired moves carry their radial cap exactly to the opposite radial cap, so
\[
 \Delta_p=\mu_{k_p}(S_p\setminus f_{k_p}^{-1}T_p)
          -\mu_{k_p}(f_{k_p}^{-1}T_p\setminus S_p).
\]
For \(\Delta_p>0\) use \(E_p=S_p\setminus f_{k_p}^{-1}T_p\); for \(\Delta_p<0\) use \(E_p=f_{k_p}^{-1}T_p\setminus S_p\); in both cases intersect with \(S\cap f_{k_p}^{-1}T\), and omit zero deficits. Thus \(|\Delta_p|\le\mu_{k_p}(E_p)\). The missing labels are distinct for the three different pairs, so every subset \(J\) obeys the joint Hall bound
\[
                     \sum_{p\in J}|\Delta_p|\le\Big|\bigcup_{p\in J}E_p\Big|.  \tag{2}
\]
Equivalently, for any nonnegative finite weights \(\lambda_p\),
\[
 \sum_p\lambda_p|\Delta_p|
   \le \int_S\max\bigl(\{\lambda_p:x\in E_p\}\cup\{0\}\bigr)\,dx.
\]
The weighted form follows by the pointwise sum-of-densities bound, or by layer-caking the subset form. These crossing domains, not the whole source caps, are the actual capacities. Target deficits have already been pulled to the same source plane, so positive and negative signed cuts can be combined directly.

There is a finite leading-area test near common extrema in each placement. For a pivot with common extreme radius \(R_p>0\), use \(r_p=R_p-\varepsilon\). At a source farthest vertex \(v\), after translating to \(v\) and scaling by \(1/\varepsilon\), the cap converges in area to the triangle
\[
 \big\{z\in\operatorname{Tan}(S,v): \ \hat r_v\cdot z\ge -1\big\},
 \qquad \hat r_v=(v-o_p)/R_p .
\]
Here \(\operatorname{Tan}(S,v)\) is the usual closed angular cone of the convex host. Both its rays have strictly negative radial projection, so the triangle is bounded. Its area is \(\frac12(\tan\beta_2-\tan\beta_1)\), by intersecting the rays with \(\hat r_v\cdot z=-1\). The same holds for the target cap. It follows directly from expanding the square of \(|v-o_p+\varepsilon z|\); outside the displayed straight boundaries, the indicator converges pointwise, with uniform boundedness of the tip rescalings. Each candidate base site in the source plane is a source extreme vertex or an inverse omitted-map image of a target extreme vertex. At that site, take unions and differences of the indicated source and pulled-back target triangles, intersecting with the tangent cones of the geometric eligibility region when the site is on its boundary. If a site is outside the corresponding closed host relation it contributes zero. Distinct fixed sites have disjoint sufficiently small neighborhoods. After division by \(\varepsilon^2\), (2) therefore becomes an explicit finite inequality on these tangent triangles at each relevant subset of pivots (provided one uses the stable signs of nonzero leading deficits). This gives a computable strict rejection even if no individual comparison forces a full apex sector. No claim is made that all remaining dense-plane motions violate one of these joint cuts.
