# All-direct motions as genuine mirrors: chamber exclusion and signed cap/moment constraints

**Paper results in the all-direct plane-dense lane.** Retain the original arbitrary compact three-label model, regularized connected-interior cores, and the already-proved assertion that every core would be non-Jordan. These are strict geometric rejection tests and a named excluded region, not a solution of the full-plane dense regime. No boundary area hypothesis enters.

## 1. The genuine mirror normalization

Normalize one direct isometry to \(1\). If the two nonidentity maps are rotations with distinct centers \(A,B\), postcompose all target maps with the reflection \(\sigma\) in \(AB\). The three new maps \(r_i\) reverse orientation and fix, respectively, \(AB\), \(A\), and \(B\). An orientation-reversing isometry with a fixed point is a genuine reflection. If an actual relative pair is a nonzero translation, normalize one of its labels to \(1\), leaving a translation and a rotation; take \(\sigma\) through the rotation center perpendicular to the translation. The reflection and its composition with that translation have parallel axes, while the third reflection fixes the center. These cases exhaust the non-common-center all-direct lane once all-translations is excluded. Three pairwise nonparallel mirrors are nonconcurrent (concurrency would give a common fixed point for the direct differences), hence bound a triangle \(K\). When one pair is parallel there is no bounded triangle.

Let \(L_i\) be the new mirrors. Each pair of nonparallel mirrors \(L_i,L_j\) fixes **the same physical pivot** in both placements, \(o_k=L_i\cap L_j\) for the missing label \(k\). Individual reflections are involutions, so formulations exchange \(S,T\) without changing maps.

## 2. Positive-overlap graph and exclusion of either host inside the mirror triangle

In the target the three allowed polygons are \(D_i=T\cap r_iS\). Draw a graph on the three labels, with an edge when \(\operatorname{int}(D_i\cap D_j)\ne\varnothing\). It must be connected. Indeed if a label \(i\) had no edge, every point of \(\operatorname{int}D_i\) away from the finitely many other allowed polygon boundaries is forced to label \(i\). This dense subset gives all of \(D_i\) by closure, since \(D_i\) is convex and has ambient interior (the corresponding actual core has interior). Thus \(r_iA_i=D_i\) is a convex polygonal Jordan region, contradicting the known all-three-non-Jordan reduction. With three graph vertices no isolated vertex implies connectivity. The same proof applies in the source, with \(S\cap r_iT\). Even without that reduction, intersection only at finitely many points across an isolated label would contradict connectedness of the convex target interior with those points removed.

For a pair meeting at pivot \(o_k\), let \(\theta_k\in(0,\pi)\) be the interior angle of \(K\) there and let \(\delta_k=2\min(\theta_k,\pi-\theta_k)\) be the shorter turning angle of the relative rotation \(r_i r_j\). If the angular shadow of a convex host \(P\) viewed from \(o_k\) is contained in an angular interval of width at most \(\delta_k\), then the reflected copies \(r_iP,r_jP\) have no open intersection. In effect \(P\) and its rotation through that angle have angular shadows with at most common endpoints (the pivot itself is harmless). With width strictly less than \(\delta_k\), their only possible intersection is the pivot. In the parallel case, a translation by twice the distance between the axes relates the two reflected copies. Positive area overlap then requires that the width of \(P\) projected along that translation be strictly larger than its length.

**Neither host can be contained in the closed bounded mirror triangle \(K\).** Choose the mirror side opposite the largest angle of \(K\). Both incident corner angles are strictly below \(2\pi/3\), so each corner angle \(\theta\) is strictly less than \(2\min(\theta,\pi-\theta)\). The shadow of \(K\), hence of a host contained in it, fits in those two corner wedges. Thus the reflected copy in the chosen mirror meets the other two only at the corresponding pivots, an isolated graph vertex. This excludes the exact closed chamber, including its boundary; the strict shadows also give an open set of nearby geometric exclusions when the host stays away from the pivots.

There is an explicit centroid-scale screen. If \(P\) has circumcenter \(c_P\) and radius \(R_P\), an edge of its allowed overlap graph at the pivot \(o_k\) requires positive overlap of the enclosing reflected disks, so
\[
  |c_P-o_k|<R_P/\sin\theta_k.
\]
Indeed the distance between the reflected centers is \(2|c_P-o_k|\sin\theta_k\). Connectivity requires \(c_P\) to belong to at least two of these open pivot disks, in each placement. If \(R_K\) is the circumradius of \(K\), the sine law gives the necessary scale condition
\[
 R_K<\min(R_S,R_T)\max_{\{p,q,r\}=\{1,2,3\}}
              \frac{\csc\theta_p+\csc\theta_q}{2\sin\theta_r}.
\]
These are cheap rejections, not converses; the actual overlap graph also needs the indicated third polygon \(T\) or \(S\).

## 3. Signed radial flux is confined to the correct side of the opposite mirror

Orient the signed distances \(d_k(x)\) inward to \(K\), and put \(a_k=d_k(o_k)>0\), the positive altitude. The mirror formula gives the exact identity
\[
 |r_k x-o_k|^2-|x-o_k|^2=4a_k d_k(x).                              \tag{3.1}
\]
Use any supported allocation \(\mu_i\), so \(\sum_i\mu_i=1_S\,dx\), \(\sum_i(r_i)_*\mu_i=1_T\,dx\). The compact-relation/Følner proof applies to this group as well (abelian translation subgroup and a virtually abelian orthogonal quotient). For an outer cap around \(o_k\) the paired labels preserve radius. Thus positive \(S\)-minus-\(T\) cap deficit can only be supplied by the omitted label sourced in \(d_k<0\), crossing inward in radial value, whereas negative deficit can only be supplied from \(d_k>0\). This sharpens the joint cap cuts of [the rotation-pivot note](rotation_pivot_outer_annulus.md). In particular if \(S\subset\{d_k\ge0\}\), its entire radial distribution about \(o_k\) must be stochastically dominated by \(T\)'s; the reverse holds with \(T\) in that halfplane. These one-side conditions need not place a host inside \(K\).

An immediate area bound is
\[
  \mu_k(S)\le |S\cap\{d_k<0\}|+|T\cap\{d_k<0\}|,
\]
since every crossing under \(r_k\) changes the sign of \(d_k\), and its axis has area zero. Combine with the earlier uniform positive mass floor for each label at a fixed noncongruent host pair if desired.

## 4. Barycentric labelled moments give a finite polyhedral cut

Put \(\lambda_k=d_k/a_k\), the barycentric coordinate affine on the entire plane. For \(D=S,T\) let \(M_D(o)=\int_D|x-o|^2\,dx\). Equation (3.1) gives one exact signed moment for each label:
\[
           m_k:=\int_S\lambda_k\,d\mu_k
                   =\frac{M_T(o_k)-M_S(o_k)}{4a_k^2}.              \tag{4.1}
\]
For each \(x\in S\) define the geometrically eligible set \(I(x)=\{i:r_i x\in T\}\), assumed nonempty or point cover already fails. For every real three-vector \(b\), a necessary bound is
\[
 \int_S\min_{i\in I(x)} b_i\lambda_i(x)\,dx
 \ \le \sum_i b_i m_i
 \ \le \int_S\max_{i\in I(x)} b_i\lambda_i(x)\,dx.                  \tag{4.2}
\]
Indeed the densities of \(\mu_i\) form a simplex over \(I(x)\) almost everywhere. For fixed algebraic geometry and \(b\), this is exactly a finite polygonal calculation: split by the allowed polygon edges and the affine comparison lines, then integrate affine functions. It is not a guessed centroid assignment. The radial moments here are explicit: for a regular \(n\)-gon of circumradius \(R\) and centroid \(c\),
\[
 M_D(o)= |D|\,\bigl(|c-o|^2+R^2(2+\cos(2\pi/n))/6\bigr)
\]
by congruent fan triangles about \(c\). The weighted identity applied to equal common centroids in the triangle-to-square case has \(M_T(o_k)-M_S(o_k)<0\) for every pivot: each label must use source material strictly beyond its own mirror side. This is a genuine additional three-side constraint even when neither whole host fits in \(K\).

## 5. Finite rotation-pair angular Hall

For a pair \(i,j\) with common pivot and finite relative rotation order \(q\), postcompose by \(r_i\) to normalize the two labels to \(1,g=r_i r_j\), and write \(h=r_i r_k\) for the omitted map. For generic \(x\) index the distinct noncentral points \(x_j=g^j x\) by \(\mathbb Z/q\). Along this circle orbit the two direct labels can only go from site \(j\) to \(j\) or \(j+1\). Thus for every consecutive block \(I\), positive integer deficit
\[
   \#\{j\in I:x_j\in S\}-\#\{j\in I\cup(I+1):x_j\in r_iT\}
\]
must go through the omitted label from within \(I\), and cannot exceed the number of its geometrically eligible sites there. Reversed blocks give the inverse inequality. If omitted labels are absent on the orbit, total occupancies agree and the block inequalities suffice for exact orbit matching: every proper subset of the cyclic index set is a union of separated consecutive blocks, and their outgoing neighborhoods \(I\cup(I+1)\) are disjoint or can be tested as entire contiguous larger blocks. This finite angular test is stronger than only comparing total angular interval widths. For polygonal input the needed bit patterns are constant off the finite arrangement of all rotated tested host boundaries, so any strict failure there is robust and excludes an actual witness. It does not assign the omitted labels coherently across different orbits and is not sufficient for three connected cores.


## 6. Concentric quantitative mirror-size bound

Assume the two equal-area hosts share centroid \(c\) in this reflection normalization. Relabel source and target if necessary so that their mean centered squared radii satisfy \(\nu_S>\nu_T\); all individual maps are involutions. Let \(r_{\rm in}\) be the inradius of \(K\). Every pivot has \(M_T(o_k)-M_S(o_k)=A(\nu_T-\nu_S)\), \(A=|S|=|T|\). The altitudes obey \(\sum_k 1/a_k=1/r_{\rm in}\) (each altitude is twice the triangle area divided by its opposite side). Consequently
\[
 \frac{A(\nu_S-\nu_T)}{4r_{\rm in}}
    =-\sum_k\int_S d_k(x)\,d\mu_k(x)
    \ \le\ \int_S \bigl(|x-c|-\min_k d_k(c)\bigr)\,dx
    \ \le\ A\bigl(\sqrt{\nu_S}-\min_k d_k(c)\bigr).
\]
The pointwise bound uses the simplex constraint and \(d_k(x)\ge d_k(c)-|x-c|\). The last step is Cauchy–Schwarz. If the last right-hand side is nonpositive there is already a contradiction. For a common centroid in \(K\), this gives \(r_{\rm in}\ge(\nu_S-\nu_T)/(4\sqrt{\nu_S})\). With no assumption on the centroid's place relative to \(K\), each nonempty open ownership forces the two host enclosing disks to overlap after that mirror; thus \(|d_k(c)|<(R_S+R_T)/2\). This gives the weaker but unconditional-in-\(c\) strict bound
\[
 r_{\rm in}>\frac{\nu_S-\nu_T}{4(\sqrt{\nu_S}+(R_S+R_T)/2)}.
\]
For unit area triangle against square, the two mean squared radii are \(1/(3\sqrt3)\) and \(1/6\). The bounds are approximately \(0.014693\) when the common centroid lies inside \(K\), and \(0.0052365\) anywhere. They bound the convex mirror triangle's inradius in this normalization, not a translation period.

## 7. Pivot availability and the precise anchoring strength

Every full-plane-dense case has a rotational pivot, including mixed orientations. Normalize the unique equal-sign pair in a mixed case to \(1,g\). If \(g=\tau_v\) were a translation and the opposite-sign map were \(h(x)=Rx+t\), its linear reflection \(R\) would give translation subgroup generated by \(v,Rv,t+Rt\): reduce all words to a translation times \(1\) or \(h\), using conjugation by \(h\). Perpendicular to the fixed axis of \(R\), these generate only integer multiples of \(v_\perp\), a discrete transverse projection. The translation closure could not be the full plane. Thus \(g\) is a nonidentity rotation. This recovers the group-classification fact of R03 and shows directly why the pivot cap argument applies to mixed signs too.

For the all-direct case, whenever all three linear parts are distinct there is a pivot for every relative pair, so the preceding rotation-pivot result applies with **each** omitted label:

- If one host radius at a pivot is strictly larger than the other's, *every* farthest vertex in that host has neither of the two paired images available. Compactness excludes their images for a neighborhood of that vertex as well. The omitted label is the exclusive actual owner of that entire source or target tip neighborhood. Such a vertex cannot be an anchor for another label in the same placement.
- If the two radii are equal and the tail profiles differ, the sign of their first unequal analytic coefficient chooses the placement in which the omitted label is forced arbitrarily close to the extrema. In particular the first comparison is \(\frac12\sum_v(\tan\beta_{v,2}-\tan\beta_{v,1})\), the coefficient of \(\varepsilon^2\) in the outer cap area about the pivot. A positive source-minus-target coefficient anchors the omitted label at at least one source extreme vertex, and a negative one in the target. With a unique farthest vertex in that placement the anchor is unique. These equal-radius anchors need not be exclusive. A closed vertex can support multiple labels; no counting contradiction based solely on three equal-radius anchors is claimed.
- If the equal-radius tail profiles also coincide for different regular hosts, the only possibility is the local triangle/hexagon case. It breaks into the precisely aligned \(\pm60^\circ\) exceptional matching and the misaligned case, which forces a triangle tip neighborhood by absence of its paired extreme images. No assertion that this local exception is a global dissection is made.

**Length normalization check for the numeric constants in §6.** With triangle *side* one instead of *area* one, the common area is \(\sqrt3/4\), so all the preceding length bounds are multiplied by \(\sqrt{\sqrt3/4}\). In the unit-side convention \(\nu_S=1/12,\ \nu_T=\sqrt3/24,\ R_S=1/\sqrt3,\ R_T=\sqrt{\sqrt3/8}\). The exact inside bound is \((2\sqrt3-3)/48\approx0.00966878365\), and the no-location strict bound is
\[
  \frac{2-\sqrt3}{24(4/\sqrt3+2\sqrt{\sqrt3/8})}\approx0.00344584236.
\]
The values \(0.01469337,0.00523655\) in §6 are the area-one values, not unit-side values.
