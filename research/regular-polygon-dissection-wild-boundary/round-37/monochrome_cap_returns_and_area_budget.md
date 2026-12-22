# A single shared word transports each open cap, with a finite area budget

Work in coordinates in which one actual material \(A_i\) is stationary, so the two solid hosts are \(S,T\), the other motions are \(g_j,g_k\), and \(L=S\cap T\). Assume the actual source pair contact \(A_j\cap A_k\subset A_i\), as in the one-remote triangle case. No corresponding split is required on the target. This is a necessary test for **actual** connected-interior cores. Merely transporting an area allocation would not imply the shared next label.

## The deterministic open packet

Take any finite collection of disjoint nonempty open convex patches \(C_b\subset\operatorname{int}S\setminus T\). The cap lies outside \(A_i\); hence everywhere in its connected interior there is exactly one of the two other source labels \(j,k\), and the entire cap lies in that label's genuine open interior. Put \(P_{b,0}=C_b\). Inductively, whenever \(P_{b,t}\ne\varnothing\), there is a **single** label \(l_{b,t}\in\{j,k\}\) such that
\[
 P_{b,t}\subset U_{l_{b,t}},\qquad
 J_{b,t}=g_{l_{b,t}}P_{b,t}\subset\operatorname{int} T,\qquad
 P_{b,t+1}=J_{b,t}\cap\operatorname{int}S .
\]
Stop this root if its new open set is empty. The image \(J_{b,t}\) is open convex and belongs to the target open interior of this label; it is disjoint from the target's **closed** stationary material \(A_i\). Its intersection with the open convex source is still convex, so lies entirely in one of \(U_j,U_k\). For the last assertion, an interior source point outside \(A_i\) cannot belong to both other cores. It therefore has a neighborhood in its unique remaining core. Openness, not smoothness or smallness of the patches, is essential. At a given stage, different points of this one nonempty re-entry polygon cannot choose different onward physical labels. If the source-only caps are polygonal then all these open packets are interiors of polygons; testing all their vertices against a closed solid is legitimate by closure. Stages from distinct roots can have different words.

**All the nonempty images \(J_{b,t}\), including different times, have pairwise disjoint open interiors.** If two meet, their incoming labels must coincide by disjoint open target interiors. Invert that one isometry. If both indices are positive, an intersection of the preceding images follows from \(P_{b,t}\subset J_{b,t-1}\), and the argument repeats. At a zero index and a positive one, one preimage is outside \(T\) and the other is inside. At two zero indices from different roots the original caps were disjoint. These exhaust the cases. The same applies to all re-entry sets \(P_{b,t}\) for \(t\ge1\) in the common region \(L\).

Consequently
\[
 \sum_{b,t\ge0}|J_{b,t}|\le |T|,\qquad
 \sum_{b,t\ge1}|P_{b,t}|\le |L|,\qquad
 |P_{b,N}|\le |L|/N.
\]
The vertical bars denote ordinary planar area of the *explicit convex patches*. The last bound uses monotonicity of their areas along each root, not a bound on trajectory length. It permits isolated or zero-area infinite survivors. Let \(G\) be a designated part of \(\operatorname{int}T\setminus S\); suppose the rest of this target-only region has area at most \(e\). Over the first \(N\) images of any one root, a total area of at least
\[
               |C_b|-e-|L|/N                                                \tag{1}
\]
is delivered into \(G\). Indeed the root loses exactly the area of each image outside \(S\) when intersected with \(\operatorname{int}S\); the polygon rim of the known host has zero area. Summing telescopes to \(|C_b|-|P_{b,N}|\), and the disjoint images can deposit at most \(e\) in the other region. This does **not** assert anything about the area of an unknown material frontier. If the lower bound is positive and \(G\) is open, one of the finitely many images meets it in an open patch. If the roots cover the source-only region up to measure zero and the hosts have equal area, their countably many terminal deposits cover the target-only region up to measure zero; this need not produce finite termination or connected components for a newly chosen allocation.

## When the uniquely remote material is the true square-corner tip

Assume a hypothetical triangle–square witness, with unit square \([0,1]^2\), whose **own** remote triangular-tip label lands at its corner \(A=(0,0)\). Its forced true sector is tangent; fix the incident source side along the positive horizontal square edge by symmetry. Set
\[
 h=3^{1/4},\quad L_0=2/h,\quad V=(L_0,0),\quad W=(L_0/2,h),\quad
 z=2h-\sqrt3,\quad u=(2h-1)/\sqrt3 .
\]
In the stationary coordinates the triangular host has vertices \(A,V,W\); the source-only pieces are the open triangles
\[
 C_V=\operatorname{int}\triangle((1,0),V,(1,z)),\qquad
 C_W=\operatorname{int}\triangle((1/\sqrt3,1),W,(u,1)).
\]
They are wholly in the other labels carrying \(V,W\), by the [single remote cap lemma](single_remote_bad_continuum_and_corner_transfer.md). The target-only open pieces are the large triangle \(G_D=\{(x,y)\in(0,1)^2:y>\sqrt3 x\}\) at \(D=(0,1)\), and the little corner triangle \(G_C\) at \((1,1)\) cut off by the opposite source edge. There is no overlap between them. The areas are
\[
 s_V=(L_0-1)z/2,\quad s_W=(h-1)^2/\sqrt3,\quad
 e=|G_C|=(1-z)(1-u)/2,\quad |L|=1-s_V-s_W.
\]
In particular the first **four** images of \(C_V\) and the first **thirteen** of \(C_W\) must each supply an open patch to the **same** region \(G_D\). For margin checks, \(|L|<0.70846,\ e<0.00289,\ s_V>0.23386,\ s_W>0.05767\). These follow by positive rational interval arithmetic on the four displayed expressions using \(13160740/10^7<h<13160741/10^7,\ 17320508/10^7<\sqrt3<17320509/10^7\), whose endpoint powers bracket 3. Formula (1) gives respectively \(>0.0538\) and \(>0.00028\) area. These are necessary finite-horizon, physical common-word conditions not involving area measurements of wild seams. They do not exclude this entire pose stratum. A cap word may terminate after a partial deposit or require many further stages.

## Finite number of common-region components

The same stationary coordinate system gives a related topological bound even without the split assumption. The physical contact of \(A_i\) with the rim of the convex lens \(L\) is precisely the union of its contacts with the two true rims; each is at most two arcs or points by [R14](../round-14/finite_contact_ledger.md). The lens has nonempty interior (it contains \(U_i\)). The union is nonempty by [the two-solid-cover theorem](no_two_isometry_mutual_solid_covers.md), and is proper in the residual three-non-Jordan case: if it were the full lens rim, connectedness of the complement of \(A_i\) would force \(A_i=L\). Thus this union on \(\partial L\) has \(1\le k\le4\) components. The number of components of \(\operatorname{int}L\setminus A_i\) is exactly \(k\): use Mayer–Vietoris on \(A_i\) and the closed exterior of \(L\) in the sphere, and Alexander duality, as in the R14 rim calculation. Each interior component is adjacent to one distinct open complementary rim gap: a path in the connected open complement of \(A_i\) from that interior component to the exterior exits through such a gap, each open gap has a single inward neighbor, and the counts agree. A source split makes each such component source-monochromatic. If the same stationary color also splits the target, each component has one fixed ordered pair of source and target names. It is not claimed that these open components have locally connected boundaries or that a given actual isometry maps each one onto another whole component.