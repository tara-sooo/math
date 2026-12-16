# Sheared tip overlap and a forced reflected hole

**Classical continuum tests** in the proper-nondiscrete equal-area regular square–hexagon problem. Use unit hexagon side and the normalization and notation of [direct caps](direct_cap_lattice_obstruction.md), including its audited target cap \(K_0+d\). Both tests use only exact closed ownership and actual moves. They do not assume finite or null-area piece frontiers.

Write the source centered radius \(x=\cos\theta_H\), the two positive intermediate heights \(u=(x+\sqrt3\sin\theta_H)/2\) and \(v=(x-\sqrt3\sin\theta_H)/2\) with \(x=u+v\). For the square \(p\ge q>0\) are the vertical side projections, \(A=p^2+q^2=3\sqrt3/2\), \(H=(p+q)/2\), \(K_Q=(p-q)/2\). Let the centers be \(c,C\), chosen as in the preceding note so \(c\ge-d/2,C\ge0\), \(C+H=c+x+e\), \(0\le e\le d\). Set \(k_0=\max(x,2H-x-e)\), \(K_0=k_0-c\).

## 1. Shear the direct motion to a vertical shift

In coordinates \(\xi=X-\mu y\), \(\mu=a/d\), the two direct maps shift physical height by zero or \(d\) and preserve \(\xi\). Above \(K_0\) no reflected edge is eligible in either placement. For each polygon use \(\lambda_L,\lambda_R\) for the original \(X\)-on-\(y\) slopes of its two top-apex sides, ordered so \(\lambda_L\ge\lambda_R\). If its top is strictly above the source threshold \(K_0\) or target threshold \(K_0+d\) respectively, then
\[
                           \lambda_R\le\mu\le\lambda_L .
\]
Indeed take generic points of each top-apex side above the largest nonapex vertex and its threshold. A direct two-probe upward path cannot terminate on an opposite side because all its points are below the chosen height; target/source directions are disjoint and a same-side endpoint has the same charge. Thus the downward conclusion of the cap test holds on both arms. Taking their endpoints at the apex puts the vector \(-g\) in its inward cone. This argument does not use a field restriction on \(a/d\). In the resulting shear coordinate the apex section intervals are nested as height increases, because their left/right slopes are \(\lambda_L-\mu\ge0\) and \(\lambda_R-\mu\le0\).

On the common interval of heights above \(K_0,c+u,C+K_Q\) and below \(\min(c+x,C+H-d)\), exact two-way cover now gives
\[
                         I_T(y+d)\subset I_S(y)\subset I_T(y)
\]
in shear coordinates. For the right inclusion use the two attainable target intervals and their nesting. For the left inclusion reverse the two allowable direct edges from \(T(y+d)\), using the nesting in the source (an above-apex interval is empty). The interval length, when positive, is
\[
 \ell_Q=\min(2c+x+e-d-k_0,\ v+e-d,\ q-d).
\]
At its left endpoint the difference \(L_S-L_T\) lies in \([0,d(\lambda_{Q,L}-\mu)]\), and at its right endpoint \(R_T-R_S\) lies in \([0,d(\mu-\lambda_{Q,R})]\). Their affine ranges over the height interval give
\[
 \ell_Q\bigl(|\lambda_{H,L}-\lambda_{Q,L}|+|\lambda_{H,R}-\lambda_{Q,R}|\bigr)
                 \le d(\lambda_{Q,L}-\lambda_{Q,R}).
\]
Shorten the common height interval to below both top heights minus \(d\). Now \(I_S(y+d)\subset I_T(y+d)\subset I_S(y)\) and the analogous bound has \(\ell_H=\min(2c+x-d-k_0,v-d,q-e-d)\) and right side \(d(\lambda_{H,L}-\lambda_{H,R})\).

The hexagon's sorted absolute tip slopes are \(A_H=\tan(\pi/3+\theta_H)\), \(B_H=\tan(\pi/3-\theta_H)\), the square's are \(A_Q=p/q\), \(B_Q=q/p\). A reflection reverses which absolute slope is on which side. The minimum over the two relative signs is \(|A_H-A_Q|+|B_H-B_Q|\) by the elementary sorted \(L^1\) pairing inequality. Multiplying by \(2uvpq\), define
\[
 {\cal M}=u p\,|(\sqrt3x+\sin\theta_H)q-2v p|
          +v q\,|(\sqrt3x-\sin\theta_H)p-2u q| .
\]
The necessary tests become, whenever the respective \(\ell\) is positive,
\[
                         \ell_Q{\cal M}\le2d u v A,\qquad
                         \ell_H{\cal M}\le d\sqrt3\,p q.
\]
Here \(A_H+B_H=\sqrt3/(2uv)\). Denominator clearing is convenient for rigorous interval bounds. With a horizontal hexagon side \(v=0\), neither positive-length test applies; that family has already been excluded separately.

## 2. A forced reflected hole cannot persist deep inside a mixed-height band

For a source polygon with height center \(c\) and halfheight \(x\), define its near negative support radius \(m=x-c\). Let the target center and halfheight be \(C,H\), with negative support radius \(r_-=H-C\). At positive heights \(y>m\), target negative points have **only** the reflected incoming label: their fixed and downward reverse direct preimages are below the source. Consequently the source outlet to target negative height is the whole interval
\[
                      J_y=h^{-1}(T\cap\{Y=-y\}),
\]
regarded at source height \(y\) and in shear coordinates. It lies in the source slice, and its relative interior consists of **open** reflected material at the interior heights under discussion, by unique eligibility of the opposite target open cap. At the same time target positive points at heights \(y,y+d\) have no reflected preimage, again because the source negative levels are absent.

Use an open band with \(y>m\), \(y>C+K_{\rm tgt}\) and \(y+d< C+H\), where \(K_{\rm tgt}\) is the target's largest nonapex centered vertex height. If \(C\ge0\) this puts both signed target rims in their two tip-linear ranges (when \(y+d<r_-\)). Write the actual positive tip slopes as \(A_+=\lambda_L>0\), \(\lambda_R=-B_+<0\). The hole \(J_y\) has left/right slopes \(B_+-\mu,-A_+-\mu\): the unshifted negative tip is the central reflection of the positive tip and the evaluation height is \(-y\). Put \(M=\max(A_+,B_+)\).

The interior of the interval \(J_y\cap J_{y+d}\) must miss the target positive slice at \(y+d\): at a common shear coordinate its only possible source sites are \((\xi,y)\) and \((\xi,y+d)\), both already allocated to the reflected negative cap. If
\[
                   |J_y|>d\max(2M,M+|\mu|),
\]
this intersection is nondegenerate. If it lies to the left of the target slice, then the left hole endpoint at height \(y\) has to agree with the left source endpoint. Indeed otherwise the nonempty leftover source interval just left of \(J_y\) can reach only the target slices at \(y,y+d\), so the latter slice's left endpoint is at most
\[
      J_{y,L}+d\max(A_+-\mu,0).
\]
Yet the right end of the overlapping holes is
\[
      J_{y,R}-d\max(A_++\mu,0),
\]
strictly beyond that bound by the width inequality. If the overlap is to the right instead, reverse left/right and use \(B_+\) in the same argument. The width inequality also guarantees nondegenerate overlap because \(\max(A_++\mu,0)+\max(B_+-\mu,0)\le\max(2M,M+|\mu|)\).

Each such equality of a hole endpoint with a source endpoint occurs at only finitely many heights on a fixed bounded tip-linear band: the reflected target side slopes differ from every source side slope by the disjoint direction theorem, and source endpoint functions are piecewise affine with finitely many pieces. This is a contradiction if the width bound holds on any open band. Consequently any upper bound \(\Gamma\ge|\mu|\) valid in this configuration yields
\[
 \min\{r_- - m,\ H-K_{\rm tgt}-2C\}
       \le d\,\frac{M+\max(M,\Gamma)}{A_++B_+}.                    \tag{2.1}
\]
If the left side is nonpositive there is no band to check. Otherwise the candidate open band runs from \(\max(m,C+K_{\rm tgt})\) up to \(r_-\) minus the displayed displacement threshold. This cutoff also implies \(y+d<r_-\le C+H\) because the ratio is at least one and \(C\ge0\).

## 3. Bounding the shear and both reduced tests

When \(r_->m\), forced reflected incoming ownership gives \(r_-\le c+x\): otherwise the lowest target vertex has no preimage. Thus \(c>0\). In the strict case \(r_-<c+x\), the source apex is strictly above \(K_0=\max(m,r_-)\), so §1 gives \(|\mu|\) at most its maximum absolute tip slope.

The only boundary case is \(r_-=c+x\). The preimage of the target negative apex under \(h\) is now the source positive apex. If the source is square and the target hexagon, a forced \(120^\circ\) reflected tip cone cannot fit the \(90^\circ\) source cone, so this case is impossible. If the source is hexagon and the target square, in the established reduced coordinates \(2C=e\). For \(e=d>0\), the target positive apex is also forced via \(g\), with preimage at the same source apex. The two preimages contain disjoint \(90^\circ\) cones, which cannot fit into one \(120^\circ\) cone. For \(0<e<d\), \(g\) is geometrically impossible immediately below the source positive apex, and \(h\) cannot fill the entire \(120^\circ\) source cone from the one reflected \(90^\circ\) wedge. Thus the source apex belongs to fixed material by closure, and at height \(c+x\) is horizontally at most \(A_Q e\) from the target positive apex. The latter is forced via \(g\), so its preimage at height \(c+x-(d-e)\) is at most \(A_H(d-e)\) horizontally from the source apex. This gives \(|a|\le A_Q e+A_H(d-e)\). If \(e=0=C\), the same fixed-apex conclusion holds; if the target positive apex were not in the closed \(g\) material, its sufficiently small tip neighborhood would be entirely fixed (no reflected incoming material), again giving two disjoint \(90^\circ\) cones at the source apex with the forced negative tip. Thus and by the same horizontal bound, \(|a|\le A_H d\). These checks prove that one can use \(\Gamma=\max(A_H,A_Q)\) in all the mixed configurations.

In the original source-hexagon normalization let \(t=\sin\theta_H\). Clearing denominators, (2.1) is the necessary scalar inequality
\[
 2v A\,\min(2(H-x)-e,\ q-2C)
 \ \le\ d\,[\,2v p^2+\max(2v p^2,(\sqrt3x+t)pq)\,].             \tag{3.1}
\]
For the other direction swap source and target, postcompose the new target by \(g\) (so the old inverse \(g\) is now the fixed label), and recenter the reflection line at height \(d/2\). Centers become \(C-d/2,c+d/2\), the new target center is nonnegative, and the top difference is \(d-e\). Use the same test with source square and target hexagon; boundary equality of the forced negative tip was already excluded for this order. The denominator-cleared result is
\[
 \sqrt3 q\,\min(2(x-H)-d+e,\ v-2c-d)
 \ \le\ d\,[\,u(\sqrt3x+t)q+\max(u(\sqrt3x+t)q,2uvp)\,].          \tag{3.2}
\]
These are necessary even when their left sides are nonpositive. No horizontal shifts remain.

For an additional elementary necessary test at \(d<1\), the **positive** hexagon shoulder \(y=c+u>0\) has width \((\sqrt3/2)/u\). The three possible images of its horizontal slice have capacities bounded by the square's distance-to-endpoint width bound. Their distances from the relevant top, top, and bottom are bounded respectively by \(v+e,v,(2H-2c-x-e-u)_+\), since \(e\le d\). Thin-strip AREA-HALL and \(A=3\sqrt3/2\) give
\[
     pq \le 3u\,\bigl[\,2v+e+(2H-2c-x-e-u)_+\,\bigr]
         \le 3u(3v+2d).                                    \tag{3.3}
\]
For the last inequality the reflected distance is at most \(v+e\), since the square center is nonnegative and the positive and reflected shoulder heights have the same absolute value. The first form uses the actual state of the reflected outlet and can be stronger when that outlet is absent.
