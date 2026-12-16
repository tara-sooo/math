# High-rank actual line capacity: the null-area estimate is sharp

This is a paper-level extension of the Round 11 rank-two projected-line bound. It applies to the actual group and actual word windows used in D3 §3. It supplies a sharp obstruction to replacing the rank hypothesis by mere zero planar area or Jordanity. It does not construct a dissection realizing the frontiers below.

## 1. Word-window support counts

Let \(G\) be a finitely generated actual plane isometry group with finite orthogonal image, and let \(\Lambda\) be its translation subgroup. Fix an orbit of oriented affine lines, with a nonempty finite collection of starting line states. Let \(\mathcal O_N\) be the states reached from these by words of length at most \(N\) in a fixed symmetric finite generator list. Let \(n\) be a unit normal of one seed and assume the projected translation group has rank \(r\ge2\). Since the translation subgroup has finite index in a finitely generated group it is finitely generated; its real projection is torsion-free. Write
\[
 H=\{n\mathbin{\cdot}\lambda:\lambda\in\Lambda\}
   =\mathbb Z\alpha_1+\cdots+\mathbb Z\alpha_r
\]
in a \(\mathbb Z\)-basis, so the \(\alpha_i\) are rationally independent. Rotating the normal within the finite orthogonal group preserves \(H\), by conjugation invariance of \(\Lambda\).

As in the rank-two note, finitely many Schreier representatives for the orthogonal parts give finitely many actual translation carries at each generator step. Thus for any seed and final orthogonal part, the scalar support coordinates of the corresponding line states have the form
\[
 s+\sum_i p_i\alpha_i,\qquad |p_i|\le C_0N
\]
for one fixed offset \(s\), with a uniform \(C_0\). Conversely, for one fixed seed and its original normal, choose an actual translation lifting each \(\alpha_i\) and a finite word realizing that translation. All points in a small coefficient box \(|p_i|\le c_0N\), for a fixed \(c_0>0\), are then realized by actual words of length at most \(N\). Changing coefficients never duplicates a scalar support in one such family, by rational independence.

For a fixed bounded interval \(I\) of support coordinates, the number of line states in an upper family divided by \(N^{r-1}\) has limsup at most \(C_1|I|\). To prove this, fix \(p_3,\ldots,p_r\), omit the bound on \(p_1\), and vary \(p_2\) over its integer interval. The number of possible \(p_1\) is a periodic step function of \(p_2\alpha_2/\alpha_1\) plus a fixed phase, with mean \(|I|/|\alpha_1|\). Its average under the irrational rotation converges **uniformly in the phase**: the sums for each nonconstant trigonometric monomial are geometric sums of bounded modulus independent of the phase, and a bounded interval step function admits continuous upper and lower approximations with arbitrarily small integral difference. The other \(r-2\) integer variables have \(O(N^{r-2})\) choices. These arguments also work for open or closed interval endpoints.

For the same fixed \(I\) in the original seed's family there is a lower estimate
\[
 \#\{\ell\in\mathcal O_N:\ \ell\text{ has normal }n,\ 
                       \text{support}(\ell)\in I\}
 \ \ge c_1 |I|N^{r-1}\qquad(N\ge N(I)).
\]
Here \(c_1>0\) can be fixed over all intervals in a fixed bounded support window. Indeed choose \((p_2,\ldots,p_r)\) in a smaller box \(|p_i|\le c_2N\), with \(c_2\) sufficiently small depending on the basis and \(c_0\). Then whenever an integer \(p_1\) finds a support in \(I\), its value has \(|p_1|\le c_0N\) for all sufficiently large \(N\), since \(I\) stays in a fixed bounded window. Apply the same uniform-phase irrational-rotation estimate from below at each fixed choice of \(p_3,\ldots,p_r\). Thus every counted line is present in the actual word window. Thresholds \(N(I)\), unlike \(c_1\), may depend on the interval width.

## 2. Generalized upper bound

For a compact planar set \(E\) define the single-placement line capacity
\[
 \mathcal C_N(E)=\sum_{\ell\in\mathcal O_N}\mathcal H^1(E\cap\ell).
\]
For fixed normal and a rectangle \(I\times J\) in normal/tangent coordinates, each counted line over \(I\) contributes at most \(|J|\). The upper support count gives capacity limsup scaled by \(N^{r-1}\) at most \(C_1|I||J|\). Cover \(E\) by finitely many open coordinate rectangles of total area at most \(\operatorname{area}(E)+\epsilon\) (rectangular outer measure and compactness). Sum and let \(\epsilon\downarrow0\). Repeat for the finitely many normal/offset families of seeds and orthogonal parts. This proves
\[
 \limsup_N\frac{\mathcal C_N(E)}{N^{r-1}}\le C_2\operatorname{area}(E).
\]
In particular plane-null compact sets have \(\mathcal C_N=o(N^{r-1})\). The D3 charged lower bound is linear in \(N\), so this consequence gives its vanishing conclusion at rank two, but not at rank three or higher.

## 3. Null Jordan sharpness at every rate

Fix any function \(h:\mathbb N\longrightarrow[0,\infty)\) tending to zero. We construct a compact *Jordan curve* \(E\) of zero planar area such that
\[
 \mathcal C_N(E)\ \ge h(N)N^{r-1}
       \quad\hbox{for every sufficiently large }N.
\]
Work in the original seed's normal/tangent coordinates; translating the coordinate origin is harmless. Choose disjoint bounded open normal intervals \(I_j\) in the positive half-axis with ordered closures decreasing to the origin, and positive tangent lengths \(a_j\to0\). For example choose \(I_j=(2^{-j},(3/2)2^{-j})\), \(a_j=2^{-j}\). Choose strictly increasing positive integers \(N_j\to\infty\) so that for every \(N\ge N_j\) the lower support estimate of §1 holds for \(I_j\) and
\[
 h(N)\le c_1 |I_j| a_j.
\]
This is possible since the lower count holds eventually for each fixed interval, and \(h\to0\).

At stage \(j\), enumerate the finitely many distinct normal levels of the original direction in \(I_j\) present in \(\mathcal O_{N_{j+1}}\). Put a full vertical segment of tangent coordinate length \(a_j\), from \(0\) to \(a_j\), on each such level. In increasing order of normal coordinate, connect neighboring segment endpoints at alternating top and bottom, producing one simple finite polygonal serpentine arc. It is nondecreasing in its normal coordinate, and its endpoints are on its leftmost and rightmost levels. Join the arcs from the origin outward by straight connectors in the gaps between successive strips. Include the origin as their limiting endpoint. Since both coordinates tend to zero on the inner arcs and connectors, the concatenation is a continuous injective compact arc (parametrize the successive finite arcs on geometrically decreasing parameter intervals toward zero). Close its outer endpoint to the origin by a simple polygonal arc which first exits the rightmost normal coordinate and then passes below tangent zero, away from the constructed arc except at endpoints. The resulting Jordan curve \(E\) is made of countably many segments and one possible extra limit point, hence has planar area zero. Its filled Jordan disk has the same frontier.

If \(N_j\le N<N_{j+1}\), every original-direction level in \(I_j\) reached by time \(N\) received its full segment in stage \(j\). Therefore
\[
 \mathcal C_N(E)\ge a_j\,c_1|I_j|N^{r-1}
                  \ge h(N)N^{r-1},
\]
as claimed. Taking \(h(N)=N^{-(r-2)/2}\) for \(r\ge3\) gives \(\mathcal C_N(E)/N\to\infty\). Even at rank two the upper little-o need not have any universal specified rate over null Jordan boundaries. The examples do not have finite arclength.

## 4. A charged rank-four instance in the finite direct-rotation lane

Let \(\zeta=e^{2\pi i/5}\) and choose actual motions \({\rm id},\,g(z)=\zeta z,\,h(z)=\zeta^2z+v\), with real \(v\ne0\). Their linear group is \(C_5\) and all three complementary relative pairs have finite order (their linear parts have pairwise distinct exponents). Their translation module has rational span \(v\mathbb Q(\zeta)\): all offsets belong to that space, a nonzero commutator translation exists since the two nontrivial centers differ, and its conjugates by \(g\) span the full space. The translation module is dense in the plane: it contains a nonzero multiple of \(\mathbb Z[\zeta]\), whose real part includes the dense subgroup generated by \(1,\zeta+\zeta^{-1}\), and a rotation gives a second independent line.

Let the source be a regular triangle with one outward normal \(\eta=e^{i\pi/4}\) in these coordinates. Its actual projected rank along this normal is four. A nonzero kernel vector \(x\in\mathbb Q(\zeta)\) of \(x\mapsto\operatorname{Re}(\bar\eta x)\) would satisfy \(x=-i\bar x\) and hence \(i=-x/\bar x\in\mathbb Q(\zeta)\). But the cyclic degree-four fifth cyclotomic field has only one quadratic subfield, the real subfield fixed by conjugation. Thus its four-dimensional rational module injects under this projection.

The outward oriented side-line orbit of this triangle side cannot also contain any oppositely signed triangle-side occurrence: a multiplier carrying an outward normal of an odd regular polygon to a negative outward normal has even order, incompatible with \(C_5\). Thus its triangle contribution to D3 (3.1) is nonzero, and cannot cancel against a different equal-area regular side count by the irrational side-length ratio. This supplies an actual charged high-rank orbit in the motion setting of interest, not an assertion that those motions admit a dissection. The Jordan curve constructed above shows why the rank-two argument based only on a null frontier cannot force sublinear capacity on such an orbit. A successful exclusion there must use how the frontier and infinite rays are jointly realized, or other host-sensitive constraints.

