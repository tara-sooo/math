# Closed bad support confined to the true rims is impossible

**Paper theorem for distinct equal-area regular polygons.** In the regularized three-core problem with all three cores non-Jordan, it is impossible for every closed bad locus to lie on the true host rim in **both** placements. No null-area assumption on other frontier points is made. This is not the general all-three-wild exclusion.

We use [R1](../ROUND-01.md) for distinct effective motions and the common-center obstruction, [R2](../ROUND-02.md) for WILD-DISCRETE and the nondegenerate bad-continuum property, the [R15 rim signature](../round-15/localized_escape.md), and the affine balance input in §5 below. All motions may reverse orientation.

## 1. Traces and normal matches

In either placement call a side **active** for label \(i\) if its relative interior contains a nondegenerate interval of the closed bad set of that label. On each such side use the closure of the union of these open intervals as its trace, ignoring any extra isolated incidences. R15 makes these finite unions of closed intervals. Each active side has at least two active labels. If just two labels are active on a side, their traces there coincide by the finite signature and double coverage.

For §§1–4 assume only these two hypotheses:

* Every label has a nonempty trace.
* Each actual motion \(f_i\) maps the union of the traces of its label onto the corresponding target union, in both directions.

They hold in the rim-only case: each label has a nonempty bad set, these sets are transported exactly, and they have no isolated points by the nondegenerate-continuum property. A finite rim signature then gives precisely the stated traces. Keeping the weaker assumptions separate will isolate where an interior bad locus could still matter.

Write \(S,T\) for the hosts and \(m,n\) for their numbers of sides. Use centroid coordinates in each plane. Their apothems \(a_S,a_T\) differ, since at area \(A\) the apothem squared for \(j\) sides is \(A/(j\tan(\pi/j))\), strictly increasing in \(j\). Set \(\delta=a_T-a_S\ne0\). If \(f_i x=R_i x+t_i\) transports a trace from outward unit normal \(u\) to \(u'\), then
\[
                      u'=R_i u,\qquad u'\cdot t_i=\delta .
\]
Indeed its line must map to the supporting line of a target side, and the inward side must agree: open points of this material approach the trace and both hosts lie in the indicated half-planes. A full trace on a source side thus maps to a full trace on one target side by the inverse condition. Distinct source sides for the label correspond bijectively to distinct target sides.

For each \(i\) the scalar equation cuts the unit normal circle in at most two points, never opposite. So its number \(d_i\) of active sides is one or two in either placement. Write \(r=\sum d_i\). The number \(s\) of active sides of a placement satisfies \(2s\le r\le3s\), hence \(1\le s\le3\). Later, when normalizing a spanning motion to the identity, the two corresponding support lines in the common coordinates coincide with their inward orientations. Their normals are nonparallel.

## 2. One active side and the fully spanning degeneracy

If either placement has one active side, \(r=3\) and both do. All maps preserve signed inward distance to the corresponding supporting line. Exact coverage in both directions implies equal side-normal widths. But for \(x=\pi/j\) this width \(w_j\) is \(2a_j\) for even \(j\), strictly increasing and below \(2\sqrt{A/\pi}\), whereas for odd \(j\)
\[
       w_j^2=\frac A\pi x\cot(x/2)(1+\sec x).
\]
The dimensionless expression is greater than four, by \(x>\sin x\) and \((1+\cos x)(1+\sec x)>4\). Its logarithmic derivative is \(1/x+(\sec x-2)/\sin x>0\), since \(2-\sec x\le\cos x<\sin x/x\). Thus odd widths strictly decrease with side count, and equality is impossible for unequal counts.

If \(r=6\) and either placement has only two active sides, put that placement at the target by exchanging the two if necessary. All labels span both target sides. The two independent scalar equations for \(t_i\) are then the same for all three labels, so all \(t_i\) coincide. Every relative motion fixes the source center, impossible. This covers the potential three-sides-to-two-sides mismatch as well.

## 3. The three-side tangent identity

The remaining three-side case has three active sides in both placements, exactly two active labels per side and two sides per label. Index each side by its **missing** label. All pairwise scalar products of the indexed source normals agree with the corresponding target products: for a pair \(j,k\) the remaining label \(i\) maps that unordered normal pair to the corresponding target pair. Thus after a single orthogonal change of target axes the three indexed normals agree. Denote them by \(u_j=(\cos\theta_j,\sin\theta_j)\) and use tangents \(v_j=(-\sin\theta_j,\cos\theta_j)\).

On each side let \(x_j\) be the midrange of the coordinates \(v_j\cdot x\) of its compact trace, i.e. the average of the maximum and minimum. Write \(x'_j\) for the target value. These are coordinates relative to the side midpoints, and both incident labels see the whole trace. For the spanning label \(i\) of \(j,k\), the equations \(u_j\cdot t_i=u_k\cdot t_i=\delta\) give
\[
 v_j\cdot t_i=\delta b_{jk},\quad v_k\cdot t_i=-\delta b_{jk},
 \qquad b_{jk}=\tan((\theta_k-\theta_j)/2).
\]
If \(R_i\) fixes both normals it is the identity, so \(x'_j=x_j+\delta b_{jk}\), \(x'_k=x_k-\delta b_{jk}\). If it swaps them it is a reflection and sends the tangents to the negatives of the swapped tangents. Then \(x'_j=-x_k+\delta b_{jk}\), \(x'_k=-x_j-\delta b_{jk}\). In **both** cases
\[
                     x'_j-x'_k=x_j-x_k+2\delta b_{jk}.
\]
Sum cyclically. The three half-angle differences sum to zero, so the sum of their tangents equals their product. All three tangents are finite and nonzero by nonparallelism of each pair. The sum therefore cannot vanish, contrary to the identity and \(\delta\ne0\).

## 4. Two active sides

Here both placements have exactly two active sides and \(r=4\) or \(5\). Denote a spanning label by \(a\); postcompose the target so \(f_a=\mathrm{id}\). The common oriented support lines are \(L_1,L_2\) with normals \(u_1,u_2\). Let \(h\) be the unique reflection interchanging the two oriented lines (its axis through their intersection has direction \(u_1+u_2\)).

**Two spanning labels.** If \(r=5\), another spanning label \(b\) has \(f_b=h\), since fixing both oriented lines gives the identity and the motions are distinct. For the last label \(c\), one of \(g=f_c,hf_c\) preserves its own source oriented line. The actual group is generated by \(h,g\). A stabilizer of an oriented line is a tangential translation or a reflection in a perpendicular axis. In the reflection case the two axes meet since their directions are nonparallel, giving a common center. For a nonzero translation by \(v\) the translations generated by \(v\) and the linear image of \(v\) under \(h\) span a discrete lattice, as the two directions are nonparallel. The full group is contained in this lattice and its reflection coset. The identity case is immediate as well. All alternatives are excluded.

**One spanning label.** For \(r=4\), call the other labels \(b,c\), active at source on \(L_1,L_2\) respectively. On each side the two active labels have exactly the same trace, and label \(a\) identifies it with the target trace on that line. Call these compact sets \(K_1,K_2\). If \(f_b,f_c\) preserve their respective lines, they each preserve the corresponding nonempty bounded trace. Each nonidentity motion is a perpendicular reflection, and their axes meet. This is impossible.

It remains to check the **crossed** alternative
\[
                         f_b K_1=K_2,\qquad f_c K_2=K_1.
\]
The product \(f_cf_b\) preserves the oriented \(L_1\) and \(K_1\). With equal orientation signs this product is the identity. The cyclic group is then generated by a rotation with fixed center, a reflection or a glide reflection, again excluded by R1 or R2. With mixed signs interchange indices if necessary so \(f_b\) is direct. It is a rotation carrying \(u_1\) to \(u_2\), of order \(q\ge3\) dividing **both** \(m,n\). The product \(g=f_cf_b\) is a reflection perpendicular to \(L_1\). The actual group is generated by \(f_b,g\).

Place the origin at the rotation center, and take the real axis parallel to \(u_1\). The generators now have form
\[
                           z\longmapsto \alpha z,\qquad
                           z\longmapsto \bar z+i t ,
\]
where \(\alpha\) is a primitive \(q\)-th root, \(t\in\mathbb R\setminus\{0\}\) by the common-center obstruction. For \(q=3,4,6\) the offsets lie in the discrete lattice \(it\,\mathbb Z[\alpha]\), invariant under the finite linear group, so R2 excludes this case too.

For every other \(q\) this mixed crossed alternative forces some **nonzero signed affine-line charge**. Otherwise [D3 §3.4, LINE-SCALE](https://github.com/tara-sooo/math/blob/91d9add/research/regular-polygon-dissection-wild-dense/ROUND-03.md) puts both regular side lengths in \(tK\), with \(K\) a finite real cyclotomic field: all matrix entries, host normal coordinates and unit-side area coefficients belong to such a field, since the two hosts have the common normal \(u_1\) on the chosen real axis. All offsets have coordinates in \(tK\). For clarity, LINE-SCALE first uses the irrational side-length ratio to give separate signed side counts zero on each orbit. Any \(K\)-linear functional killing the offset span is constant on the signed supports in an oriented line orbit. Summing the separate counts weighted by that functional gives its vanishing on \(2\operatorname{area}(P)/\operatorname{side}(P)\) for each host by the polygon divergence formula, hence on each side length. Thus the ratio belongs to \(K\), impossible by [CORE §6](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md) except possibly for \(\{3,6\},\{4,12\}\). Neither exception admits a common divisor \(q\ge3\) outside \(3,4,6\).

This finishes the conclusions requiring **only** the trace assumptions. They do not on their own give affine balance in the presence of an additional interior bad set.

## 5. Why the remaining crossing cannot have rim-only bad support

Now impose the full rim-only hypothesis. For the last crossed alternative, outside finitely many rim signature endpoints and vertices, every bad point on either support line has exactly two closed owners, namely the two incident labels, both bad. Ignore the images and preimages of these exceptional points under all actual words, a countable set. Every remaining bad point has a **finite physical closed-owner orbit**. Indeed on the two lines the identity edges identify corresponding source and target traces, and the other edges run between them by \(f_b\) and \(f_c\). A nonbacktracking walk starting on the first line in the forward sense follows \(f_b,\mathrm{id}^{-1},f_c,\mathrm{id}^{-1}\) and repeats, up to a change of starting phase or reversal. Its four-step product \(f_cf_b\) is a reflection, hence its eight-step product is the identity as a map. On these generic orbits there are no extra closed labels. Finiteness of the physical orbits at the exceptional points themselves is not needed.

Apply the [rim-only whole-carrier affine balance theorem](rim_only_exterior_return.md): the bad support is on the two true rims and only a countable subset can fail the finite physical closed-owner orbit condition. Every actual signed affine-line charge must therefore be zero. This contradicts §4. Hence no such rim-only witness exists.

In particular any remaining all-three-non-Jordan witness needs an **interior bad point in at least one placement**. With the nondegenerate-continuum property this yields a nondegenerate bad continuum in that host interior. If a separate hypothesis gives complete affine balance even in the presence of interior bad points, §§1–4 also rule out preservation of all the nonempty rim interval traces: some nondegenerate true-rim bad subinterval must then be sent into the other host's interior in at least one direction. The last assertion assumes each label has a nonempty rim interval trace in the first place.
