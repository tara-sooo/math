# Quadratic translation heights force arithmetic tangents even when every angle fiber is discrete

**New finite-angular lane; conditional on a coherent hinge and no doubly shared triple interval.** Let the three direct motions generate a finite relative angular group of order \(q=5,8,10,\) or \(12\), and work in the residual three-wild case. Let a true nonrepeating full-frame ray carry a polygonal packet with two nonparallel finite-pencil, finite-stabilizer wings. Fix any compact bilateral minimal frame/label subsystem of its omega language. Suppose no straight full-triple interval along these copies is shared on both banks. It also suffices to assume directly that the ambiguous projected frames are at most countable. We show that its full-frame set has **positive finite length**, and that its almost-everywhere body translation tangent belongs to a *finite set of directions rational over the corresponding real quadratic field*. The mean internal, algebraically conjugate drift on each oriented ergodic sheet points along the conjugate direction. The statement is about tangents to the moving *frame set*, not the corner angles or a derivative assumption on any of the original unknown boundaries.

## 1. Physical and internal coordinates

Normalize one placement motion to the identity. In the direct finite-angle normalization of [the affine-field argument](finite_angle_exclusive_infinite_sides.md), translate the origin to a center of a nontrivial generating rotation (interchange or renormalize the labels if necessary). The other generator contributes a single complex offset \(u\ne0\); the contrary would give no plane-dense translations. Each group offset then belongs to \(u\mathbb Z[\zeta_q]\) and all its orientations are powers of \(\zeta_q\). Put
\[
 F=\mathbb Q(\zeta_q+\zeta_q^{-1})=\mathbb Q(\sqrt D),\qquad
 O=\mathbb Z[\sqrt D]
\]
with \(D=5,2,5,3\) respectively. We use this order only for coordinates; \(O\) need not be its field's maximal order. The two complex vectors \(1,\zeta_q\) form a real basis of the physical plane and a basis of \(\mathbb Q(\zeta_q)\) over \(F\).

Retain the two tags and each of the finitely many orientation classes separately. Fix a body marker \(o\), for example the parent center. If the reference orthogonal part of the original ray is \(R_0\), write \(\operatorname{lin}g=A R_0\) with \(A\) in the finite angular group. The marker \(A^{-1}g(o)/u\) changes at a labeled step by one of finitely many elements of \(\mathbb Q(\zeta_q)\), since left multiplication by \(z\mapsto Bz+b\) contributes \(A^{-1}B^{-1}b/u\), and similarly for inverses. Express it in the basis \(1,\zeta_q\) and multiply both coordinates by a common positive integer to clear all denominators in those finite increments. Write the resulting real physical coordinate \(x(g)\in\mathbb R^2\). Its increments \(d\) now belong to a fixed finite subset of \(O^2\). On each tagged orientation class \(x\) is a bi-Lipschitz full-frame chart (the orthogonal part is fixed), and each edge is a translation in these charts. Initial \(x(g)\) need not have algebraic coordinates. For an **increment** \(d\), write \(d^*\) for the vector obtained by applying \(\sqrt D\mapsto-\sqrt D\) coordinatewise. We do not take algebraic conjugates of arbitrary physical positions.

The disjoint union \(Y\) of the compact tagged frame projections is covered by finitely many rectifiable charts and has finite \(\mathcal H^1\) by [noncrossing finite-pencil wings](ordered_frames_and_angular_area.md). Henceforth take length in the Euclidean \(x\)-coordinates, summed over the separate tags and orientations. It is positive. Indeed along any bilateral sequence the full frames do not repeat, as an identity-product word in the limit language would already repeat a frame on the original ray. The marker therefore ranges over infinitely many \(x\)'s, and at least one of its two real coordinates takes infinitely many values. Along that orbit its displacements from the initial value are \(m_j+k_j\sqrt D\), \(m_j,k_j\in\mathbb Z\), with bounded jumps in \(k_j\) and bounded physical positions. Thus \(k_j\) is unbounded in one direction and visits a syndetic subset of a half-line on a corresponding sequence of steps. Finitely many rotates of the compact phase projection \(x_i(Y)\bmod1\) then cover the unit circle by density of \(k\sqrt D\bmod1\). At least one projected phase image contains an interval by Baire (and the whole union has positive length). This proves positive full-frame length despite the *finite* orientation image.

## 2. Rank-one slicing in any integral field direction

For each row \(\ell=(a,b)\in O^2\) use the bounded real coordinate \(\ell x\) and phase \(\phi_\ell=\ell x\bmod1\). Along a directed edge write
\[
 \ell d=A_\ell+B_\ell\sqrt D,\qquad A_\ell,B_\ell\in\mathbb Z.
\]
For each fixed row, the jumps \(B_\ell\) are uniformly bounded. The phase increment is \(B_\ell\sqrt D\bmod1\). With normalized Lebesgue measure on \(\mathbb R/\mathbb Z\), coarea gives the exact finite counting measure
\[
 \mu_\ell(S)=\int_0^1\#(S\cap\phi_\ell^{-1}(\theta))\,d\theta
             =\int_S|\ell t_x|\,d\mathcal H^1(x),                 \tag{1}
\]
where \(t_x\) is either choice of coordinate unit tangent at a rectifiable point. Finitely many chart copies are included with multiplicity; a graph edge is not a new frame. The two basic rows \((1,0),(0,1)\) together detect all of length.

The ambiguous frames, where two different unordered passing pairs occur, are countable by the [two exposed-line argument](rank_one_finite_strands.md), §A, or by the stated substitute hypothesis. Their countable group saturation is length-null. Off it the true graph on projected frames consists of bilateral simple strands with the unique two passing labels. Adjacent states are connected symmetrically: each witnessed neighbor has the inverse witnessed edge; the two motions give different full frames. A finite cycle would force a forbidden identity word by following a witnessed trajectory around it. Incoming and outgoing direction may initially be exchanged. The coordinate translations on the incident pair domains preserve \(\mathcal H^1\) and tangent lines almost everywhere; on unique-pair states the domain is relatively open, and one can instead use density points and the inverse edge. The measures (1) are invariant under the partial edge bijections. Discard saturated null exceptions whenever needed.

Fix one of the two basic rows \(\ell_0\) having \(\mu_{\ell_0}>0\). On a typical integer orbit of \(\theta\mapsto\theta+\sqrt D\bmod1\) every phase fiber is finite. The [finite-strand proof](rank_one_finite_strands.md), §B, applies **with physical marker phase replacing the unavailable varying orientation**: each strand has two ends going to opposite integer infinities. Briefly, bounded jumps and finite levels force each end to tend to one infinity. A strand with both ends above its finite minimum would send one unit per vertex to its finitely many minimum vertices; stationarity in the choice of base phase and finite expected level size prohibit such a minimum. The maximum version is identical. Each remaining strand crosses the finite central slab, so there are finitely many strands over this entire phase orbit, of almost surely constant number by irrational rotation ergodicity. The same reasoning applies to a fixed invariant subset; if nonnull it contributes at least one strand on almost every phase orbit. Thus the invariant sigma-algebra of \(\mu_{\ell_0}\) has only finitely many atoms. The number on one basic row need not equal that on the other.

On one nonnull invariant atom \(E\) orient every strand toward \(+\infty\) in the \(\ell_0\) height. This defines a measurable successor \(T\) preserving the measure: test which of the two directions eventually exceeds every integer bound by countably many finite path tests. Its inverse uses the other end, and it is piecewise a true coordinate translation. Its orbits are precisely the strands. The body \(x\)-tangent line is invariant under these translations, hence constant on \(E\); choose either unit vector \(t=(t_1,t_2)\) on it. Since \(|\ell_0t|>0\), the normalized probability on \(E\) is
\[
                  \rho=\mathcal H^1|_E/\mathcal H^1(E).
\]
Here and below restrict \(E\) to the full \(\mu_{\ell_0}\)-measure locus \(|\ell_0t_x|>0\); otherwise a \(\mu_{\ell_0}\)-null positive-length subset with zero projection must not be added to \(E\). For every field row, (1) on \(E\) is \(\mu_\ell|_E=|\ell t|\mathcal H^1(E)\rho\). Define the finite real coordinate vector
\[
                 v=\int d(g)^*\,d\rho(g),\qquad d(g)=x(Tg)-x(g).
\]
The physical drift \(\int d\,d\rho=0\) by stationarity and boundedness. The conjugate drift \(v\) is not the conjugate of this real integral.

## 3. Integer flux and Galois-rational slope

Use the *same* orientation \(T\) on \(E\) even when using a different row \(\ell\). On each typical \(\ell\)-phase orbit, join level \(k\) to \(k+B_\ell\) for a directed successor edge. Finite levels and bounded jumps make the signed flux \(r_\ell(\theta)\) crossing between levels zero and one finite: count upward crossings positively and downward ones negatively. It is unchanged when shifting the cut by one, since the finite intervening level has equal indegree and outdegree at every vertex. Thus it is a constant integer \(r_\ell\) almost everywhere. For a zero measure row take \(r_\ell=0\); for the other rows retain the countably shift-saturated generic phase set. Summing over finitely many levels adjacent to the cut and translating the base phase, a jump \(B_\ell\) is counted with its sign exactly \(|B_\ell|\) times. Hence
\[
 r_\ell=\int_E B_\ell\,d\mu_\ell
       =-{\mathcal H^1(E)\over2\sqrt D}\,|\ell t|\,\ell^*(v).      \tag{2}
\]
The last equality uses \(2\sqrt D\,B_\ell=\ell d-\ell^*d^*\) and zero physical drift. For \(\ell_0\) every strand has net one crossing in its chosen direction; the finite positive strand count gives \(r_{\ell_0}>0\). In particular \(v\ne0\). Formula (2) does **not** say all the individual edge jumps have one sign or that every row has the same number of level vertices.

Write \(h=\mathcal H^1(E)/(2\sqrt D)>0\). Changing the sign of a real integer remains an integer, so (2) entails
\[
     h(a t_1+b t_2)(a^*v_1+b^*v_2)\in\mathbb Z
                           \quad\hbox{for all }a,b\in O.           \tag{3}
\]
For the rank-one real matrix \(h\,t v^{\mathsf T}\), write entries \(\begin{pmatrix}P&B\\C&Q\end{pmatrix}\). Rows \((1,0),(0,1)\) give \(P,Q\in\mathbb Z\). Rows \((1,1)\) and \((\sqrt D,1)\) give \(B+C\in\mathbb Z\) and \(\sqrt D(B-C)\in\mathbb Z\), respectively, after subtracting the already integral diagonal terms. Thus \(B,C\in F\) and \(B^*=C\). At least one of \(P,Q\) is nonzero: otherwise rank at most one gives \(BC=0\), conjugacy makes both zero, contrary to \(t,v\ne0\). Interchanging axes to arrange \(P\ne0\) gives
\[
          t_2/t_1=C/P\in F,\qquad v_2/v_1=B/P=(t_2/t_1)^*.
\]
This proves the arithmetic tangent and conjugate-direction assertions. There are only finitely many such directions on the full length measure: apply the argument to the finitely many invariant atoms of each of the two basic row measures, whose sum dominates \(\mathcal H^1\). Vertical directions are included by swapping coordinates. In ordinary physical coordinates the field direction is interpreted in the specified \(1,\zeta_q\) basis and then rotated/scaled back for the actual tag.

The theorem does not show that the frame footprint lies on finitely many straight lines. A rectifiable set on which almost all tangents have a fixed direction need not locally contain an interval in one such line. In particular the [non-covering theorem for algebraic center curves](regular_center_markers_and_diffuse_twists.md) cannot be applied simply by declaring a tangent direction to be a carrier line. The doubly shared full-triple branch and more general angular fields remain open.
