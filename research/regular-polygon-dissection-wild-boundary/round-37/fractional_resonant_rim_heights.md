# Finite angular frames: resonant true-rim obstructions for fractional area allocations

This is an exclusion of specified *poses*, even for the fractional relaxation. It is not a dissection construction, nor an exclusion of all dense poses. It does not assume that any piece density has bounded variation or that physical seams have zero area. The boundary computation below is solely on the two original convex polygons.

## 1. An actual near-period test

Use common orthonormal coordinates on the plane, normalizing the first of the three isometries to the identity. Write the motions as \(f_i x=Q_i x+b_i\), and assume their linear parts generate a finite subgroup \(H\le O(2)\); the \(b_i\)'s are the actual offsets in these coordinates. A three-core witness has the following fractional allocation even if its boundaries have positive measure, by [Round 8, CORE-SUPPORTED-ALLOCATION](../ROUND-08.md). On the source take compactly supported \(0\le p_i\le1\) with
\[
   \sum_i p_i=1_S,\qquad \sum_i p_i\circ f_i^{-1}=1_T
   \quad\text{Lebesgue-a.e.}
\]
Only those two identities and \(p_i\in L^1\) will be used. Thus every conclusion applies a fortiori to an arbitrary fractional allocation satisfying them. In particular it does not require the true pieces to equal their indicators a.e.

Fix a unit normal \(n\), and set
\[
  D_n=\langle (Qn)\cdot b_i:Q\in H,\ i=1,2,3\rangle_{\mathbb Z}\subset\mathbb R.
\]
Let \(t_k\to+\infty\) be any sequence such that
\[
 \max_{i,Q}\|t_k(Qn)\cdot b_i\|_{\mathbb R/\mathbb Z}\le C/t_k. \tag{1}
\]
For each host \(P=S,T\), take the following finite signed atomic measure on real **heights**:
\[
 U_P(n)=\sum_{Q\in H}\ 
 \sum_{\substack{e\text{ true side of }P\\\nu_e=\pm Qn}}
  (\nu_e\cdot Qn)\,|e|\,\delta_{(Qn)\cdot x_e},\qquad x_e\in e.
\]
Here \(\nu_e\) is the outward normal, \(x_e\) is any point on the side, and all frames are counted separately even when \(Qn\) repeats. Write \(U=U_S-U_T=\sum c_j\delta_{a_j}\).

**Theorem 1 (cluster-by-cluster height cancellation).** At *every* simultaneous cluster point
\[
  (t_k a_j\bmod1)_j\longrightarrow (z_j)_j\in(\mathbb R/\mathbb Z)^N
\]
of these phases one has \(\sum_{j:z_j=z}c_j=0\) for every \(z\). In particular \(U(\mathbb R)=0\). If the two true regular polygons have an irrational side-length ratio, the signed integer multiplicities cancel **separately for each host at each cluster height**.

To prove it, use the Fourier transform with character \(e^{-2\pi i \xi\cdot x}\). Sum the two allocation identities at \(\xi=tQn\) over \(Q\in H\). Since left multiplication by \(Q_i^{-1}\) permutes \(H\), the difference between the two host transforms summed over the frames is
\[
 \sum_{Q,i}(1-e^{-2\pi i t(Qn)\cdot b_i})\,
                 \widehat p_i(tQ_i^{-1}Qn).
\]
At \(t=t_k\) it is \(o(1/t_k)\), by (1) and Riemann--Lebesgue on the finite list of rays. The same holds at \(t=l t_k\) for every fixed positive integer \(l\), with a bound enlarged by \(l^2\) in (1).

The divergence theorem on the true polygon gives
\[
 -2\pi i t\,\widehat {1_P}(tQn)
  =\sum_e (\nu_e\cdot Qn)\int_e e^{-2\pi i t(Qn)\cdot x}\,ds(x).
\]
The sides perpendicular to \(Qn\) give precisely the atoms above. For each other side the integral is \(O(1/t)\), by integrating the nonconstant linear phase on that straight side. Thus \(\sum_j c_j e^{-2\pi i l t_k a_j}\to0\) for every fixed \(l\ge1\). At a joint cluster point these are the positive integral moments of a finite atomic signed measure on the circle. All its masses are zero: on its \(d\) distinct points the moments \(1,\ldots,d\) have an invertible Vandermonde matrix (the extra factor at each point is a nonzero unit). Finally the two side lengths factor out of their respective signed counts; irrational ratio makes both integer coefficients zero.

For distinct equal-area regular polygons the ratio of their side lengths is indeed irrational. The squared ratio for the nonexceptional pairs has a negative real conjugate by [CORE, audited proof §6](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md); it cannot be a rational square. For the pairs \(3,6\) and \(4,12\) the squared smaller-count/larger-count side ratio is respectively \(6\) and \(3(2+\sqrt3)\), again not a rational square.

## 2. An orientation-only exclusion, including dense direct poses

If \(D_n\) has additive rank at most two, some sequence (1) always exists. Rank zero or one has exact common periods. Otherwise write its finitely generated subgroup as \(\mathbb Z u+\mathbb Z v\), \(u>0,\ v/u\) irrational. Take \(t=q/u\) for convergent denominators of \(v/u\), with \(\|q v/u\|\le 1/q\). The fixed finite list of integer coefficients of the offsets affects only the constant. Thus a nonzero signed normal-class count for either of the two regular hosts in this direction **rules out every fractional allocation**.

For example suppose \(H\) is a cyclic direct rotation group of odd order and \(n\) is an outward normal of an odd regular \(k\)-gon. There is no coincidence \(Q n_j=-n_l\) between positive and negative normals for \(Q\in H\): taking the \(k\)-th power of the scalar rotation would give \(-1\in H\). The signed count of this host is therefore positive. The other host cannot mask it. In particular if \(H=C_5\), the normalized motions \(1,g,h\) can have offsets \(0,0,b\), with \(g\) a generator rotation about the origin. When \(b\) is parallel to the selected odd-host normal, all projections divided by \(|b|\) are in \(\mathbb Q(\sqrt5)\), hence have rank at most two. Arbitrary host centers, other-host orientation and side count are allowed in this subcase. It is not merely a rediscovery of the nondense translation branch: take \(h\) to be the translation by \(b\ne0\). The translation subgroup contains \(b\mathbb Z[\zeta_5]\); its closure is the whole plane, since a fivefold rotational symmetry cannot preserve a rank-two lattice (equivalently a lattice rotation has integral trace), nor a line, whereas the rank-four module is not discrete. The fivefold rotation itself has order five; it is its noncrystallographic action on the module that rules out a closed discrete translation group.

## 3. A zero-signed-defect obstruction from the *heights*, not just their sum

Let \(F\) be a real quadratic field and suppose \(D_n\subset aF\), \(a>0\). Choose a quadratic algebraic unit \(\lambda\in F\) with \(\lambda>1,\ |\lambda'|=1/\lambda\). Equivalently one can take this as a hypothesis; for the three examples below one can take \(1+\sqrt2, (1+\sqrt5)/2, 2+\sqrt3\). Choose a positive integer \(c\) clearing denominators so that \(cD_n/a\subset\mathbb Z[\lambda]\). Then
\[
   t_k=c\lambda^k/a
\]
satisfies (1) for every \(k\): \(\operatorname{Tr}(\lambda^k c d/a)\) is integral and the other conjugate is \(O(\lambda^{-k})\), uniformly for the finite set of generators \(d\) being tested.

Suppose now \(H=C_q\) is a direct rotation group of even order. Fix an odd regular host with \(k\) sides, \(\gcd(k,q)=1\), and take its true outward normal \(n\). Among all its true normals only this one is in \(Hn\), since the intersection of the two cyclic rotation groups has order one and \(-1\in H\). In its measure \(U_P(n)\) this gives exactly \(+s_k\delta_d-s_k\delta_{-d}\), where \(d=n\cdot x_e\) is the signed supporting height of this side in the same coordinates. Theorem 1, separating this host from the other one, says
\[
  \|2c\lambda^j d/a\|_{\mathbb R/\mathbb Z}\longrightarrow0
\]
along the **whole sequence of powers**, with the power index independent of the fixed side count. Indeed otherwise a subsequence would have a joint cluster with two distinct phases for these two terms.

If \(\|\lambda^j x\|\to0\) for a real \(x\), then \(x\in F\). To verify this directly, write the minimal polynomial as \(X^2-A X+B\) with \(A,B\in\mathbb Z,\ |B|=1\). Nearest integers \(m_j\) to \(\lambda^j x\) eventually obey \(m_{j+2}-A m_{j+1}+B m_j=0\), since the integer on the left tends to zero. Hence eventually \(m_j=\alpha\lambda^j+\beta(\lambda')^j\) for \(\alpha,\beta\in F\), solving two consecutive equations over \(F\). Dividing by \(\lambda^j\) and taking the limit gives \(x=\alpha\). Consequently **\(d/a\in F\) is necessary** here.

In particular this obstructs actual fractional dissection poses with \(q\in\{8,10,12\}\), not just finite physical orbits. With the offsets \(0,0,b\), \(b\parallel n\), the projections lie in \(|b|F\) for the real quadratic subfield of the relevant cyclotomic field. In the same coordinates a single true support height of the coprime odd host outside \(|b|F\) rules out the pose, for either orientation and every position of the other host. This excludes all but countably many values of the axial displacement of this host when the other data are fixed. Half-turns in \(H\) make the ordinary signed normal counts zero for *all* hosts and directions; the conclusion would be invisible in those counts. As a concrete full-plane-dense family one may again take \(g\) a primitive \(q\)-rotation and \(h\) the translation by \(b\); the same lattice trace argument applies. This is a physical area obstruction, not a claim that all surviving arithmetic positions are feasible. It makes no assertion for general projected rank above two or arbitrary infinite angular groups.
