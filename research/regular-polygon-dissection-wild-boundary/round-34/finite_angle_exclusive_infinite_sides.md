# Angular fields, actual support transport, and entire infinite exclusive sides

**Status and scope.** These are conditional geometric necessities for a hypothetical three-core witness, not contradictions. Unlike a line-genericity argument they work at *every* relative placement covered by the indicated field-degree and side-count tests. In particular they provide even–even examples with or without mirrors. A conclusion about an **infinite side** means that every point of the whole closed true side, including its vertices, has infinite *actual tagged closed-owner component*. The three actual generators, the two distinct host apothems, and finiteness of the number of material interiors matter. Arbitrary coincident supporting lines, positive-area seams and reflections are not ruled out by assumption.

## 1. A small vector space for the three moves

Normalize the moves by a target isometry so that they are \(1,g,h\), with \(G=\langle g,h\rangle\). Suppose their linear group contains a nontrivial rotation. If it is direct, at least one linear generator is such a rotation. In the mixed case take a rotating generator if possible; if the two generators are reversing, their product is a nontrivial rotation when the rotation subgroup is nontrivial, and that product and one of them still generate \(G\). Thus one can use an actual generating rotation about the origin and just one other generator with translation part \(t\in\mathbb C\). In the mixed case rotate the axes so the other generator's reversing linear part is complex conjugation. Let \(K\subset\mathbb C\) be the conjugation-stable field generated over the rationals by these rotation multipliers. For a finite angular group with rotation subgroup \(C_q\), \(K=\mathbb Q(\zeta_q)\). The theorem does not require that this field or the angular group have finite degree or cardinality.

Every translation part of every element of \(G\), not merely the pure translations, lies in
\[
 {\cal M}=Kt \quad\hbox{(direct)},\qquad
 {\cal M}=Kt+K\bar t\quad\hbox{(mixed)}.
\]
Indeed these spaces contain the generating translation parts and are invariant under the corresponding linear parts and their inverses. All direct/reversing phases in the normalized coordinates lie in \(K\).

Let the chosen source polygon have \(n\) sides, center \(c\), apothem \(r\), and consecutively ordered normals \(u_j=u_0 x^j\), \(x=\zeta_n\). The other host has \(m\ne n\) sides, center \(c'\), and apothem \(r'\). Their areas are equal and positive; \(r'\ne r\) because \(k\tan(\pi/k)\) strictly decreases and \(r_k^2=\operatorname{area}/(k\tan(\pi/k))\). Either host may be chosen as the source by interchanging the two tags. After normalizing one move to the identity, the same relative group and its coordinate field work in either direction.

A source rim support with outward normal \(u\) has the following two possible compensating **actual affine** matches for the finite marked rim balance. For a candidate word \(a(z)=Rz+v\), \(R\) denotes its real orthogonal linear map, even for a reflection:
\[
\begin{array}{c|c|c}
\text{match} & \text{outward normal at the endpoint}&
                  \text{necessary scalar equation}\\ \hline
\text{negative in the same tag} & -Ru &
 \langle c-R^{-1}c+R^{-1}v,u\rangle=-2r\\
\text{positive in the other tag} & Ru &
 \langle c-R^{-1}c'+R^{-1}v,u\rangle=r'-r.
\end{array}
\]
These formulas follow by acting on a point of the source support and taking the indicated endpoint support value; they concern entire oriented support lines, not normal directions alone. By the [local finite-component framed jump proof](finite_rim_flag_flux.md), a finite ordinary source site, provided its realized holonomy is finite and its component misses true vertices, must have at least one of these matches. In fact in the base charts of that proof compare the jumps of oppositely facing half-disks at the pulled-back tangent: a positive source chart forces a negative source or positive target chart in that finite chart class. Composing the two chart words gives the stated actual affine map. The rest of the finite charts may include either sign and either tag and do not affect this implication.

The two displayed vectors respectively belong to the following fixed \(K\)-spaces:
\[
\begin{array}{c|c|c}
 &V_-&V_+\\ \hline
\text{direct}&{\cal M}+Kc&{\cal M}+Kc+Kc'\\
\text{mixed}&{\cal M}+Kc+K\bar c&{\cal M}+Kc+Kc'+K\bar c'.
\end{array}
\]
Use dimension bounds \((d_-,d_+)=(2,3)\) or \((4,5)\), respectively. When a scalar equation is impossible even allowing the entire corresponding vector space, the actual match is impossible a fortiori.

**Why exceptions do not survive on an algebraically unmatched side.** Suppose the width projection is impossible even for all of \(V_-\), and no positive actual cross-match exists. Any actual nonidentity rotation fixing \(z\) has \(z=v/(1-\gamma)\in{\cal M}\), where \(\gamma\in K\setminus\{1\}\) is its rotation multiplier. If \(z\) were on the source supporting line, \(-2(z-c)\in V_-\) would realize its forbidden width projection. Hence **no point of that supporting line has infinite realized point holonomy**, since an infinite subgroup of \(O(2)\) contains a nonidentity rotation. This applies to the supporting line even for infinite angular groups.

It follows that every finite ordinary site on this side must be in a finite component containing a true vertex. There are only finitely many sites in all such finite components, since there are finitely many true vertices. But the [finite-center neighborhood lemma](finite_orbit_accumulation_and_coherent_carriers.md) says every finite site of finite realized holonomy has a neighborhood with uniformly finite component sizes. A finite site on the closed side, even an endpoint, would therefore give infinitely many finite ordinary side sites, a contradiction. The **entire closed side** consists of infinite actual sites. For a *finite* angular group this paragraph also applies whenever the two actual matches are impossible, without requiring the stronger abstract width-space obstruction: infinite realized point holonomy is then impossible in the first place.

## 2. A valuation lemma for consecutive normal directions

Let \(y\) have finite degree \(D\) over a conjugation-stable field \(K\), and let \(0\le j\le h\). For one class of scalar equations suppose there are actual unknowns \(z_1,\ldots,z_d,z'_1,\ldots,z'_d\in\mathbb C\) such that for each index used in this class
\[
 y^{-j}\sum_{\ell=1}^d a_{j\ell} z_\ell+
 y^j\sum_{\ell=1}^d b_{j\ell} z'_\ell=1,\qquad a_{j\ell},b_{j\ell}\in K .
\]
If \(h\ge d-1\) and \(D>2\sum_{\nu=0}^{d-1}(h-\nu)\), at most \(d^2+2d\) distinct indices can satisfy this system with some such coefficients at the individual indices. In our use \(y=x=\zeta_n\); both the proof and statement of the geometric applications use \(D=[K(x):K]\), not an irrationality test on the host orientation.

Replace \(y\) by an indeterminate \(X\) in the chosen system. The rank of its coefficient matrix and that of its matrix augmented by the constant column agree before and after evaluating \(X=y\). Indeed, in any Laurent minor each permutation term selects at most \(d\) positive exponents belonging to different chosen row indices, at most \(d\) negative exponents from different row indices, and possibly a zero constant-column exponent. Its absolute exponent is at most \(\sum_{\nu=0}^{d-1}(h-\nu)\). A nonzero such minor, after clearing its smallest exponent, has degree strictly below \(D\) and cannot vanish at \(y\). Thus the rational-function system is solvable over \(K(X)\). Rank at the specialization may equivalently be computed over \(\mathbb C\).

For a rational-function solution, let \(V,V'\) be the \(K\)-spans of the two groups of \(d\) coordinates. For each selected \(j\),
\[
 X^j=f_j+X^{2j}h_j,\qquad f_j\in V,\ h_j\in V'.
\]
The sets of finite vanishing orders at \(X=0\) of \(V,V'\), denoted \(A,B\), each have size at most \(d\), since vectors of distinct finite orders are linearly independent. If the two summands have unequal orders, or one vanishes identically, then \(j\in A\) or \(-j\in B\). Otherwise \(2j\in A-B\). There are at most \(d+d+d^2\) distinct indices. This elementary use of rational functions is only a rank test; no assumption of algebraic independence of the actual unknown coordinates is made.

Apply the lemma to either row of the support table separately. Choose a \(K\)-basis for the corresponding space; express the inner product as the sum of a complex quantity and its conjugate and absorb \(u_0\), the factor \(2\), and the **nonzero** right-hand side in the two groups of unknowns. The equations in each class have exactly the displayed form. In particular the different right-hand sides of the two rows need not be divided inside \(K\). A block starting at any other side is allowed by absorbing its initial phase in \(u_0\).

## 3. A two-host test without a normal-alignment hypothesis

Let \(H=24\) in the direct lane and \(H=60\) in the mixed lane. Assume \(n\ge H\) and respectively
\[
             D>132\quad\text{or}\quad D>570 .
\]
**In every block of \(H\) consecutive source sides there is an entire infinite closed side.** With \(h=H-1\), the two classes have at most \(8+15=23\), respectively \(24+35=59\), represented indices even with their full abstract spaces. The Laurent-degree tests above use \(2(23+22+21)=132\) or \(2(59+58+57+56+55)=570\) for the larger of the two classes. An index missed by both classes meets the unmatched-side conclusion in §1. At least \(\lfloor n/H\rfloor\) different whole sides are obtained from disjoint blocks, without counting an individual frontier's length or imposing a rim incidence assumption.

Let \(E_n\) be the number of exclusively owned true vertices. The exclusive rim consists of at most four open cyclic arcs (see [R14](../round-14/finite_contact_ledger.md), its pair-contact/rim count, and the [exclusive-vertex note](exclusive_vertex_hinges.md)). Let \(D_0\) be the sides containing some relatively open exclusive interval. These form at most four cyclic runs, and \(|D_0|\ge E_n\) by injection from each exclusive vertex to its clockwise side. Let \(F_0\) be the sides contained, **with both endpoints**, in one exclusive-owner arc. Then \(F_0\) too has at most four cyclic runs and \(|F_0|\ge E_n-4\): an arc containing \(e>0\) genuine vertices contributes at least \(e-1\) such sides. Thus \(E_n>4(H-1)\) guarantees an infinite closed side with some exclusive subinterval, and \(E_n>4H\) guarantees an entire **one-owner exclusive infinite closed side**. The stronger threshold is a convenient sufficient one, not optimal.

In the latter case one tagged closed triple contains a closed straight segment of length at least \(s_n/26\), every point of which has infinite actual component. Indeed the [first-event trichotomy](two_access_gates.md) on the entire ordinary source side cannot end in a bivalent chain joining a second leaf, since that would make the root component finite. Its two remaining alternatives give the length bound; [fixed-component coherent limits](finite_orbit_accumulation_and_coherent_carriers.md) preserve infinitude point by point on each fixed interior compact interval. For the final endpoint/length limit when the test intervals expand, use the following more precise observation: the largest component of the ordinary side minus the at most twelve exceptional parameters has fixed endpoints \(a,b\) and has length at least \(s_n/13\). Its one common word and all its finite prefixes are legal also on \([a,b]\) by closedness; the endpoints are infinite as they belong to the original infinite closed side. Stabilize the *same* pair-tail subsequences of frames and pass to their closed images on this full \([a,b]\); infinitude, including endpoints, follows from the fixed-component statement. In the immediate-triple case use the one finite word and closure. With only an exclusive subinterval one still obtains a nondegenerate whole-infinite closed triple segment by first choosing a compact exclusive subinterval of positive length. Triple contact does **not** assert three bad owners.

Example: if the source is the smaller-side-count \(n=2p\) with \(p\ge577\) prime, and the normalized finite angular group has rotation order \(q\) with \(p\nmid q\), then \(D=p-1>570\). This follows from \(\mathbb Q(\zeta_{2p})=\mathbb Q(\zeta_p)\) and cyclotomic degrees. The [circumradius count](exclusive_vertex_hinges.md) gives \(E_n\ge n/2=p>240\). The entire exclusive-side and \(s_n/26\) conclusions follow for *every* \(m>n\), including even \(m\) divisible by \(n\), and all host orientations and translations. In the mixed lane \(q>1\) is understood here. More generally the degree test in this section applies as written to infinite angular groups; e.g. it applies whenever \(K\cap\overline{\mathbb Q}=\mathbb Q\) and the actual cyclotomic degree is large enough. It is not a test true of all angle fields. Equal hosts have \(r'=r\); normalizing the cross equation then fails exactly where it must.

## 4. Shorter blocks when few source directions can match positively

For a finite point group having rotation subgroup \(C_q\), put
\[
 g_*=\gcd(n,\operatorname{lcm}(q,m)),\qquad
 A=g_*\quad(\text{direct}),\qquad A=2g_*\quad(\text{mixed}).
\]
At most \(A\) physical source sides have a candidate positive angular cross-match: for each determinant class pull the regular target normal star through the permitted angular rotations. The resulting set is a single coset of \(C_{\operatorname{lcm}(q,m)}\); its intersection with the source coset of \(C_n\) is empty or has size \(g_*\). In the mixed case the reflected star can give a second such coset. An angular candidate need not be an actual affine match.

Away from those directions use only the width space. Take \(H=9,\ D>30\) (direct) or \(H=25,\ D>180\) (mixed), using \(h=8,24\) and \(d=2,4\). Any \(H\) contiguous positively unaligned sides contain one unmatched and hence entirely infinite side. Deleting at most \(A\) aligned directions from at most four cyclic runs leaves at most \(4+A\) runs. Accordingly
\[
 \begin{split}
 E_n>4(H-1)+HA &\ \Longrightarrow\ \text{an infinite closed side with an exclusive interval},\\
 E_n>H(4+A) &\ \Longrightarrow\ \text{a whole one-owner exclusive infinite closed side.}
 \end{split}
\]
Indeed if the unaligned part has no \(H\)-run, it has at most \((H-1)(4+A)\) sides. Apply the count to \(D_0\) and to \(F_0\) above. The coherent triple conclusions apply unchanged. For instance, with \(n=2p<m,\ p\ge197\) prime, \(p\nmid qm\), the mixed case has \(g_*\le2,\ A\le4,\ D=p-1>180,\ E_n\ge p>196\): it yields an entire infinite side with an exclusive interval. For \(p\ge211\) that entire side can be chosen one-owner exclusive.

**Three-side version.** Suppose the relative group is direct, finite \(C_q\) with \(q>1\), \(n\) is even, and \(\gcd(q,n)=1\). A negative same-tag angular match then has \(R=1\) because \(-C_n=C_n\) and \(C_q\cap C_n=\{1\}\). Its translation vector belongs to \(Kt\) and must project to \(-2r\) on the source normal. Three consecutive unaligned sides cannot all do this if \(D=\varphi(n)>4\): writing their scalar conditions with nonzero \(a_j\in K\), one would get
\[
 X^2\det\bigl[(a_jX^{-j},\,\bar a_j X^j,\,1)\bigr]_{j=0,1,2}=0
 \qquad\text{at }X=\zeta_n .
\]
This is a polynomial of degree exactly four with leading coefficient \(-a_0\bar a_2\ne0\). This explicit three-row argument improves the block length from that given by the general valuation count at \(d=1\). Finiteness of the point group here ensures the removal of center exceptions despite the smaller width space omitting \(c\). Accordingly use the run inequalities above with \(H=3\), \(A=g_*\). For \(n=2p<m\), \(p\ge17\) prime, \(p\nmid m\), \(\gcd(q,n)=1\), we have \(g_*\le2\) and \(E_n\ge p>14\): this gives the smaller even–even example. If \(p\ge19\), one full side is exclusively owned and infinite.

**Limits.** None of the lower bounds precludes an infinitely recurrent straight triple carrier. The proof gives neither regularity of its three participating continua nor a distinct-host counterexample nor a Lean proof.

**Review.** The local support signs, three-row determinant, rank transfer, valuation count, two-class thresholds, finite- and infinite-holonomy center removal, and the whole-side conclusion were independently checked before recording. These are paper-level results.
