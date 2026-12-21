# How many actual finite-component vertices can a pair of different regular hosts have?

**Classical, unconditional in the angle-field parameters specified below.** In the full-plane-dense, three-regularized-core situation, fix the angular data of the three allowed moves in the normal form below. The number of true vertices of **each** host whose actual tagged closed-owner component is finite is bounded by a constant depending only on those angular data. The bound is uniform over both side counts, side lengths, host centers, and host orientations. It includes mixed orientations and algebraically dependent angles; it does not assert a universal constant for all possible angle fields. For direct torsion-free angles with no nonreal algebraic constants, much smaller bounds are immediate, including all but at most two vertices per host for two counts at least five which are not in ratio two.

This is an obstruction to hiding infinite dynamics away from the true corners, not a proof that the remaining three-core case is impossible. In particular it uses neither a no-three-pieces conclusion nor a dissection by polygonal pieces.

## 1. Parameter field, cosets, and finite stabilizers

Normalize the three moves to the identity and two generators; choose as first a nonidentity direct rotation and center it at zero. The rotation is available in the terminal dense lane (see [R3](../ROUND-03.md)); the assertion here also applies whenever this normalization is available. The variant with both relative moves translations is not part of this argument. Rotate all common coordinates so the remaining nonzero offset is a positive real number \(\beta\). If that offset is zero the motions have a common center, covered by the older radial obstruction. In complex notation the two generators have linear parts \(z\mapsto uz\), and \(z\mapsto wz\) or \(z\mapsto w\bar z\). Let \(K=\mathbb Q(u,w)\) in these axes. Its generators have modulus one, so \(K\) is stable under ordinary conjugation. **Do not adjoin all roots of unity** or the two host normals to this field. All actual words have offsets in \(V=\beta K\); this additive subgroup is invariant under all the linear parts. In the mixed case \(w\) measures the reversing linear part in the offset-aligned coordinates, so the fixed data include that relative phase.

Let \(d=|\mu(K)|\), the number of complex roots of unity in \(K\); it is finite and at least two. Indeed \(K\) is finitely generated over \(\mathbb Q\); over a purely transcendental subfield with finite transcendence basis it has some finite degree \(D\). Each finite algebraic-constant subextension has degree at most \(D\), by independence of that basis over algebraic constants. Thus \(K\)'s algebraic constants form a number field and contain finitely many roots of unity (cyclotomic degrees tend to infinity). Let \(q\) be the order of the torsion subgroup of the **orientation-preserving rotational image** of the actual affine group \(G\). This cyclic subgroup lies in \(\mu(K)\), so \(1\le q\le d\). Put \(\tau=1\) for all-direct, \(\tau=2\) if a reversing motion occurs, and set
\[
       B_k=\max(2,\gcd(k,d)),\qquad M=\tau q d.
\]

**Chord observation.** In *any* regular \(k\)-gon, any coset \(z+V\) contains at most \(B_k\) of its vertices. Write the vertices \(p_j=c+\alpha\zeta^j\) for \(\zeta=e^{2\pi i/k}\) and \(\alpha\ne0\). If three distinct indices \(i,j,l\) lie in a single coset, then
\[
    w_0={p_i-p_j\over p_l-p_j}={\zeta^i-\zeta^j\over\zeta^l-\zeta^j}\in K,\qquad
                   {w_0\over\overline{w_0}}=\zeta^{\,i-l}\in\mu(K).
\]
When the coset contains at least three vertices, any two indices can be chosen as \(i,l\) using another as \(j\). Their roots lie in a single coset of \(\mu_k\cap\mu(K)\), proving the claim. The same argument applies to the vertex set of any translated or nontrivially complex-scaled regular star, not only to the actual host.

**Basepoint observation.** Both \(V\) and its complement are invariant under the entire affine group. Every nonidentity direct motion fixing a point must be a rotation \(z\mapsto az+t\) with \(a\ne1,\ t\in V\). Its center \(t/(1-a)\) lies in \(V\). Hence the stabilizer of any \(p\notin V\) injects by determinant into \(\{1,-1\}\). In particular, in either tag there are at most \(B_k\) true vertices of its \(k\)-gon to which this low-holonomy argument need not apply. We **do not** assume these vertices have infinite physical orbits or that every finite site elsewhere has a regular boundary.

## 2. Unoriented central direction ledger in one finite actual component

Assume a true corner \(p\notin V\) belongs to a finite actual tagged component \(O\). Choose actual charts to the sites of \(O\) from one base there, and include all actual charts differing by the realized point stabilizer. There are at most \(\tau\) such frames at each physical site by §1. For every allowed edge between sites, composition permutes the full frame sets there. Choose a common positive radius for disjoint (within each tag) site disks on which all absent closed owners stay absent and the true host is its exact tangent cone, half-plane or plane.

On the template disk the sum of source host indicators over the framed sites equals the sum of target host indicators, away from finitely many host rays. For clarity, outside the finitely many pulled-back closed owner frontiers each host-interior site has a unique open owner; that motion matches its framed point to the unique framed target point using that owner there (use the inverse on the target). Nonincident labels cannot occur on these disks. This proves equality on a dense open set within each open angular cell. Each host mask is constant on the cell, giving the asserted equality of the angular step functions. This does not assume a zero-area actual frontier.

Differentiate these *finite step functions* around the circle and push their atomic jumps to the unoriented direction circle \(D=\mathbb R/\pi\mathbb Z\). Full-plane and ordinary-rim centers contribute zero (the half-circle has opposite jumps at two antipodal rays). At a true vertex of a counterclockwise polygon, let \(L^-,L^+\in D\) denote respectively the incoming and outgoing edge lines. In physical angular coordinates its contribution is \(\delta_{L^+}-\delta_{L^-}\): the outgoing ray begins the material sector and the other radial ray on the incoming side ends it, with lines now unoriented. For a chart with orthogonal part \(A\), in template coordinates the term is
\[
              \det(A)\bigl(\delta_{A^{-1}L^+}-\delta_{A^{-1}L^-}\bigr).
\]
The determinant is essential when a motion reverses orientation. The sums of these terms for source and target framed true vertices are equal. This is a finite direction identity in an individual actual component; no arithmetic operation is being applied to the unknown piece boundaries.

Partition \(D\) into its cosets modulo \(\pi\mathbb Q/\pi\mathbb Z\). At one true vertex both incident true directions belong to a **single** such rational-angle class after its chart is applied. In a class let \(a\) and \(b\) be the numbers of source and target *framed* vertices. The actual orthogonal maps at all source occurrences of a fixed determinant in this class take at most \(q\) different values: two such charts pull rationally separated physical side directions back to rationally separated template directions, so the ratio of their linear parts is a finite-order rotation in the actual linear image. The same holds at target occurrences. For one fixed orthogonal part \(A\), all centers arising from a given physical basepoint \(p_0\) lie in \(Ap_0+V\), and two frames with the same center and linear part are identical affine isometries. The chord observation now yields
\[
                0\le a\le \tau q B_n,\qquad 0\le b\le \tau q B_m.
\]
Push the signed atomic equality on this class by the additive map taking a finite integer combination of directions to its sum in \(D\). Changing the chart reverses angle differences precisely when its determinant is \(-1\); the preceding determinant therefore cancels this change. Each true source vertex contributes its actual positive turn \(2\pi/n\bmod\pi\), and each target vertex gives \(2\pi/m\bmod\pi\). We obtain the quota
\[
                         2a/n-2b/m\in\mathbb Z.                         \tag{1}
\]
Every finite true vertex outside \(V\) has a framed occurrence in a nonempty class obeying these tests.

For example, with fixed angle data and fixed \(n\), if \(m>2nM\), every true vertex of the larger \(m\)-gon outside \(V\) has an infinite **physical** orbit. Indeed a positive \(2b/m\) would be less than \(1/n\), while (1) puts it in \(\tfrac1n\mathbb Z\). This already gives at least \(m-B_m\) actual infinite corners for every pose. In the all-direct case \(q=1,d=2\) (e.g. two algebraically independent direct angular multipliers), \(a,b\le2\). For \(n,m\ge5\) the absolute value of (1)'s expression is strictly below one, whence \(a/n=b/m\). If the two counts are different and neither is twice the other, there is no nonzero such pair: **every** true vertex outside \(V\) in both hosts has infinite physical orbit. This particular condition excludes the half-turn from the actual angular group, not merely nonreal algebraic angular constants from the field.

## 3. A uniform finite-corner bound even for resonant side-count ratios

We prove
\[
 \begin{array}{ll}
       \#\{\text{finite actual true vertices in either specified host}\}
         \le 8 M^2+d, &\text{all direct},\\
       \#\{\text{finite actual true vertices in either specified host}\}
         \le 24 M^2+d, &\text{mixed}.
 \end{array}                                                            \tag{2}
\]
These constants are convenient, not suggested to be sharp. Unlike the example after (1), (2) has no restriction on the relation between \(n,m\).

In each class of §2 pair the positive and negative flags of the difference of the two sides of the direction identity, separately at each exact template line direction. Each physical occurrence contributes one positive and one negative flag within one tag (before the source minus target convention). If all pairs in the chosen matching are cross-tag, then \(2a=2b\), so \(a=b>0\) in a nonempty class. Assume \(n<m\). By (1), \(l=2a/n-2a/m\) is a positive integer, \(n<2a\), and
\[
                     m={2an\over 2a-ln}\le 2an<4M^2.
\]
Thus if even one all-cross class exists the asserted bound holds just by the sizes of the two hosts. In every other case we may charge each nonempty class to an occurrence of a same-tag matched pair.

Here is a count of physical corners that can participate in same-tag matches *all hosts poses allowed*. Write \(p_j=c+\alpha\zeta^j\) as before and let \(u_j=\alpha\zeta^j(\zeta-1)\) be its outgoing vector; incoming is \(u_{j-1}\). Two matching pulled-back flags determine a group motion mapping \(p_j\) to \(p_k\) with the indicated unoriented directions. In the direct case the physical endpoint signs must be different. In one of the two orders it takes the outgoing flag at \(j\) to the incoming flag at \(k\). Write \(Qz=\rho z\); then for \(\epsilon=1\) or \(-1\)
\[
  \rho\zeta^j=\epsilon\zeta^{k-1},\qquad
  p_k-\rho p_j=(1-\rho)c+\alpha\zeta^k(1-\epsilon\zeta^{-1})\in V.
\]
There are at most \(q\) admissible \(\rho\), since they are roots of unity in the actual direct image. For fixed \(\rho,\epsilon\) the coefficient of \(\zeta^k\) is nonzero and the set of offsets is a translated regular star. The number of indices \(k\) with allowable offset is at most \(B_k\), where on the right the subscript denotes the host's *side count*, not a vertex index. Each such target index determines the first index. Counting both endpoints gives at most \(4q B_k\) participating physical vertices in a \(k\)-sided host from direct matches.

For a reversing linear part \(Qz=\rho\bar z\), the two endpoint signs must be the same, since the chart determinant supplies their opposite signs in template coordinates. An outgoing-to-outgoing match gives
\[
  -\rho\bar\alpha\zeta^{-j-1}=\epsilon\alpha\zeta^k,\qquad
  p_k-\rho\overline{p_j}=c-\rho\bar c+\alpha\zeta^k(1+\epsilon\zeta).
\]
An incoming-to-incoming match uses
\[
  -\rho\bar\alpha\zeta^{-j}=\epsilon\alpha\zeta^{k-1},\qquad
  p_k-\rho\overline{p_j}=c-\rho\bar c+\alpha\zeta^k(1+\epsilon\zeta^{-1}).
\]
For either type the ratio of any two admissible \(\rho\)'s is a finite-order rotation in the actual group, hence at most \(q\) choices in that type. Neither displayed star coefficient vanishes when the side count is \(\ge3\). Applying the identical coset bound to \(p_k-Qp_j\in V\), there are at most \(4qB_k\) participating physical vertices for each of the two reversing types. These estimates allow a reversing motion fixing a vertex to pair two different frames there; they do not require the matched physical points to be distinct.

Over the two hosts the total number of candidate chargeable *physical* vertices is at most \(4q(B_n+B_m)\le8M\) in the direct case and \(12q(B_n+B_m)\le12M\) in the mixed case. Each such vertex outside \(V\) belongs to only one actual physical component, has at most \(\tau\) possible frames there, and at either frame both incident directions lie in the same rational-angle class. It can therefore be charged by at most \(\tau\) classes. Each charged class has at most \(M\) occurrences from either tag. Every finite true vertex outside \(V\) occurs in at least one class under consideration; those inside \(V\) number at most \(B_n\) or \(B_m\), each at most \(d\). This proves (2). A single infinite component may still contain multiple corners: (2) counts physical corner sites and is **not** by itself a lower bound on the number of distinct infinite components.

**Limits and provenance.** This finite-chart argument complements the [intrinsic Hamel field test](hamel_direction_field_and_vertex_flags.md), the [endpoint tensor test](endpoint_flag_moment_and_infinite_corners.md), and the [large relative cyclotomic degree side test](finite_angle_exclusive_infinite_sides.md). Unlike the latter it counts true corners rather than entire sides, and it uses no negative-conjugate test. Unlike a generic choice of poses it places no restriction on how the regular polygons were placed relative to the fixed intrinsic group. No count here excludes an infinite component or proves that its frontier cannot be arbitrarily wild.
