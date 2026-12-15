# Wild-boundary Round 04 — transverse projected area and the two-pair reduction

2026-12-15 JST. Paper proofs continuing Round 03. No Lean kernel check, independent referee certification, or claim of the unrestricted main theorem.

## 0. Exact results

Use the model of [R1–R3]: distinct equal-area closed regular polygon hosts, exact finite compact covers with pairwise disjoint ambient interiors in both placements, individual Euclidean isometries including reflections. The count is the sum of the numbers of interior components. Retain all the previous exclusions. In this round restrict to the remaining proper nondiscrete relative isometry group, i.e. its translation closure contains a line but not the full plane.

**TRANSVERSE-TWO.** If such a group occurs in a hypothetical three-component dissection, the unordered regular side counts must be (3,4) or (4,6). All three cores are non-Jordan by [R2]. The transverse translation period d must be positive. The two hosts' unoriented side direction sets, even after including their reflections across the common horizontal direction, must be disjoint. The square's orientation relative to the horizontal is not a rational multiple of pi. Exactly one of the square's two independent side vectors belongs to the rational span of the group translations enlarged as in §1.

This strengthens TRANSVERSE-60's 541-pair bound to TWO pairs, by general proofs rather than numerical enumeration of the 541 cases. In particular:

- **TRANSVERSE-PROJECTED-AREA:** a new projected-area identity for every linear functional over an appropriate direction field that annihilates d. Horizontal side terms vanish by the transverse distribution identity and the irrational side ratio.
- **NO-SHARED-DIRECTION:** any intersection between the two full reflection-orbits of unoriented side directions is impossible, for all side counts, including the two scale exceptions of CORE §6.
- **ISOLATED-DIRECTION-RANK:** if all directions of a host are isolated from the other host's reflection-orbit of directions, then its even side count belongs to {4,6,8}, or its odd side count belongs to {3,5}. The key dimension estimates follow from a recurrence on roots of unity, not an exhaustive rank test.
- **TRANSVERSE-SCALE:** combine the preceding results with the negative cyclotomic conjugate, the rank-three cases and a rational norm obstruction to reduce those five side counts to the two pairs containing a square.

**INVARIANT-LIMIT:** For EACH of (3,4) and (4,6) this round constructs exact equal-area parent polygons and three distinct normalized motions generating a proper nondiscrete group, satisfying all four specified parent-level necessary conditions: the finite nonhorizontal direction-resolved interval pairing of [R3] §3.2 by ACTUAL group maps, its actual-point-orbit angle congruence §3.3, the periodic symmetrized transverse width identity, and the exact irrational/cyclotomic scale relations of CORE §6. These examples are not three-piece dissections. They show that those four necessary conditions, even when imposed together for the same group and parents, do not logically exclude the last two pairs. A further constraint from the three-owner realization (e.g. actual contact paths, connectivity or orbit matching) is needed.

No actual dissection counterexample of noncongruent regular polygons has been obtained. The proper nondiscrete case is NOT completely excluded, and the full-plane dense case remains open from [R3].

## 1. Inputs and notation

From [R2] §5 and [R3] §1 normalize the three motions to id and two maps (x,y)->(x+a,epsilon_1 y+c_1), (x,y)->(x+b,epsilon_2 y+c_2), with a,b nonzero, a/b irrational, at least one reversing, and common horizontal direction e_x fixed pointwise. Choose the vertical origin so the transverse action group D consists of y-> +/- y+kd (integer k), with d>0, or just y-> +/- y with d=0. Every group element's horizontal shift belongs to aZ+bZ. Let

    V = (Qa+Qb)e_x + (Qd)e_y,
    R(x,y)=(x,-y).

V is a Q-vector space of dimension <=3 (<=2 if d=0), stable under R. It contains every translation vector of the relative group and also every affine offset of a reversing group element in these coordinates. It is an enlargement of the translation Q-span; none of the sufficiency arguments below silently identifies it with the actual translation subgroup.

Use two established results of [R3]:

(PAIR) All nonhorizontal sides of both hosts can be subdivided into finitely many intervals, with pairs given by actual group maps and opposite signed horizontal jump charges. For a host P write sigma_P=+1 for source S, -1 for target T. For a nonhorizontal side e write J_e=+1 if it is the left endpoint of a horizontal interior slice, -1 if the right endpoint. Its counterclockwise traversal satisfies J_e=-sign(dy). Paired intervals have opposite sigma_P J_e. Pair maps extend to their endpoints. Horizontal sides are not assumed paired.

(WIDTH) With horizontal slice width w_P(y), the functions
    W_P(t) = sum_k (w_P(t+kd)+w_P(-t+kd))
agree a.e. for S,T (for d=0 only the two terms). These functions have finite piecewise affine descriptions on a fundamental interval, or on the line for d=0. The proof in [R3] does not assume null piece boundaries.

Let D_P denote the set of unoriented side directions of P, in R/pi Z. Its full reflection family is D_P union (-D_P). Call a direction isolated for P if neither it nor its reflected direction belongs to the other host. A direction set of a regular j-gon is a coset of the subgroup of order j/gcd(j,2) generated by 2pi/j modulo pi. For even j, each direction occurs on exactly two opposite sides; for odd j exactly one. Let L_P denote side length and rho_P apothem. Equal-area distinct regular hosts have L_S/L_T irrational and outside
    K0=Q(sin(2pi/m),cos(2pi/m),sin(2pi/n),cos(2pi/n))
by [CORE] §6. Outside the two pairs (3,6),(4,12), their squared side ratio has a negative conjugate in a finite real cyclotomic field. We use this stronger negative-conjugate statement only outside its two exceptions.

## 2. Horizontal jump control and a new projected-area identity

### 2.1 Every parent's horizontal jumps cancel separately

A horizontal bottom side at height y has width jump +L_P there, a horizontal top side has jump -L_P; no other sides or vertices produce a jump in w_P itself. Orient the host boundary counterclockwise, so the horizontal edge's signed displacement Delta x is respectively +L_P or -L_P.

At a transverse residue t modulo dZ (use the real line when d=0), not fixed by negation, the jump of W_P is
    sum_(horizontal e: y_e=t mod d) Delta x_e
       - sum_(horizontal e: y_e=-t mod d) Delta x_e.
This follows by reflection reversing the direction of the jump. At a residue fixed by negation the expression is automatically zero. Equality (WIDTH) implies equality of jumps at every residue, using the one-sided limits of the piecewise affine functions. Since the two side lengths have irrational ratio, the integer coefficients of each length vanish separately. Thus each parent's W_P has no jumps, even if some horizontal directions were not covered by (PAIR).

Consequences:
(a) A regular odd parent with a horizontal side has just one such side, whose height y_0 must satisfy 2y_0 in dZ (with y_0=0 when d=0).
(b) A regular even parent with horizontal sides has bottom and top at y_b,y_t. Either both heights are fixed under negation modulo dZ, or they are congruent modulo dZ. Indeed if one is at a nonfixed residue, its jump must cancel with the other edge in the same oriented residue, not the negative residue (that would give the same sign). Therefore y_t-y_b=2rho_P belongs to Qd. Its apothem-diameter normal vector for the horizontal direction belongs to V.

### 2.2 Transverse projected-area identity (T-AREA)

Let K be a real subfield, and suppose for each of the two parents every unit side direction has both Cartesian components in c K for the SAME nonzero real scalar c. In particular every nonhorizontal side slope alpha=dx/dy belongs to K. Let U_j=(j/4)cot(pi/j) be the area of a regular unit-side j-gon.

For any K-linear functional phi:R->K with phi(d)=0, apply it to both coordinates of the host vertices, written Phi. No continuity or measurability of phi is assumed or used. Define the signed projected area by the shoelace formula on the resulting vertex chain; the image side vectors are the original unit directions multiplied by phi(c L_P)/c. Hence this chain is a translate of an overall scalar multiple of P, and its signed area is

    U_j phi(c L_P)^2/c^2.

To relate the two chains without projecting any wild piece, let l,u be the lower and upper endpoint heights of a nonhorizontal matched interval e. Its contribution to twice the signed projected area, using -2 integral y dx on the oriented projected line, is

    J_e alpha_e [phi(u)^2-phi(l)^2].

This holds because dx=alpha_e dy on the original line, alpha_e in K, so every inserted collinear point stays collinear under Phi. Endpoints can collapse or their projected order reverse; the algebraic telescoping formula still holds. If the pair map has vertical sign epsilon, its slope transforms by alpha' = epsilon alpha, and phi(y')=epsilon phi(y) because the transverse shift is an integer multiple of d. For epsilon=-1 the lower/upper endpoints swap, cancelling the change of slope. Thus the bracket times slope is unchanged by the pair map. Opposite sigma_P J_e makes the contributions cancel in the signed difference of the parent areas.

For a horizontal edge the signed area contribution is -phi(y_e) phi(Delta x_e). The individual jump cancellation of §2.1 makes the sum of these terms zero for each parent: group horizontal edges by the transverse residue orbit {t,-t}; when t is fixed, phi(y_e)=0 because 2y_e in dZ. Otherwise phi(y_e) equals +phi(t) or -phi(t) according to its residue, and phi(Delta x_e)=+/-phi(L_P). The signed integer coefficient is exactly the individual jump coefficient, hence zero. This also covers d=0. We have proved

    U_m phi(c L_S)^2 = U_n phi(c L_T)^2
    for all K-linear phi with phi(d)=0.                     (2.1)

If all the nonhorizontal pairs of ONE parent stay within that parent, the identical proof applies to it alone with its own direction field K and scalar c; the result is

    U_j phi(c L_P)^2=0
    for all K-linear phi with phi(d)=0.                     (2.2)

In (2.2) the field need only contain the slopes and normalized directions of that one parent. This is a necessary condition on projected parent chains, not a projected dissection or an interchange of a discontinuous function with integration.

### 2.3 Scale consequences

Suppose L_S/L_T is outside K in (2.1). In the K-vector space R/Kd consider the classes of c L_S, c L_T. Linear functionals to K separate vectors and can be prescribed on linearly independent classes by extension of a vector-space basis. If just one class is nonzero, choose a functional nonzero on it; if both are independent, choose values 1,0. Both contradict (2.1). If both are nonzero and dependent, write the first class as k times the second, k in K. Evaluating at a functional nonzero on the second class gives U_m k^2=U_n. Equal physical areas give k=+/- L_S/L_T, contrary to nonmembership in K. If both classes are zero then c L_S,c L_T are in Kd: for d=0 this is impossible, and otherwise their ratio is in K, again a contradiction.

Thus whenever the common direction hypothesis of §2.2 holds with a field excluding the side ratio, no witness is possible.

From (2.2), the individual host satisfies c L_P in Kd. In particular if its directions are at rational angles to the horizontal axis, take c=1 and a finite real cyclotomic field K containing all its unit direction components. If d=0 this is impossible; if d>0 then L_P/d is in K and its square is totally positive (strictly positive under every embedding).

## 3. Direction-resolved endpoint identities on an algebraic quotient

### 3.1 Doubling by reflection to remove all reversing pairs

Use the four tagged polygons S,T,RS,RT, with the same signs sigma_P on a polygon and its reflection. For each pair of (PAIR), if its map preserves orientation keep it and its R-reflected copy; if its map reverses orientation, pair the original first interval with the reflected second by composing with R, and pair the reflected first with the original second. In either case all resulting maps are translations with vectors in V. The left/right horizontal jump is unchanged under R, so opposite signed charges are maintained. These translations need not be elements of the original group in this auxiliary doubled system; they belong to V, which is all that is needed for the algebraic identities below.

Let X=R^2/V, a torsion-free additive Q-vector space, and write [z] for the class of z and delta_[z] for its atom in the group algebra Q[X]. For each actual unoriented nonhorizontal direction, summing over the matched intervals gives

    sum_(tagged sides e in that direction)
        sigma_P (delta_[b_e] - delta_[a_e]) = 0,             (3.1)

where a_e->b_e is the positive (counterclockwise) orientation of the full side. Indeed for a translation preserving the interval, opposite signed J means opposite signed counterclockwise traversal, and the endpoints have the same classes. Cancel in each pair and telescope subdivisions. This uses endpoint identities only in a finite sum. The quotient need not be a Hausdorff topological group or geometric torus.

Q[X] has no zero divisors: the finite supports of any proposed product lie in a finite-dimensional Q-subspace, and after clearing denominators in a basis they lie in a free abelian group of finite rank. Its group algebra is a Laurent polynomial integral domain. The same reasoning applies to any quotient of a real vector space by a Q-linear subspace, in particular R/Kd for a field K containing Q. We use this elementary algebra rather than any locally finite dense-group periodization.

### 3.2 Even isolated direction: tangent or normal belongs to V

Suppose P is even and a nonhorizontal direction is isolated. Choose an oriented side a->b of P with vector t=b-a, outward unit normal nu, apothem rho and center C. The opposite side has the same length and opposite direction. If D_P and -D_P intersect they coincide (cosets of the same finite subgroup). In that case RP is a translate of the same centrally symmetric polygon shape. Otherwise only P has the direction under consideration. Thus in (3.1) the contribution for this isolated direction is, up to an overall nonzero sign, a product of

    (delta_[t/2]-delta_[-t/2]),
    (delta_[rho nu]-delta_[-rho nu]),
    sigma,

where sigma is the positive finite center counting measure (one or two centers according to the case). This follows directly by writing the two edge midpoints as C +/- rho nu and their endpoints as midpoint +/- t/2. No other parent contributes. The center measure is nonzero even if two centers have the same quotient class. Since the group algebra is an integral domain, either t belongs to V or 2rho nu belongs to V.

For a horizontal direction of an even parent we obtain the same alternative, with the normal option, from §2.1(b), without claiming that its intervals were paired.

In complex coordinates relative to the polygon center, normalized vertices z_i=zeta_j^i (circumradius scaled to 1), the two options are the vectors proportional to
    (zeta_j-1) z_i,    (zeta_j+1) z_i,
because the first is the side vector and the second is twice the side midpoint relative to the center. Opposite sides give their negatives. Normalization here is an ordinary plane similarity, preserving Q-dimension of V; the vectors asserted to lie in V in physical coordinates include the circumradius and rotation factor.

### 3.3 Odd hosts: a horizontal side is forced, then an edge or reflected-midpoint option

By [R3] §3.4, signed interval lengths balance in each reflection orbit of directions. Irrational side ratio gives zero signed integer count separately for each parent. An odd regular parent has one side in each unoriented direction; any nonhorizontal direction missing its reflection would violate this balance, so its direction set meets and hence equals its reflection. The involution of this odd-cardinality direction set has at least one fixed direction. Its only possible fixed directions are horizontal and vertical. A vertical side would contribute a single nonzero horizontal jump to its own reflection orbit, impossible. Thus a horizontal side exists.

Call its height y_0 and midpoint M_0. By §2.1(a), 2y_0 in dZ. Modulo V, reflection about y=y_0 and R agree. The regular polygon is symmetric about the perpendicular bisector of its horizontal side; therefore reflection about that side line sends P to its central inverse 2M_0-P. Each nonhorizontal direction has a unique side in P and the oppositely oriented side in this reflected copy.

For any isolated nonhorizontal side a->b, (3.1), with the reflected copy replaced by 2M_0-P modulo V, factors up to sign and a unit monomial as
    (delta_[b-a]-1)(delta_[a+b-2M_0]-1)=0.
For example the four signed endpoints are [b]-[a]+[2M_0-b]-[2M_0-a], which factor by expanding the displayed binomials after a shift and sign. Therefore either b-a in V or a+b-2M_0 in V.

Take the base side to be z_0=1 to z_1=zeta_j after ordinary similarity normalization. These alternatives become the normalized vectors
    (zeta_j-1) z_i,    (zeta_j+1)(z_i-1).
For the base i=0, the second vector is zero, an automatic option; no pairing of the base is asserted. This completes the odd analogue.

## 4. NO-SHARED-DIRECTION: complete exclusion of common reflection-direction families

Assume D_S union (-D_S) intersects D_T union (-D_T). By reflecting the representative of one parent if necessary, arrange that their unreflected direction sets intersect. All the hypotheses used here are unchanged: (WIDTH) is invariant under R, horizontal jump control is unchanged, and the signed pairing can be reflected on that parent (composing its incident maps with R), preserving transverse form +/-y+kd and opposite charges. Equivalently work directly with the doubled four-parent system of §3.1. Reflection does not change area or side counts. Write U=D_S union D_T in this choice of representatives. Fix a common unit side direction at angle theta. In axes aligned to it, all unit side directions of both parents have coordinates in K0^2, where K0 is the CORE field of §1. This follows from rotations through integer multiples of the two exterior angles and possible reversal of the unit vector.

### 4.1 If U meets its reflection

In the common side-aligned axes, horizontal reflection R maps one unit vector u in K0^2 to another v in K0^2 up to sign (choose that sign). If J is the rotation by pi/2, RJu=-Jv, so in these axes its matrix is [v,-Jv][u,Ju]^t with entries in K0. The reflection matrix in a frame rotated by theta has entries +/-cos(2theta), +/-sin(2theta). Consequently tan(theta) belongs to K0 if cos(theta) is nonzero, by the half-angle identity, and if cos(theta)=0 use the vertical unit direction directly. Choose c=cos(theta) when nonzero, and c=1 otherwise. The original Cartesian components of every unit side direction are in c K0.

Apply T-AREA (2.1) with K0 and c. The proof also works after reflecting the representative of a parent, as explained above: the pair maps still have the required transverse form. The side ratio is outside K0 for EVERY distinct regular pair by CORE §6, including both exceptional pairs. Section 2.3 gives a contradiction. This argument uses a common scalar c rather than adjoining absolute angle sines/cosines, which could unnecessarily enlarge the field and lose the exceptional-pair scale obstruction.

### 4.2 If U is disjoint from its reflection

No direction in U is horizontal or vertical (both are fixed by R). Both parents must be even by §3.3. Write m<n for their side counts, L,M for their side lengths, p=n/2,q=m/2. The common directions are the intersection of two cosets of cyclic subgroups of orders p,q; its size is gcd(p,q)<=p/2. In particular the larger parent has at least two directions absent from the smaller, and absent also from its reflection since U and -U are disjoint.

By §3.2 choose tangent or normal vectors in V for these absent directions. Two can be chosen real-linearly independent. If there are at least three distinct directions, the tangent-or-normal selections cannot all be parallel, since a fixed line can serve at most two distinct directions. If there are just two and they are not perpendicular, any choices are independent. If they are perpendicular, parallel selections would be a tangent and a normal of lengths M and M cot(pi/n). Their common line has nonzero vertical projection, since U contains neither horizontal nor vertical directions. For d=0 no such vector in V is possible at all. For d>0 the ratio of the nonzero vertical components of parallel vectors in V would be rational. But cot(pi/n) is irrational for even n>=6: rational cot would imply rational 2cos(2pi/n), an algebraic integer and hence an integer. It lies in [1,2) for n>=6, equal to 1 only at n=6, where cot(pi/6)=sqrt(3). Contradiction. Thus two independent vectors exist (and d>0 is forced).

In axes aligned to the common side direction their normalized coordinates divided by M lie in K0^2 (cot(pi/n) belongs to K0). Their physical vertical coordinates belong to Qd. Solving the invertible two-by-two K0-linear system gives
    M sin(theta), M cos(theta) in K0 d.                    (4.1)
All vertex-height differences of the larger parent therefore belong to K0 d.

If the smaller parent has an isolated direction, §3.2 gives its tangent or normal vector in V with nonzero vertical component. Since its direction and apothem factor also lie in the common side-aligned field, the analogous vector scaled to length factor M instead of L has vertical component in K0 d by (4.1), nonzero. The quotient of the two components gives L/M in K0, contradiction.

Otherwise every smaller direction is shared. Choose one. In the doubled endpoint identity (3.1) project further to the quotient of vertical coordinates R/(K0 d), using the homomorphism [z]->[y]. This is well-defined since the vertical projection of V lies in Qd. Only the unreflected copies have this direction. The larger parent's edge endpoint contributions vanish, since its vertex-height differences lie in K0 d. The smaller's pair of opposite edges has a center atom times the two factors for its vertical tangent and vertical normal components, exactly as in §3.2, now in Q[R/(K0 d)]. By the integral-domain argument one of those components belongs to K0 d. It is nonzero because neither direction is horizontal or vertical. The corresponding component with length factor M also belongs to K0 d and is nonzero by (4.1). Their ratio L/M belongs to K0. Contradiction again.

The two subcases exhaust U. Therefore every proper nondiscrete witness must have DISJOINT full reflection-direction families.

## 5. ISOLATED-DIRECTION-RANK: the side counts now belong to {3,4,5,6,8}

All directions are now isolated. Work in the ordinary similarity normalization of one parent, with vertices z_i=zeta_j^i, and E=Q(zeta_j). Let V' be V after removing the circumradius and phase factor. The choices of §3.2 or §3.3 belong to V' intersect E, a Q-space of dimension <=3. We derive the exact dimension restrictions without enumerating side counts.

### 5.1 Even j

Write j=2p. For each i=0,...,p-1 select one of
    (zeta_j-1)z_i,  (zeta_j+1)z_i
in V', including the horizontal direction by its normal option when present. Denote by W their Q-span. A Q-linear functional ell:E->Q annihilating W obeys, with l_i=ell(z_i),
    l_(i+1)=+l_i or -l_i
at each i according to the chosen option. Hence l_i for i=0,...,p are all determined by l_0, and l_(i+p)=-l_i. These values determine ell since the roots span E. The annihilator of W has dimension <=1, giving dim W>=phi(j)-1.

If j has an odd prime divisor r, the annihilator is in fact zero. For ell nonzero, l_0 cannot be zero, and all l_i/l_0 are +/-1. Applying ell to the cyclotomic relation
    sum_(k=0)^(r-1) zeta_j^(jk/r)=0
would make an odd sum of +/-1 equal to zero, impossible. Thus dim W=phi(j).

Since dim V'<=3, an even j with an odd prime divisor has phi(j)<=3; for j>=4 this forces j=6. To see directly, phi(j) is even for j>=3 and a prime r dividing j has r-1<=phi(j), so r=3; higher exponents of 2 or 3 would already give phi(j)>=4 or 6 respectively. For a pure power of 2, phi(j)=j/2 and the bound phi(j)-1<=3 gives j<=8. Thus the even possibilities are exactly the necessary list 4,6,8 (no feasibility assertion).

This also shows that for j=6 the chosen vectors span the full two-dimensional E, and for j=8 they span at least three dimensions, hence their span equals V' in the latter case.

### 5.2 Odd j

Use the forced horizontal base z_0->z_1. For i=1,...,j-1 select one of
    (zeta_j-1) z_i,   (zeta_j+1)(z_i-1)
in V'; take the automatic zero second option for i=0. An annihilating functional ell now obeys
    l_(i+1)=l_i
or
    l_(i+1)=l_0+l_1-l_i
for i>=1, with l_j=l_0. For a fixed list of options, all l_i are determined as either l_0 or l_1. The root relation sum_i z_i=0 imposes a nonzero linear relation on l_0,l_1: its coefficients are counts of the two choices, both positive since the first two indices occur. Thus the annihilator has dimension <=1, and the selected vectors span a space of dimension >=phi(j)-1.

It follows that phi(j)<=4, so odd j>=3 is 3 or 5. Indeed its prime divisors are <=5, and 9,25,15 already have totients >4. For j=5 the selected vectors span at least three dimensions, hence the whole V' if such a witness exists.

Together these two recurrence arguments give the five-element side-count set {3,4,5,6,8}, or ten distinct unordered pairs, before any scale comparisons. They are the main arithmetic replacement for a 541-case enumeration.

## 6. TRANSVERSE-SCALE: reduce the ten pairs to exactly two necessary possibilities

### 6.1 Vertical scale from two independent options, or a horizontal odd base

For an even parent of j>=6 from the five-element list, there are at least three distinct unoriented directions, so among the tangent/normal choices of §3.2 at least two are real-linearly independent. In axes aligned with a side, their coordinates are L times vectors with entries in a real cyclotomic field K_j. Their physical vertical components belong to Qd. With theta the side-axis phase, solving the same two-by-two linear system as in §4.2 yields
    L sin(theta), L cos(theta) in K_j d.
For d=0 this is impossible. For d>0 it gives L^2/d^2 as a nonzero sum of two squares in K_j, hence totally positive.

For an odd parent with its horizontal base at height y_0, every nonhorizontal side has nonzero vertical tangent component. If the tangent option of §3.3 holds, this component is a nonzero L times a real cyclotomic coefficient in Qd. If the reflected-midpoint option holds, its vertical component is twice the difference between that side midpoint height and the base midpoint height, also a nonzero L times a real cyclotomic coefficient. Nonzero follows because the other side midpoint cannot lie on the supporting base line of a strictly convex regular polygon. Thus d>0 and L/d belongs to a finite real cyclotomic field. In particular its square is totally positive.

For a square whose phase is a rational multiple of pi, (2.2) applies to its own paired nonhorizontal sides (all isolated) with c=1 and its real cyclotomic direction field. Thus again d>0 and L^2/d^2 is totally positive. For an arbitrarily oriented square with two independent options, the two-vector argument applies as above. These are separate sufficient conditions; no total-positivity inference has been made for a square with only one independent option and irrational orientation.

Since two different counts cannot both be 4, at least one of the parents is of the types already forcing d>0. This excludes the entire order-two transverse action case d=0.

### 6.2 Negative conjugate excludes all nonexceptional pairs without the remaining square condition

If both parents satisfy the total-positivity condition of §6.1, enlarge their finite real cyclotomic fields to a common one. The ratio of their positive sums of squares is totally positive under every real embedding. The negative-conjugate test of [CORE] §6 then excludes all distinct regular pairs except (3,6) or (4,12). The latter does not occur in the five-element set. Therefore all nonexceptional pairs not involving a square with irrational phase and just one independent option are excluded.

### 6.3 Exclude (3,6) by an exact rational norm argument

Let L be triangle side length, H=sqrt(3)L/2 its altitude, and M the hexagon side length. The triangle base is horizontal. In §3.3 either option for any nonhorizontal triangle side has vertical component of magnitude H: a side connects base to apex, and twice its midpoint height difference from the base is also H. Hence H/d=r in Q, nonzero.

For the hexagon the choices of §5.1 span E=Q(zeta_6)=Q(i sqrt(3)). Its circumradius is M. With a suitable vertex phase theta, both vectors M exp(i theta) and i sqrt(3) M exp(i theta) belong to V. Their vertical projections give
    p=M sin(theta)/d in Q,
    q=sqrt(3) M cos(theta)/d in Q.
Consequently M^2/d^2=p^2+q^2/3. Equal areas give L^2=6M^2, so H^2=(9/2)M^2. Substitution gives
    9p^2+3q^2=2r^2.
There are no rationals A,B,C with C nonzero and A^2+3B^2=2C^2. Clear denominators to primitive integers. Reduction modulo 3 forces both A and C divisible by 3 (2 is a nonsquare modulo 3); division by 3 then forces B divisible by 3. Contradiction. Take A=3p,B=q,C=r. Thus (3,6) is excluded even though the usual negative-conjugate test does not settle it.

### 6.4 A square paired with a pentagon or octagon is impossible by the rank-three span

For j=5 or 8, §5 shows that the selected vectors span V after undoing normalization, because there are at least three Q-independent ones and dim V<=3. In ordinary axes aligned to that parent's side, each such vector divided by its side length M has real coordinates in a finite real cyclotomic field K_j. This follows from the explicit root formulas and circumradius/side length ratio 1/(2 sin(pi/j)), also real cyclotomic. Hence EVERY vector in V, in these axes after division by M, has coordinates in K_j.

For an isolated square direction at least one tangent/normal vector belongs to V. Both options for a square have length L (cot(pi/4)=1). Its squared norm therefore gives
    L^2/M^2 = x^2+y^2, x,y in K_j, not both zero.
This is totally positive, contrary to the negative conjugate for (4,5) and (4,8). This argument does not require the square's relative orientation to be algebraic or rational.

### 6.5 Final theorem and residual square condition

Sections 4–6 eliminate every distinct pair from the original 541-pair upper list except (3,4),(4,6). For either remaining pair, the square has irrational phase relative to the horizontal and cannot have two independent options, by §6.2. In a square the two opposite-direction normal choices are just its other side vectors, up to sign. Thus at least one of its side vectors belongs to V, but both cannot: if both belonged to V the independent-vector scale argument would apply. The resulting necessary conditions are exactly those in TRANSVERSE-TWO §0.

This proof needs no individual enumeration even of the ten pairs except the two exceptional arithmetic configurations explicitly addressed above and the square cases. No physical finite multi-site, owner-circle surface, polygonalization, or locally finite whole-group orbit sum has been asserted for wild boundaries.

## 7. INVARIANT-LIMIT: both remaining pairs satisfy all four parent-level tests

The following constructions are exact MOTION AND PARENT DATA, not dissections. They deliberately show the limit of the four necessary conditions used above. A genuine dissection would need to realize the abstract rim matches by actual owner boundaries, three connected interiors, and the same three individual motions. None of that realization is asserted.

A common elementary square-pairing observation: let a square have perpendicular side vectors t=(u,d), w=Jt=(-d,u) with u,d>0 and area A=|t|^2. Suppose the actual translation subgroup contains t and a horizontal vector lambda=(A/d,0). Then the two opposite sides parallel to w match by translation t (up to sign). The two opposite sides parallel to t lie on lines separated by w. Since
    det(t,lambda)=-A=-det(t,w),
lambda maps one of those lines to the other. Its displacement along the line may be arbitrary, but t is an actual translation. Reduce the along-line displacement modulo t, splitting one length-|t| interval into at most two subintervals, and translate by lambda plus suitable integer multiples of t. This matches the two opposite segments exactly, with opposite horizontal jump charges. Both directions are nonhorizontal. All maps used belong to the actual translation subgroup. No continuous shift not in that group is used in the wraparound step.

The square's periodized width with period d is constant A/d. Indeed its uniform area distribution under vertical projection is A times the convolution of normalized interval densities of the vertical side projections d and u, up to translation; the periodization of the first density is 1/d. Thus its symmetrized width W is 2A/d independently of its center.

### 7.1 Equilateral triangle and square

Choose d=1, triangle altitude H=2, side length L=4/sqrt(3), and area A=L. Put its vertices at (0,0),(L,0),(L/2,2). Set
    u=sqrt(L-1),
    t=(u,1), w=(-1,u).
The square with these side vectors has area u^2+1=L. Choose the normalized three motions
    id,
    g(x,y)=(x+u,y+1),
    h(x,y)=(x+L/2,2-y).
They are distinct. The horizontal shifts a=u,b=L/2 are rationally independent: u^2/b^2=4/L-4/L^2=sqrt(3)-3/4 is irrational. The vertical group is y-> +/- y+k, k integer. Actual translations include h^2=(L,0), g(hgh^-1)=(2u,0), and g=t. Thus the translation closure contains the horizontal line, since the first two shifts are rationally independent, and is proper since all vertical translation components are integers. This is exactly the remaining group regime, not a group artificially enlarged to match the sides.

The glide h takes the triangle's left nonhorizontal edge onto its right nonhorizontal edge, reversing vertical orientation and preserving horizontal left/right charge opposition. Its horizontal base is unpaired, as permitted by [R3] (its height 0 is fixed by negation modulo the period). In the square, use the square-pairing observation with lambda=h^2=(L,0) and t=g. Thus all nonhorizontal intervals of both hosts have finite matches by actual group elements, and their signed charges cancel within each parent.

The actual-point-orbit angle condition of [R3] §3.3 follows directly from these matches by its endpoint-angle telescoping proof, including exceptional vertex heights. In fact for this example it holds separately on each parent: use the same proof with just that parent's pairs, since its own horizontal sides have angle zero. The triangle's three vertices lie in the same group orbit (h maps the left base endpoint to apex, and apex to the right endpoint), as required for an odd count. The square's corresponding endpoints are paired by actual maps, not only modulo V.

For 0<y<2, w_triangle(y)=L(1-y/2); elsewhere zero (endpoint values immaterial). On 0<t<1 its unsymmetrized periodization is L(3/2-t), and at -t it is L(1/2+t). Therefore W_triangle=2L=W_square. The square orientation is irrational in units of pi: its side angle theta has 2cos(2theta)=2-sqrt(3), whose conjugate 2+sqrt(3)>2 is impossible for a sum of a root of unity and its inverse. Hence its directions cannot share the triangle's rational-angle family. The side length ratio is exactly that of equal-area triangle and square; its CORE scale relation holds.

This is a simultaneous example for all four parent-level tests for (3,4). It does NOT give the three pieces or show that the particular motions can realize any three-component dissection.

### 7.2 Square and regular hexagon

Take the unit-side regular hexagon with vertices at phases k*pi/3 around the origin. Let d=sqrt(3)/2 and A=3d its area. Set
    u=sqrt(3d-d^2),
    t=(u,d), w=(-d,u).
The square with these side vectors has area A. Choose
    id,
    g(x,y)=(x+3/2,y+d),
    h(x,y)=(x+(u-3/2)/2,-y).
Here a=3/2,b=(u-3/2)/2. The ratio u^2/a^2=(2sqrt(3)-1)/3 is irrational, so a,b are nonzero and rationally independent. Vertical action group is y-> +/- y+kd. Actual translations include
    g=(3/2,d),
    g'=hgh^-1=(3/2,-d),
    lambda=gg'=(3,0),
    (0,2d)=g(g')^-1,
    h^2=(u-3/2,0),
    t=g h^2=(u,d).
The horizontal translations 3 and u-3/2 are rationally independent, and vertical translations have discrete period, so the closure is proper nondiscrete.

For the two nonhorizontal unoriented directions of the hexagon, opposite sides are translated onto each other by the apothem-diameter vectors (3/2,d) or (3/2,-d), up to sign. Both are actual group translations. Its horizontal pair could also be matched by (0,2d), though that is not needed. The square-pairing observation applies with lambda=(3,0) and t=g h^2, because A/d=3. Thus all nonhorizontal interval matches use actual group elements, individually within each parent. Actual-orbit angle congruence follows separately on each parent by [R3] §3.3 as above.

For |y|<d the hexagon width is 2-|y|/d, zero outside; its periodization of period d is 3 a.e. Thus W_hexagon=6=W_square. The square's side angle theta obeys 2cos(2theta)=2-2sqrt(3)/3, which has rational nonintegral field norm 8/3, hence is not an algebraic integer; it cannot be a sum of a root of unity and its inverse. So its orientation is irrational in units of pi, disjoint from the hexagon reflection direction family. The side lengths obey the exact equal-area square/hexagon relation, including CORE §6.

This is a second simultaneous parent-level example for the full suite of requested necessary conditions. As in §7.1 no three-piece allocation or connected-interior witness is supplied.

### 7.3 What these examples establish, and what they do not

Both examples have the required number of distinct normalized motions and the correct type of actual generated group, equal-area noncongruent regular hosts, exact finite nonhorizontal pairing with signs, exact point-orbit angle congruences, periodized transverse distributions and algebraic length relations. Thus a proof which uses ONLY these parent-level conditions cannot logically rule out every proper nondiscrete motion datum. In particular the 541-pair program using just those conditions cannot achieve an empty list.

They have NOT been tested against every finite orbit Hall inequality of [R1], nor do they specify piece interiors, boundary-contact paths, bad loci or a compact exact cover. They are not counterexamples to the main theorem. The use of a finite interval match by a group word must not be confused with realization of that word as a path along actual seams of three pieces.

## 8. Remaining problem and next target

The proper nondiscrete case now has only two unordered side-count possibilities:

    equilateral triangle <-> square,
    square <-> regular hexagon.

Both require d>0, disjoint reflection direction families, an irrationally oriented square with precisely one independent side vector in V, and three non-Jordan cores. These conditions leave continuous motion parameters and the unknown piece shapes. No assertion is made that every datum satisfying them admits a dissection. The full-plane dense regime of [R3] is unchanged.

The immediate remaining proof target is to use constraints depending on the REALIZATION by three owners, not just the four parent-level invariants. Possible routes are the generic orbit Hall conditions with the actual THREE allowed maps, the finite contact components of SLICE-FINITE with prescribed edge labels (rather than arbitrary paired group words), and the topology of three non-Jordan cores at exceptional horizontal levels. For triangle-square the unique triangle-tip ownership from the Dudeney generalization is an additional genuine geometric restriction; it is not automatically supplied by the parent endpoint pairing. These routes have not been solved here.

No actual noncongruent-host dissection counterexample has been constructed. The main theorem and complete exclusion of the proper nondiscrete class remain open in this investigation. The two-pair reduction is a paper proof depending on the established R1–R3 results and CORE scale separation; no new Lean formalization or exhaustive feasibility search is claimed.

## Source and persistence ledger

- [R1] [ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), generic orbit injection, hole and two-motion exclusions.
- [R2] [ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), §§3.6,4,5, discrete exclusion, WILD-LOCUS, proper group classification. The lattice projected-area identity of R2 is NOT applied to dense groups; §2 here derives a different projected-area identity from finite transverse pairing.
- [R3] [ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), §§1.1,2,3.2–3.4,4, SLICE-FINITE, nonhorizontal parent interval matches, angle congruence, reflection direction length balance, previous 541-pair bound. Its §1.2 was a width-only square/hexagon example; §7.2 here strengthens it with actual group interval maps and angle congruence. The two new examples are checked by explicit identities, not numerical tolerances.
- [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §6, irrational length ratio and nonmembership in K0, and the separate negative-conjugate test outside (3,6),(4,12). The new proof explicitly retains both exceptions until independently handled.
- [DG] [Dudeney generalization ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), §2, triangle-tip ownership (suggested as an additional constraint for the remaining Dudeney pair, not imported as a general regular-polygon theorem).

Research base 4930f4eca545ecfac044546ed38f7e59182600f7. Continue research/regular-polygon-dissection-wild-boundary; add only this ROUND-04.md. No modification of previous proof files, other research/formalization branches, or ChatGPT-Context.
