# Follow-up 04: the remaining finite rotation order must be divisible by twelve

2026-12-05 JST. Parent independent audit c99ed49e6bdfe2548f3c838388e5d906d18278c0.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139; Lean pin 8509c389cb7720d36a5f81702d9fdb00ebf4b394.
Paper derivation, no enumeration or Lean evaluation.

## 1. Result

In the remaining mixed-sign finite-rotation family of FOLLOWUP-03-SPLIT-FIELD.md, the order n of the relative rotation must satisfy 12 | n. This rules out all remaining orders not divisible by 3 or not divisible by 4, including n=4,6,8,10. The new argument uses only the earlier residual-free split-direction field theorem, the finite exterior first-return pairing, and linear algebra in a smaller cyclotomic field. It does not use finite residual saturation, the retained curved-arc diagram, Half, Anchor, the model generator or a finite search. The prior exclusion of the rational-reflection family itself used the earlier fourth-root field theorem; the present claim concerns the residual family with irrational reflection multiplier.

## 2. Setup and the smaller translation space

Normalize T to side 2, S to side a=3^(1/4), h=a²=sqrt(3). Gauge by a majority-sign original motion, and center the nontrivial relative rotation, writing

    r(z)=lambda z,   s(z)=mu conjugate(z)+b,    |lambda|=|mu|=1,

where lambda has finite order n. Set F=Q(lambda), E0=Q(zeta_lcm(n,12)). The earlier residual-free split-field theorem in FOLLOWUP-03-SPLIT-FIELD.md proves, for the remaining mu not in E0 case, that

    d=mu conjugate(b),
    span_E0{b,d}=E0(a),   dim_E0 span{b,d}=2,
    mu,b in E0(a).

In particular b,d are independent over F, and a is not in E0. The prior group reductions leave n even >=4. We will use

    W=F b + F d,   dim_F W=2.

F is stable under ordinary complex conjugation. W contains all affine translation parts of G=<r,s> and is preserved by multiplication by lambda and the antilinear map J(z)=mu conjugate(z), because J exchanges b,d and conjugates F coefficients. This is a statement about the actual affine words, not the topological closure of G.

Use FOLLOWUP-03-STRAIGHT-RETURN.md to align S by a relative word, so one S side coincides with part of a T side. Choose the complex axes so that this T side is horizontal, with positive boundary tangent +1. The square also has positive directed sides 1,i,-1,-i. A rotation of the coordinate axes by a rational T direction does not change lambda or F; it multiplies b,d by the same unit in E0 and replaces mu by its product with an E0 unit. The displayed field/span properties are unchanged. The common origin remains the rotation center. The T vertices can be written z0, z0+2, z0+1+ih, in positive order. The S vertices can be written z1, z1+a, z1+a+ia, z1+ia.

Every exterior-return interval is transported by an actual g in G. Its linear part must preserve orientation: a reversing word has multiplier lambda^k mu, so maps an E0 unit direction to mu E0 disjoint from E0. Both exterior direction sets are in E0. Thus every return word has linear part lambda^k. Within the same polygon the paired interval orders are reversed; across T and S they are forward, by the exact first-return orientation formula. These facts apply to the refined intervals even when genuine passes exist.

## 3. Quadratic endpoint identities over F, not E0

Take any F-linear functional P:C -> F annihilating W. We do NOT assume P commutes with multiplication by i, h, or the T side directions that might lie outside F. All such maps exist by basis extension in C/W. On a straight interval with supporting unit direction u use endpoint weight

    J(p,q)=(P(q)^2-P(p)^2)/u².

It is independent of the sign chosen for u, antisymmetric under endpoint reversal, and additive on actual straight subdivisions. For each exterior return word g, P(gp)=lambda^k P(p), since its translation lies in W. Its direction is multiplied by lambda^k, so J(gp,gq)=J(p,q). Summing paired intervals within each placement cancels reversed pairs, and across placements identifies the forward pairs. Telescoping along the subdivided exterior sides proves equality of full exterior sums. This proof is entirely exterior-based; we do not need to extend J to every internal carrier or impose its equivariance under the reversing generator.

Put A=P(z0), x=P(1), y=P(ih), p=P(a), q=P(ia), all in F, and omega=(-1+ih)/2. The T unit side directions are 1,omega,omega², so their inverse squares are 1,omega,omega². Its exterior sum is

    (1-omega)(4Ax+4x²)+(omega-omega²)(2A(x+y)+(x+y)²)
    = 6x(A+x)+ih(2Ay-x²+2xy+y²).

The S sum, using the alternating denominators 1,-1,1,-1, is -4pq (the center/translation terms cancel). Therefore for EVERY such P,

    6x(A+x)+ih(2Ay-x²+2xy+y²)=-4pq.                 (QF)

All directions and positions in this formula are actual. The formula does not assume that the projected triangle is equilateral or the projected square nondegenerate.

We also use restrictions of this invariant to a return-closed set of exterior directions: if every interval on a particular union of full exterior sides pairs within that union, their J sum vanishes. This follows from exactly the same cancellation, without constructing an independent subdissection.

## 4. An obstruction to W having both exterior scales

Suppose W contains w and a u where w is a nonzero rational multiple of one of the T unit side vectors and u is 1 or i. Then w, a u are F-independent because w,u lie in E0, a not in E0, F subset E0. Since dim_F W=2,

    W=F w + F a u.

Write mu=U+a V with U,V in E0 and V nonzero. The decomposition is unique since E0(a)/E0 is quadratic. Apply the antilinear map J preserving W to both basis vectors. Comparing their E0 and a E0 parts gives

    V conjugate(w)/u in F,    h V conjugate(u)/w in F.

Indeed these are respectively the coefficient of a u in J(w) and the coefficient of w in J(a u). The first is nonzero. Their quotient is

    h |u|²/|w|² = h/|w|² in F.

As |w|² is a nonzero rational number, this forces h in F. Thus a pair of the indicated pure-scale vectors in W is impossible whenever h not in F.

## 5. Exclude 3 not dividing n

Suppose 3 does not divide n. The numbers ih and h do not lie in F: the automorphism of Q(zeta_lcm(n,12)) which fixes zeta_n and i and interchanges omega and omega² exists by the Chinese remainder theorem (choose exponent 1 modulo lcm(n,4) and -1 modulo 3). It changes the signs of ih and h.

The unoriented directions of the three T sides belong to distinct orbits under rotations by lambda^k and sign change. Identifying any two of them would require a rotation whose order is divisible by 3. At most one such T orbit can meet the two perpendicular S directions: identifying two distinct T directions with S directions would require a rational rotation of angle a nonzero multiple of π/3 or π/6 modulo π, with order divisible by 3. More explicitly, the angle difference between distinct unoriented T directions is ±π/3 modulo π; subtract an S difference 0 or π/2 modulo π to obtain ±π/3 or ±π/6 modulo π. Adding a possible sign reversal does not remove the factor 3 from the rotation order. Since both exteriors are already aligned, the two other T sides have direction orbits that meet no other exterior side.

We first show that W contains a nonzero rational multiple w of a T unit vector. For either unmatched T side L segment [v,w0], its refined intervals pair only within the same side. In particular all the transport words preserve orientation and the line direction. One may also sum the endpoint invariant with values in the free abelian group on G^+-orbits of flags (point, unoriented supporting line): an interval p->q gives [q,L]-[p,L]. Within this side all the reversed return pairs cancel and telescoping gives [w0,L]=[v,L]. Thus some preserving relative word maps (v,L) to (w0,L). Its linear part preserves L direction, hence is I or -I. If I, its translation is the full side vector, a nonzero rational multiple of a T unit vector, in W. If neither of the two unmatched sides has such a translation, the corresponding words are half-turns with centers precisely their side midpoints. Composing these two half-turns gives a translation twice their center difference, equal up to sign to the vector of the third T side. Again it is in W and has the required form. This endpoint argument uses the full side only after telescoping; no assumption of two equal half-side intervals is made.

For every P as in §3, P(w)=0. Since the T directions are 1 and (-1±ih)/2, this yields x=0 or y=±x. In (QF) the right side and the term 6x(A+x) lie in F. Since ih not in F, the other coefficient must vanish:

    2Ay-x²+2xy+y²=0.

If x=0, (QF) gives pq=0 immediately. If y=±x, the coefficient equation becomes ±2x(A+x)=0, and again (QF) gives pq=0. Consequently P(a)P(ia)=0 for every P annihilating W. If both [a] and [ia] were nonzero in C/W, a functional to the infinite field F nonzero on both would exist (if independent assign both 1, if dependent assign one 1). So a in W or ia in W. Together with the previously obtained w, §4 forces h in F, contradiction.

Thus 3 divides n.

## 6. Exclude 4 not dividing n

Now suppose 3 divides n but 4 does not. As n is even, n=2 mod 4. Then omega and ih=omega-omega² are in F, but i is not: the automorphism on Q(zeta_lcm(n,4)) given by exponent 1+n fixes zeta_n and sends i to -i. Therefore h=(ih)/i is not in F.

Every T unit direction belongs to F, as do the horizontal S directions. The vertical S directions ±i cannot be transported to any of these by multiplication by lambda^k, since that would imply i in F. Reflections are already unavailable on all exterior returns. Hence the two vertical S sides are a return-closed set. The J sum on these two sides is exactly -2pq by direct difference-of-squares expansion at their four endpoints. It must vanish for every admissible P. Thus pq=0, and as above a or ia lies in W.

Since ih in F, y=ih x. Substitution into (QF) reduces the T sum to -4ih x² (the A terms cancel). Since pq=0, this gives x=0 for every P; hence 1 in W. Now §4 with w=1 forces h in F, contradiction.

Thus 4 divides n, and together with §5 we conclude 12 divides n.

## 7. Scope and remaining parameters

This directly eliminates the remaining finite-order mixed families with n not divisible by 12. It uses the finite exterior first-return theorem and the earlier residual-free E0(a) translation-span theorem, but no full corner diagram, no residual saturation and no enumeration. For n divisible by 12 the smaller F already contains i,h, so the pure-scale obstruction in §4 does not contradict field membership. The finite-rotation family with n divisible by 12, mu outside E0, and independent b,mu conjugate(b) remains open here. No claim that such affine parameters realize a dissection is made. See the companion surface and endpoint-holonomy results for additional restrictions, and the synchronized-refinement mixed-area identity for a separate approach to the remaining quadratic extension.
