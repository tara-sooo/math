# C — round 5: half-turn quadratic-degree theorem and affine congruence
2026-12-03 JST. Continue research/dudeney-reflections-c-algebraic. Paper proofs, not Lean-checked, no full lower bound or literature-priority claim.
Assignment: round-05-synthesis.md at 6741d656cd8cb8b5cc9268e0d4219824e407a599. Prior C: bb0d22821961c41806197a05593ee24b64f17953 C-round-04.md; 7786ee14dcf4a598bfa995a4220368495cd82260 C-round-03.md. Read the actual new half-turn proof at dfc39538eb1f823b24de777b2577ee409fd945c5 round-05-halfturn-mirror-slope-a.md, D15-D21 at 21f2661d8a717a38bcd8b6093cbbd635fbb7fdaa D-round-04.md, F12/F13 at 63af48a684d28c4c6b332dddded2ff400a95c8d2 F-round4.md. Use D5 signed normal transport at 36980dd25d17e8d664c4d27e76143ac5c9a3626a D-round-02.md, D1 at 9310bab4f3ea60180c29f91ab98ece187c6e5096 D-independent-audit.md, E3.1-2 at 92717455d68013b14a4f005ca4a526c4baa47738 E/round-03.md. All paths under research/dudeney-reflections/ in tara-sooo/math. Actual polygon and material-side incidences as in C11/F10; no arbitrary owner-word cutoff. No external literature search.

Notation: h=sqrt(3), a=3^(1/4), T=(0,0),(2,0),(1,h), S side a, F=Q(h). Mixed maps normalized L1=I, L2=R!=I, L3=M (reflection). K=Q(h, entries R,M). C13 gives actual square side vector in K²: if T-S anchor exists, unit normal and a in K, otherwise actual scaled normal in K². We use the actual vector conclusion, not just existence of a sum-of-squares representation.

## C24. Strengthen C15: square direction anchor without excluding -I

Theorem. Assume R!=I and the linear group <R,M> contains no quarter-turn (neither J nor -J). Then in the actual length row graph at least one of the following holds:
(i) a component contains both a T and an S row;
(ii) a closed walk based at an S row has reversing linear word, or a walk between S rows has reversing linear word.
In (ii) the square unit normal is fixed up to sign by a reflection obtained by correcting the walk by the known square quarter-turns. In particular for half-turn R=-I the square normal is either the image of a fixed T normal by one of I,-I,M,-M, up to sign/quarter-turn, OR its line is a mirror eigenline or a line making 45 degrees with the mirror. This is not a general invariant-axis assertion for other rotations.

Proof. Use D5 original length graph with exterior terminals merged by each actual target side. Its directed normal equation is n_v=eta_e H_e n_u, eta=-sigma_u sigma_v. All closed directed transports on actual normals must fix the nonzero normal; in absence of a reversing linear closed walk based at an S row their matrices are identity: the signed preserving rotation fixes a nonzero vector, hence identity. For a component with several S rows, a preserving walk between adjacent S rows would require its H to be a quarter-turn up to sign; impossible. Under negation of (i),(ii), S-bearing components therefore contain only a singleton row or an opposite pair. Along walks joining opposite rows the directed normal transport is -I (the underlying H is preserving and sends the actual normal to its negative up to eta). No claim that these components are balanced or that opposite rows necessarily lie in a single component; unlike C15 this also handles -I in the group.

Keep all actual scalar interval lengths fixed. Assign independently arbitrary v,w in R² to two consecutive S outer rows, and -v,-w to the opposite rows. In each S-bearing component propagate these vectors from one row; the identity directed holonomies and opposite-row transport just verified guarantee every relation, even if one opposite pair is split into two components. Keep all other normals actual. Every material-side scalar balance holds. T outer normal sum zero; S outer normal sum zero since opposite vectors cancel with equal side scalar totals a. Thus by C11/G1-G2 all face closures are equivalent to the two affine-linear equations u3(v,w)=0. Their solution set contains actual unit consecutive normals, hence an affine space of dimension at least two in R^4. For each solution, C11 signed area proof gives a² det(v,w)=h=a². This contradicts C15's elementary lemma that an affine subspace of real 2x2 matrices with determinant constantly 1 has dimension at most one (translate by an invertible member, then all directions traceless nilpotent, compare with one rank-one Jordan nilpotent). This proves the dichotomy without any assumption about balanced signed components or flat count.

For R=-I, <R,M>={I,-I,M,-M}. If (i), the direction statement follows by direct normal transport. If (ii), for S rows i,j, the actual relation gives J^(i-j) H n=eta n. H=+/-M, so the corrected reflection has axis rotated from M's axis by an integer multiple of pi/4 (possibly choose its perpendicular eigenspace). Thus the actual square sides are parallel to the mirror axes or at 45 degrees to them. This establishes the assertion for all placements, not only the previous concrete mirror slope a.

## C25. Main theorem: the half-turn branch has only quadratic mirror fields

Theorem. For a common three-piece dissection in mixed signs with R=-I, the finite mirror slope m in T coordinates MUST satisfy [F(m):F]=2. Vertical slope is excluded as well (its matrix entries lie in F). The theorem is unconditional on relative translations, material flat count, ordinary bends/cycles, and square orientation. It excludes all degree >=3 and all transcendental slopes, not merely slopes with an unfavorable real embedding.

Proof. M's entries are rational functions of m, and conversely m=M21/(1+M11) for finite m, so K=F(m). If m in F or vertical, C13 and the embedding h->-h exclude. Thus m outside F throughout. Define unnormalized orthogonal projections
    z_+(x,y)=x+m y,  z_-(x,y)=-m x+y.
Both invariant axes for every L_i. Their squared norm is 1+m². On each projected line the group of affine maps is generated by a reflection (from R=-I) and a translation d (possibly zero; from M on +, or difference of the two reflection offsets on -). Its orbits are {z+nd,c-z+nd : n in Z}. By F12.1 apply the finite slope-jump (A) and signed function-jump (B) atom invariants to projected area densities. For unnormalized projection, density is perpendicular slice length divided by ||e||; area integral h, so the same formulas with projected coordinate gaps apply. No assumption about actual square center or translation modulus.

The three triangle vertices have distinct coordinates on either axis because any equality would force m in F (or vertical). Let b,c>0 be consecutive projected gaps and D=b+c. Triangle profile is a tent with atoms
    2h/(bD), -2h/(bc), 2h/(cD).
Define signed binary forms (variables X,Y; specialize X=1,Y=m)
    U={2X, X+hY, -X+hY},
    V={-2Y,hX-Y,hX+Y}.
These are the three projected T edge differences on the two axes, up to sign. Their projective zero lines are pairwise distinct within each list, and DISJOINT across lists: U zeros at slopes infinity,+/-1/h; V at 0,+/-h. In particular no form in U proportional to any in V. The sum of squares of the two coefficients of EACH form is 4 (h²=3). All arguments about polynomials below can be made homogeneously, so a root at infinity causes no loophole.

Let r,s>=0 be the magnitudes of the two square side projections on +; on - they interchange. By actual vector descent C13,
    r,s in K,   r²+s²=h(1+m²)=:L.                         (25.1)

First exclude r=0 or s=0. The square projection is then a constant density on an interval of length rho>0 (same rho on both axes). It has no A atoms, so all three T projected vertices must be in one orbit: every nonempty proper subset of the three triangle atom weights has nonzero sum. Thus d!=0 (three distinct points cannot lie in a reflection-only orbit), and two vertices share a preserving residue mod d. Hence d is a nonzero rational multiple of a projected T edge difference. Triangle has no B atoms, while square has B atoms +h/rho,-h/rho at interval endpoints. Signed B orbit equality forces rho in d Z if the orbit's signed quotient is nonzero (endpoints must be related by preserving element); otherwise both endpoints have reversing stabilizers, implying 2rho in d Z. Therefore rho is a nonzero rational multiple of a U-form and a V-form. Their equality would force m in F, by nonproportionality. Contradiction. Hence r,s>0.

Now the square has continuous projection profile with A atoms +gamma,-gamma,-gamma,+gamma at z,z+r,z+s,z+r+s, gamma=h/(rs). Repeated middle point is allowed. On EACH axis one of two alternatives holds:
- O (one orbit): all three T atoms in the same orbit. Then d!=0 and d is rational multiple of a triangle edge projection as above. Square A sums vanish on each orbit. Pair two positive occurrences with two negative occurrences by orbit. For one pairing, z~z+r and z+r+s~z+s; the other exchanges r,s. If either relation preserving, r in dZ. If both reversing, difference of the coordinate sums gives 2s in dZ. Hence one of r,s is a nonzero rational multiple of one of the respective U or V forms (allow signed rational coefficient to absorb absolute value).
- N (nonzero integer): some T atoms in distinct orbits, so either a singleton endpoint or a singleton middle has nonzero orbit sum that is an integer multiple of gamma. Consequently
    2rs = n |P(m)|
for some positive integer n and P the product of TWO DISTINCT forms of that axis (bD, cD, or bc, up to sign). This includes every partition of three distinct vertices into >=2 orbits. It is only a necessary condition, no assumption that satisfying it implies realizability.

If both axes have O, either the same projection magnitude is a rational multiple of a U-form and a V-form, forcing m in F, impossible; or after relabeling r=k U_i(1,m), s=l V_j(1,m), k,l nonzero rationals. Equation (25.1) then gives a polynomial of degree<=2 over F:
    k² U_i(1,m)² + l² V_j(1,m)² - h(1+m²)=0.
It is not identically zero: if the homogeneous quadratic identity held, sum of its X² and Y² coefficients would give 4(k²+l²)=2h, impossible. Hence [F(m):F]<=2. This reasoning alone would not handle an N alternative.

Use C24 to eliminate the higher-degree possibilities even when N occurs. In half-turn G has no quarter-turn. If there is a T-S component, square unit direction is one of the fixed T unit directions (side tangent or normal, differ by quarter-turn), transformed by I,-I,M,-M. M preserves the absolute projections on its two eigenaxes. Thus r,s, up to interchange, have the exact form
    r=(a/2)|U_i(1,m)|, s=(a/2)|V_i(1,m)|
for the SAME triangle edge (normal/tangent swaps them). Therefore
    2rs=(h/2)|U_i(1,m) V_i(1,m)|.
An N equation on either axis equates this to n times the absolute value of a product of two forms from that one axis. Absorb sign into rational coefficient. The resulting homogeneous quadratic is NONZERO, since the root set of U_i V_i contains one U root and one V root, while the other product has two roots of the same list. Hence m satisfies a nonzero polynomial over F of degree<=2.

Otherwise C24 forces the square orientation to be either aligned with the mirror axes or at 45 degrees to them. The aligned case was just excluded by zero projection. For the diagonal case r=s, so 2rs=L=h(1+m²). If N occurs, the resulting quadratic h(X²+Y²)=+/- n P(X,Y) cannot be an identity because P vanishes on real lines whereas the left is positive definite. Again m has degree<=2. These cases and both-O exhaust all possibilities. Since m not in F, its degree is exactly two. QED.

Additional consequence: the candidate half-turn mirror field is a quartic number field over Q containing F. If T-S component exists, then by C13 a in K and hence K=Q(a) (both are degree two over F). All other quadratic extensions of F require no T-S component and the square must be diagonal to the mirror. In that diagonal branch at least one axis has N (both O would force SAME r=s rational multiples of disjoint forms, giving m in F). Thus the remaining m lies in the explicitly specified roots of
    h(1+m²)=+/- n P(1,m), n positive integer, P a product of distinct U or distinct V forms.
If other axis is O, additionally L=2k² E(1,m)² for rational k, E the corresponding form. If other axis is N, equate both integer products. All are necessary, not sufficient. This reduces arbitrary half-turn mirror slopes to exact quadratic field cases without angle/word enumeration. It improves the preliminary degree<=4 argument obtained by simply squaring the mixed O/N equations, because C24 imposes square orientation first.

## C26. Check of the new integration slope-a proof; generalize it to infinitely many slopes

Read and independently checked the proof at dfc39538eb1f823b24de777b2577ee409fd945c5. C13 actual vector hypothesis supplies r,s in K. Projection atom normalization is valid for nonunit e; triangle coefficients and square multiplicities correct. Its three ratios for each axis exactly cover nontrivial orbit partitions, even coincident square middle atoms. At m=a the two sorted triples are 0,2,1+a^3 and -2a,0,h-a; denominators bD,cD,bc and bounds/conjugation correct. Square tests use F(a)/F quadratic, d square in F(a) iff d or d/h square in F, and the listed norms/non-square tests check. Pairing orbit cancellation allows reversing relations with 2s in d Z, not necessarily s in d Z; integration proof only uses rational multiples, correct. Final coefficient comparison in basis 1,a,h,a³ correct, including both nonbase cases. No issue identified in this proof. Below give an independent generalized exclusion that includes m=a and uses fewer distinct square-class calculations.

Theorem. For R=-I, any mirror slope
    m=k a,  k rational,  99/100 <= k <=101/100,
    k congruent 1 mod 11 and mod 13
is impossible. Here rational congruence means denominator prime to the specified prime and numerator congruent to denominator. Infinitely many distinct slopes satisfy these conditions, e.g. k=1+143/N for sufficiently large positive integers N prime to 143. Applies also under the triangle symmetries or changing chosen mirror axis by global reflection. This is an actual new family, not just the one slope a.

Proof. K=F(a)=Q(a). Write L=h+3k². Since 1.3<a<4/3, 1.7<h<1.75, and a³>2.2, the sorted T projections are
    +: 0,2,1+k a³
    -: -2k a,0,h-k a.
In particular m<h and m h>1. C25 already excludes r or s zero (alternatively L nonsquare as residue below). By C25's O/N dichotomy it suffices to rule out the three integer ratios on each axis.

On + axis:
    bD=2(1+k a³), cD=3k² h-1, bc=2(k a³-1).
Use 2rs<=L. Then L/[2(1+k a³)]<1 and L/(3k² h-1)<2. Hence only possible endpoint ratio is beta/gamma=1, which gives
    (r+s)²=L+(3k² h-1)=(3k²-1)+(1+3k²)h.
For a middle singleton, 2rs=2n(k a³-1). The real automorphism a->-a fixes L, so |2r's'|=2n(1+k a³)>L, impossible.

On - axis:
    bD=2k a(h+k a), cD=3-k² h, bc=2(k a³-k² h).
We have L/[2k a(h+k a)]<1 and L/(3-k² h)<4. Hence only beta/gamma=n=1,2,3 possible, yielding
    (r+s)² = 3k²+3n+(1-nk²)h.
For middle singleton, conjugation gives |2r's'|=2n(k a³+k² h)>L, impossible. All inequalities follow with the above rational bounds: L<4811/1000; 4(3-k² h)>=4(3-(101/100)²*7/4)=4.8593>L. Plus bD>6, minus bD>7, plus cD>3.99; both conjugated middle denominators >6. No floating approximation is used in the proof (finite decimals here are exact rationals).

One modular square test handles all remaining endpoints uniformly. X^4-3 has simple root 4 modulo 11 and simple root 2 modulo 13. Hensel gives embeddings Q(a) into Q_11,Q_13 sending a to corresponding lifted roots. Any unit with nonsquare residue cannot be square in K (square root would have valuation zero and square residue). Since k congruent 1, evaluate the above d values at k=1 and h=a²=5 mod11 or 4 mod13:
    expression                         prime   residue (nonsquare)
    L=h+3k²                            11      8
    plus beta d=(3k²-1)+(1+3k²)h       13      5
    minus beta n=1                     11      6
    minus beta n=2                     13      5
    minus beta n=3                     11      2
Squares among nonzero residues mod11 are {1,3,4,5,9}; mod13 {1,3,4,9,10,12}. All listed values are nonzero and excluded. The residue computations were also searched exactly with a short Python prime/root/Legendre-symbol loop; table above is self-contained proof. Therefore both axes must have O.

We now prove both-O impossible for EVERY nonzero rational k, not just this interval/congruence class, at slope m=k a. The U list is {2,k a³-1,k a³+1}, V magnitudes {2k a,h-k a,h+k a} (signs immaterial even outside chosen interval). Their Q-spans Q+Q a³ and Q a+Q h have zero intersection. Hence distinct projections must be selected, r=x U_i, s=y V_j, x,y nonzero rational. Square sums:
    U²: 4, 1+3k² h +/- 2k a³;
    V²: 4k² h, 3+k² h +/- 2k a³.
If both base choices, compare constant coefficients in r²+s²=3k²+h: 4x²=3k², impossible. Exactly one nonbase leaves nonzero a³ coefficient. If both nonbase, opposite signs and x²=y² forced. Then constant coefficient 4x²=3k², h coefficient 4k² x²=1, requiring 3k^4=1, impossible rational k. This concludes both-O contradiction. Thus the congruence family excluded. For general rational k outside the interval/congruence, integer endpoint ratios may remain; the both-O exclusion is still universal in this rational-multiple family, not an assertion that every k is solved.

## C27. Infinite-order survivor tan(theta/2)=a: affine word congruence

Keep R infinite order with half-angle parameter a. D1 implies M=R^{-k} S_j (integer k, triangle-side reflection S_j). Use complex coordinates rotated so S_j is conjugation; rotation R is multiplication by z with
    z+z^-1=2h-4,
    minimal polynomial f(Z)=Z^4+8Z^3+6Z^2+8Z+1.
Proof as C16: h recovered from z+z^-1, z nonreal so quadratic over real F, irreducible degree4 over Q. Normalize g2 at its rotation center, g1=id, g2(w)=z w, g3(w)=z^{-k} conjugate(w)+t. Coordinate rotation has entries in F and does not change t in/out of K², K=Q(a). For any actual ordered affine word W, write translation
    B_W t=P(z)t+Q(z) conjugate(t)
with integer Laurent polynomials P,Q obtained from composition, including inverses. Its linear part is z^p or z^p conjugation. Treat formal Laurent polynomials before evaluating at actual z.

NEW THEOREM: if t not in K², no orientation-reversing affine word in the relative group can have a fixed point. Consequently every actual pure full length cycle has preserving word. Moreover, for a preserving word with identity linear part and a fixed point, the signed exponent sum of g3 is divisible by 24. This is not a claim that every remaining preserving word is impossible, or that t outside K² necessarily holds.

Proof. J1 gives a nonzero row over K with dot t=-h. If any nonzero row over K annihilates t, the two rows are independent and solve t in K². Thus any K-matrix annihilating t is identically zero under the stated hypothesis.

For an orientation-reversing W with linear part H=z^p conjugation, a fixed point implies (I+H)B_W t=0 (affine reflection glide component zero). By the preceding argument the coefficient matrix (I+H)B_W is zero. Its complex-linear coefficient is
    P(z)+z^p Q(z^-1)=0
(the antilinear coefficient is its conjugate times z^p). Clearing Laurent denominators, f divides this integer polynomial over Q and hence over Z (f monic integer, polynomial long division). As f(1)=24,
    P(1)+Q(1) == 0 mod 24.
On the other hand, specializing formal word composition at z=1 makes g2=id, g3(w)=conjugate(w)+t. Horizontal displacement of each g3 is +Re t, of its inverse -Re t; g2 and inverse contribute zero. Therefore P(1)+Q(1) is exactly the signed exponent sum of g3. For a reversing word it is ODD, contradiction. This argument is valid for any actual word with a fixed point, not only a full segment return. It gives new affine information beyond the zero enlarged closure contribution previously obtained for reversing words. D12 then excludes reversing pure full cycles.

For a preserving W with identity linear part and a fixed point, B_W t=0, so B_W=0 by t outside K². Thus P(z)=Q(z)=0 individually. Each after clearing denominators divisible by f, giving P(1),Q(1) multiples of 24 and P(-1),Q(-1) multiples of 8 (f(-1)=-8). In particular signed g3 exponent sum divisible24. This imposes exact congruences on actual words without bounding their length. These follow from one translation row matrix, not a separate independent closure row; D15/C23b duality correction respected. The same reversing-word argument generalizes whenever z has a monic integer minimal polynomial with f(1) even and M expressed by D1 as R-power times a triangle-side reflection; with suitable denominator care other integral polynomial cases may work. No claim for t in K², or for arbitrary finite even group with no D1 mirror relation.

## C28. Complete exclusion of the half-turn branch (strengthens C25)

**Theorem. There is no mixed-sign common three-piece dissection with R=-I, for ANY mirror direction or affine translations.** This closes the entire order-two rotation branch, not just the specific slope or a degree bound. It uses C24-C25 and the exact O/N alternatives, not the special modular tests of C26. In particular C26 can be omitted from the shortest proof.

Continue C25's notation. We know m outside F, [F(m):F]=2, r,s>0. There are two exhaustive cases by C24.

### C28.1. No T-S length component: diagonal orientation impossible

If no T-S length component, the square is at 45 degrees to the mirror axes (alignment was excluded in C25), so r=s and 2rs=L=h(1+m²). By a common rotation/relabeling of T and, if needed, reflection of coordinates, select the closest triangle side as horizontal base. The three unoriented side directions are spaced by 60 degrees, so 0<=m<=1/h. The endpoints are in F and excluded; hence 0<m<1/h. Changing coordinates uses matrices over F, so the new finite mirror slope is a fractional linear transformation of the old over F; degree two is unchanged. Equivalently reapply C25 after normalization.

The + sorted triangle coordinates are 0,1+h m,2, and the - sorted coordinates are -2m,0,h-m. Their gaps give the following N alternatives:
- On + axis, the first endpoint ratio L/[2(1+h m)]<1, since h<2 and m²<h m. Thus an N equation is either the second endpoint or the middle:
    P_1(X) = h X² + 2n h X + h-2n =0,
    P_2(X) = (h+3n) X² + h-n =0,
  evaluated at X=m, n positive integer.
- On - axis the second endpoint ratio L/(3-m²)<1: since m²<1/3, it is less than (4h/3)/(8/3)=h/2<1. Thus N is either first endpoint or middle:
    Q_1(X) = (h-2l) X² - 2l h X + h =0,
    Q_2(X) = (h+2l) X² - 2l h X + h =0,
  at X=m, l positive integer.

Because m has degree two over F, ANY two nonzero polynomials of degree<=2 over F vanishing at m must be proportional over F (both scalar multiples of its minimal polynomial).

Both axes cannot have O: since r=s, the same magnitude would be a rational multiple of a U-form and a V-form, forcing m in F by C25's disjoint roots. If both axes N, P_2 cannot be proportional to either Q_i (zero versus nonzero linear coefficient). P_1 proportional to Q_i would require scalar lambda=-n/l by comparing linear coefficients; comparing constants h-2n=lambda h is impossible since lambda rational and n nonzero. Thus both N impossible.

It remains one N and one O. For the O axis, r=s=k E(1,m) for some nonzero rational k and projected edge form E in that axis. From 2r²=L, the O equation is
    h(1+X²)-2k² E(1,X)²=0.
Its possible coefficient triples (X²,X,constant) are:
    U_1: (h,0,h-8k²);
    U_2,U_3: (h-6k²,+/-4k² h,h-2k²);
    V_1: (h-8k²,0,h);
    V_2,V_3: (h-2k²,+/-4k² h,h-6k²).
All are nonzero polynomials. (Sign of linear coefficient is immaterial in the comparisons.)

If + is N, - O:
- P_1 and V_1 cannot be proportional by linear coefficient. For V_2 or V_3 the proportionality scalar would be rational and nonzero (compare linear terms), yet the leading terms h=lambda(h-2k²) are incompatible by comparing rational and h coefficients.
- P_2 and V_2/V_3 cannot be proportional by linear coefficient. With V_1, proportionality would give lambda=(h-n)/h from constants. Then leading terms require
    h+3n=(1-n/h)(h-8k²)=h-n-8k²+(8k² n/3)h.
  The h coefficients contradict k,n nonzero.

If - is N, + O:
- Q_i and U_1 cannot be proportional by linear coefficient.
- With U_2/U_3 the linear coefficients force rational nonzero lambda, but constants h=lambda(h-2k²) contradict comparing coefficients.
This exhausts all alternatives and proves no-T-S impossible. This part needs only F-quadratic degree and actual projection ratios, not any special arithmetic of Q(a).

### C28.2. T-S component: the Q(a) branch impossible

Now a T-S component exists, so C13 gives a in K, and by C25 [K:F]=2 hence K=F(a)=Q(a). Choose as the triangle base the edge whose tangent or normal was transported to the square in C24(i). There is always such an edge, since every T terminal belongs to a triangle side. Its length is 2. The square has one unit direction obtained by I,-I,M,-M from that edge's unit tangent or normal (quarter-turn only interchanges projection magnitudes). Therefore in the new T coordinates, with m the new mirror slope,
    r=a,  s=a |m|.
This follows because the two e-axis projections of the base edge vector (2,0) have magnitudes 2,2|m|, and M changes only one projection sign. We may arrange 0<m<=1: reflect coordinates if needed; if |m|>1 interchange the two preserving owners as the identity reference, applying the inverse of the old half-turn to the whole S placement. This changes the relative mirror matrix M to -M, interchanges its eigenaxes, does not change the material incidence or square side lines, and replaces slope magnitude by its reciprocal. If horizontal/vertical or m=1, K=F and contradiction by C13. So in fact 0<m<1, m outside F. Coordinate changes preserve K=Q(a) (or reapply the field result). We keep r=a,s=a m, and 2rs=2h m.

Elementary field fact: any square root of a positive rational number in K belongs to F. Indeed write x=u+a v with u,v in F. If x² is positive rational, all field embeddings of x are real. The complex embedding a->i a sends x to sigma(u)+i a sigma(v), with sigma the nontrivial real embedding of F. It is nonreal if v!=0. Thus v=0. This uses X^4-3 irreducible and the actual real subfield decomposition, not an assumption that every algebraic element of K is totally real.

Rule out N on + axis. Its three projected differences have magnitudes 2,1+h m,|1-h m|, all nonzero. If N with a product including 2:
    2h m = 2n(1+h m) is impossible for n>=1;
    2h m = 2n|1-h m| implies h m rational (solve the two signs; a zero coefficient case is inconsistent), so m in F, impossible.
The remaining product is |1-3m²|. Then 2h m=n|1-3m²|. Set x=h m>0; this says 2x=n|1-x²|, so x solves x² +/- (2/n)x -1=0, giving x= (+/-1 + sqrt(1+n²))/n (choose the positive root). Hence sqrt(1+n²) is in K, so in F by the field fact, forcing x,m in F. Contradiction. Therefore + has O.

Rule out N on - axis. Because m<1<h, the three gaps/differences have magnitudes 2m,h-m,h+m. If 2h m=n*2m(h+m), impossible n>=1. If 2h m=n*2m(h-m), m=h(1-1/n) in F, impossible. Finally if 2h m=n(3-m²), then n=2h m/(3-m²)<=h<2 since m<=1. Thus n=1, (m+h)²=6, so m+h in F by the same field fact, impossible. Therefore - has O as well.

Both O are impossible. If they select the same projection magnitude (r or s), it would be a rational multiple of a U-form and a V-form, forcing m in F by C25. There are just two distinct selections:
- + selects r=a; - selects s=a m. On + the form 2 would force a rational, so a rational multiple of +/-1+h m gives h m=c a+e with c nonzero rational, e=+/-1. On - the form 2m would force a rational, so a m=d(h+delta m) for d nonzero rational and delta=+/-1. Multiply by h and substitute h m:
      c h+e a = d(3+delta(c a+e)).
  Comparing the h coefficient in basis 1,a,h,a³ gives c=0, contradiction.
- + selects s=a m; - selects r=a. The - possibilities a=d(2m) or a=d(h+delta m) give m=c a+e h with c nonzero rational and e in {0,+/-1}. Hence a m=c h+e a³. But every + form evaluated at m belongs to Q+Q a³: 2 or +/-1+h m=+/-1+3e+c a³. The + O condition s in Q+Q a³ contradicts c!=0.

This exhausts T-S as well. QED.

### C28.3. Consequences and shortest dependency route

R=-I entire mixed branch now closed on paper: C24 independent normal deformation -> C25 projection O/N and quadratic degree -> C28.1 no-T-S via quadratic proportionality -> C28.2 T-S via K=Q(a), rational square-root fact and basis comparison. This works with arbitrary affine translations, all allowed flats/bends, no assumption on actual translation field or word length. C26 special congruence-family proof and integration slope-a proof become unnecessary in this shortest half-turn exclusion path; keep them as independent alternative checks. C28 does not use C18-C22 (R=I) or a proof of universal A4 applicability. It does not extend to other finite even rotations: the two invariant coordinate axes are special to R=-I. C28 is new paper proof pending independent F audit, not a kernel result.


## Status and remaining obligations

New main theorem C28: entire mixed half-turn R=-I branch excluded on paper, independent of bends/flats/translations. C25's reduction to quadratic mirror slope is an intermediate lemma, not the final residual. C24 removes need to prove universal square anchoring in the half-turn group by using two independent opposite-pair deformations even if -I present and each opposite pair split between row components. C25 excludes axis-aligned projections, reduces the only surviving orientation cases to exact quadratic equations, and distinguishes K=Q(a) when T-S from other quadratic fields (diagonal square, no T-S). C26 independently checks the integration's explicit slope-a proof and extends to an infinite rational-multiple congruence family using two prime residues; both-O impossible for every rational multiple of a. C27 eliminates ALL reversing fixed-point affine words in the t_half=a survivor when affine translation outside K² and gives exact preserving-cycle congruences. These are proof-level eliminations of stated families, not candidate enumeration or full theorem. Rotations of finite even order >2 (C24 also applies when no quarter-turn) and general infinite-order allowed coefficient fields remain. There is no remaining half-turn field case under C28, subject to independent audit. For t_half=a with translation in K², no full exclusion yet; even outside K² preserving identity words remain. Fourth-round R=I paper theorem C18-C22 remains subject to F independent audit; no specific counterexample found or further full audit claimed here. E's successful dedicated CI as recorded in synthesis does not kernel-check these C proofs. No new Lean build, source import, public submission or changes to other role branches/plan/CI. No historical novelty claim.
