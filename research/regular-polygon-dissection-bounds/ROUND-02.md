# Round 02 — Equality obstructions, cyclotomic DFA, and the ordered side-kernel rank

Independent paper research, 2026-12-11 JST. Continue the independent regular-polygon bounds branch, preserving its Round 01 and all other research/formalization branches.

Fixed input: [ROUND-01.md](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md), blob 85bd240ee4f5c56719d464688692c0a9168596c6 (R1 below). Retain its arbitrary-k finite physical graph, selected straight carriers, finite exterior-only returns, owner-cylinder surface including uncut annuli, and local ledger. Retain the fixed [Dudeney direct shortening rounds](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening) (DR1–DR4) and, for the one-annulus uniform-sign argument, [COMPRESSED-PROOF.md §7.5](https://github.com/tara-sooo/math/blob/6fb9fd39fa5b4b1c6ee1a0bc3e0b80bfd7c8121f/research/dudeney-curved/enumeration-free-independent/COMPRESSED-PROOF.md) (CP). No use of unproved general Jordan-to-polygonal equivalence.

## 0. Results, scope and unresolved questions

All new unconditional lower bounds concern equal-area regular polygons dissected into closed Jordan disks by arbitrary Euclidean isometries, including reflections, with exact covers and disjoint interiors. Positive-area boundaries, infinite internal orbit components, owners without exterior arcs, and arbitrary nonrectifiable seams remain allowed. The new paper deductions use R1's geometric interface, not finite material reflex-corner counts. No large matching enumeration is a proof premise.

**New lower bounds:**

- For every n>=5 with n odd or divisible by 4,
      d(4,n) >= 2+ceil(n/4).                         (SQ+)
  Together with R1 SQUARE this gives 1+ceil(n/4) for n=2 mod4 and the improved bound otherwise. The n=1 mod4 and n divisible by 4 families are new improvements in this research except where already covered by a small previous result. In particular d(4,5)>=4 and d(4,12)>=5.
- d(5,6)>=4, by a short resource and endpoint argument.
- For n>=5, n=1 mod4 and 3 not dividing n, and for n>=7, n=3 mod4, 
      d(3,n) >= 2+ceil(n/4).                         (TRI+)
  The first is a generalization of R1's pentagon proof; the new part of the second is the odd multiple-of-three family (n=15,27,...). R1 already gives the second for n coprime to 3. Retain the R1 improvement for n divisible by 4 and 3 not dividing n.
- For distinct m,n let A=m+n-2G(m,n), G=max(gcd(m,n),gcd(m,2)+gcd(n,2)). If A=0 or 3 modulo 4 then
      d(m,n) >= 2+ceil(A/4).                         (GEN+)
  This is an extra piece over R1 GEN, with no condition on the actual exterior return signs.

**Three-piece classification progress:** using R1 and the inherited Dudeney paper result, the only remaining candidate pairs are (3,6) and (4,6), up to exchanging the polygons. These are NOT asserted feasible. The two hexagon problems are not closed in this round. The candidate reduction is conditional on the correctness of the inherited paper interface/results; the new proofs of (4,5),(5,6) do not use the Dudeney terminal proof.

**General obstructions:**
- Minimal aligned direction coefficient field K=Q(zeta_l)^+, l=lcm(4,m,n); a disk-only field obstruction works whenever the side ratio is outside K, even if its square is totally positive. In particular triangle/hexagon (sqrt(6)) and square/dodecagon are covered by this stronger criterion when all complements are disks.
- HD extends the field-separation argument to any number of disk, annulus and Mobius complements, provided the actual linear coefficients lie in a separating field. Higher-rank complements may be allowed if their actual affine holonomies have common fixed points. A relative-generator bound controls the additional matrices not supplied by exterior words. A full-rank signed exponent lattice gives a usable cyclotomic field criterion. An unaligned whole-side (or field-rational subdivision) variant uses a signature-(1,2) scale form; no bilinear collinearity assumption is hidden in that variant.
- The ordered side-kernel skew rank and the HKR cross rank can be computed exactly by even artificial endpoint cycles and signed basepoint counts. This is a new finite combinatorial rank theorem, not a new geometric enumeration.
- A defect-sensitive refinement of PIECE/HKR holds for arbitrary k and includes a real dimension version with reflecting returns.

**Four-piece octagon:** still 4<=d(4,8)<=5, using R1 and its catalogued upper witness. New topology: total complementary free rank is at most 2, with explicit W=0 and W=8 constraints. The W=0 all-uniform-orientation-motion regime is excluded, as is a larger one-annulus, one-cap-reflection subgroup regime. The remaining W profiles have explicit rank/field tests, but a universal 4-piece exclusion and an exact 4-piece construction are both UNPROVED. Square/dodecagon now also has a one-piece interval 5<=d(4,12)<=6 using R1's construction upper.

No new exact nontrivial minimum or new construction is claimed. Upper values and OEIS data below are inherited from R1's pinned source ledger, not a fresh public status search. No new independent referee audit, Lean kernel verification, or claim of literature priority. The central new proofs are written out rather than delegated to exploratory calculations.

## 1. Ledger and actual endpoint lemmas

Use R1 ANGLE/EULER/RES/Klocal. For k>=2 put R=2(k-1), use t,v for the two regular polygons' tip counts in a complement P, p,q for its integer resources, w for its refined exterior flats (open roots plus added exterior cuts). Then

    delta=q-p=2t/m-2v/n in Z,
    2 chi(P)=t+v+w-p-q,
    sum p=sum q=R,
    2 sum chi(P)=m+n+W-2R,    W=sum w=B+K.             (1)

All complements are compact connected surfaces with nonempty boundary. Every complementary boundary circuit contains at least one refined exterior vertex (a cap gap between band attachments). A tip-free complement has chi<=0 by Klocal and hence w<=p+q. Since p=q in a tip-free complement, its w is even, and the cap-gap property implies

    w>=2 for every tip-free complement.              (TF)

In particular if all exterior vertices have been allocated to stated components, there are no additional components with hidden interior orbits. This does NOT assert that all owners touch the exterior or that internal orbits are finite. A tip-bearing component has chi<=1; chi=1 implies disk. A chi=0 component is an annulus or Mobius band. The actual endpoint equivalence classes are the boundary circuits of N; a disk complement has exactly one such class and all its exterior vertices belong to it. A component with more than one boundary circuit need not be one endpoint class.

A return pair has equal positive lengths. Its endpoint bit is its actual mapping of the two endpoints, with no orientation restriction unless stated. We will use three elementary consequences of the degree-two endpoint flag graph.

**Single-cap vertex lemma (SCV).** If an endpoint class meets both caps and has precisely one physical vertex on one cap, both intervals incident at that vertex cross to the other cap. Indeed if one interval paired within its cap, its partner must have an endpoint in the same class. The only possibility is the other incident interval at that same vertex, with their common vertex mapped to itself. This closes a singleton endpoint circuit, contrary to its meeting both caps. In particular SCV applies to a mixed disk complement with precisely one vertex on one cap.

**Pure class lemma.** If a class has no vertex on the opposite cap, none of the intervals incident at its vertices can cross. The same statement holds for a complementary component with no vertices on the opposite cap, because a paired endpoint remains in the same endpoint class and thus the same component.

**Two-flat lemma (TFL).** A tip-free component with exactly two flats has either no crossing incident at either flat, or one flat on each cap in the same endpoint class and both incident intervals at each flat cross. In the second case the two adjacent intervals form a length-matched block on each cap. Proof: if there is any cross at a flat, its partner endpoint lies in its class, so the two vertices are on opposite caps in the same class. Apply SCV to each. If no such cross exists, the first alternative holds. This proof is independent of whether the component is an annulus, Mobius band, or higher rank. In the situations below it has chi=0. We never identify its two endpoint classes merely because its complement is connected.

When there is no cross return, N has two connected components, one per cap. A disk complement cannot meet both caps. Conversely if every complement is a disk, X connected forces N connected. We use these facts repeatedly, also when just one refined vertex of a disk lies on one cap.

For a square against a regular n-gon with n>=5, retain R1's diameter inequality and arc bound

    4+s_S <= 2 J_S,   J_S>=2,                        (SQARC)

where J_S is the number of distinct physical square boundary roots and s_S the split square tips. In particular J_S=2 means both roots are open-side roots on opposite sides, and no square tip is split. Each open root contributes one refined flat; split tips are already counted among the four tips, not among w.

Normalize the shorter full side to length 1, longer length L>1. A whole long side can pair only to another whole long side (a proper interval has smaller length). Thus the number of full long-side intervals is even. In square cases, if there is any long-side split, there are at least two such splits on different full sides; with k=3 there must be some split, since the four whole square sides would require four distinct owners (no owner can contain opposite square corners). This gives W_S>=2 for k=3. W_S counts all refined flats on square sides, not merely actual roots.

Each mixed endpoint class uses at least two cross endpoint flags (its circuit changes cap at least twice); each cross interval pair supplies exactly two such flags. Thus

    #mixed disk complements <= #cross pairs.          (CROSS)

SCV gives stronger constraints when that mixed disk has one vertex in a cap. All these statements concern actual endpoint pairings, not just the unsigned side incidence matrix.

## 2. General DFA improvements

### 2.1 Exact aligned direction field

Write A_j=(j/4)cot(pi/j) for the area of a regular j-gon with unit side. Normalize one side to 1; the other side scale b>0 satisfies b^2=A_m/A_n (or its reciprocal depending on normalization).

Let l=lcm(4,m,n) and K_l=Q(zeta_l+zeta_l^(-1)), the real subfield. This contains both reference polygons' horizontal-first-side vertex coordinates, all relevant direction sines and cosines, and 1. In particular sin(2pi h/l)=cos(2pi(l/4-h)/l). Suppose N connected. Postcompose the second placement by the inverse of an actual cross return, so that its linear map is identity. The side directions of both caps are now rational-angle directions in K_l, since the cross matches two straight side segments and the other side directions differ by multiples of 2pi/m or 2pi/n (signs may reverse under reflection). All return linear maps, preserving or reversing, are in K_l: an orthogonal matrix is determined by the image of one known unit direction and its determinant. All loop transports in N therefore have matrices in K_l. In the two-vertex owner graph, the cross path is a reference T-to-S transport with identity matrix; owner-edge matrices are their corresponding relative loop matrices in this gauge.

R1 DFA actually requires only b outside the real field of the aligned fixed linear matrices and directions. If every complement is a disk, the N loops generate the owner free group F, so K_l suffices. The endpoint equations, directed side collinearity and fixed polygon tips are linear over K_l with right hand side b0+b b1. An actual solution and b notin K_l supply a solution with only b0. DR2 HD gives signed area equality for that formal solution (disk words trivial), contrary to one nonzero reference area and the other collapsed polygon. Hence

    all complements disks and b notin K_l are impossible.  (DFA_min)

This is stronger than requiring a negative conjugate of b^2. For m=3,n=6 the ratio squared is 6 or 1/6, K_12=Q(sqrt(3)); sqrt(6) not in it. For example if (x+y sqrt(3))^2=6 with x,y rational then xy=0 and neither 6 nor 2 is a rational square. For m=4,n=12, K_12=Q(sqrt(3)), the long square side for a unit dodecagon has b^2=3(2+sqrt(3)). Since b=(3+sqrt(3))/sqrt(2), b notin K_12. The same test holds for reciprocal scales.

The real embedding induced by zeta_l->zeta_l^r, gcd(r,l)=1, sends the ratio A_n/A_m to

    (n/m) cot(pi r/n)/cot(pi r/m).                     (SIG)

Indeed the cotangent expression i(zeta_j+1)/(zeta_j-1) is transformed with a common factor sigma(i)/i that cancels in the ratio. If the two residues modulo n,m are in opposite halves, this conjugate is negative. In particular if gcd(m,n)<=2, choose r=1 mod m, r=-1 mod n by CRT (compatible for gcd 1 or2), taking it odd so coprime to l. Thus a negative conjugate exists for all such pairs. For triangle and odd n divisible by 3, n>=9, take r=n-2 (coprime to 4n and congruent to 1 modulo 3, upper half modulo n). For square and n=4j, j even, take r=n/2+1 (1 mod4, coprime to n, upper half). For n=4j with odd j>=5 choose x=j-2 if j=1 mod4, x=j+4 if j=3 mod4. In both cases x positive, x<2j, x=3 mod4 and gcd(x,4j)=1; take r=n-x. Thus all square n>=5 used in our odd/divisible-four improvements have b notin K_l, including n=12 by the separate square-class argument above. A full characterization of squares A_n/A_m in K_l is not obtained. SIG is an explicit necessary sign test, not a sufficient square test.

### 2.2 HD with non-disk complements and affine fixed-point constraints

Here is an extension valid for arbitrary k, not just a conjectured rank-one phenomenon.

Suppose a formal endpoint assignment respects all return words with fixed orthogonal linear parts, variable translations, and matched endpoint values. Lift every owner isometry g(x)=A x+t, delta=det A, to

    ghat(x,z)=(g(x),delta z+[t,A x]+c_g),

where [.,.] is determinant. Choose arbitrary lift constants for generators and inverse lifts on reverse edges. DR2 HD gives the total directed double cap area as the sum of the signed height displacements of endpoint circuit words. The signs are the local orientations of N's boundary circuits (orientation character equals the determinant character on X). This cancellation uses the actual paired endpoint equations: determinant on a partner interval differs by the signed difference of the endpoint height terms. It does not require formal interior vertex assignments.

Every boundary circuit word is orientation-preserving along the boundary of its complement. It fixes its formal endpoint. Its height displacement D_w is independent of which fixed point is used: an orientation-preserving plane isometry with a fixed point is either a nonidentity rotation with unique fixed point, or identity with constant lift displacement. If w is conjugated by u, the displacement at the conjugated fixed point is det(u) times D_w; inverse reverses D_w. These statements follow by applying the affine height map to the fiber above the fixed point.

- For a disk the word is trivial, displacement zero.
- For an annulus the two based boundary words are conjugate inverses, with the orientation sign from the connecting path. If boundary directions are chosen according to N, the sign of inversion and the determinant of that path combine to give opposite signed displacements. This is simply the two boundary orientations of an annulus with the local orientation system. Hence the two contributions sum to zero, even if their fixed points differ.
- For a Mobius band the boundary is the square of an orientation-reversing core word, up to conjugacy/inversion. Its affine square has a fixed point from the endpoint equation. An orientation-reversing Euclidean isometry whose square has a fixed point is a reflection (not a nontrivial glide reflection). Its square is identity and the lifted square has zero displacement, as can be evaluated at a fixed point of the reflection where the height map is z->-z+d.
- More generally suppose all the based affine holonomies of a given complement fix a common point x. Restrict the lifts to the fiber over x, obtaining z->det(w) z+d_w. In a standard surface presentation, the product of boundary words with the oriented basing signs is the inverse of a product of handle commutators (orientable case) or reversing-generator squares (nonorientable case). On this fiber all orientation-preserving transformations are translations in z, so the commutators contribute zero; all squares of reversing transformations also contribute zero. Thus the sum of signed boundary height displacements is zero. One can equivalently use the twisted additive cocycle d_w on the local orientation system and the boundary of the relative fundamental class. The determinant conjugation sign is exactly the required sign for basing a boundary. A boundary displacement computed at the actual endpoint equals the displacement at the common fixed point transported to that boundary chart, by the preceding fixed-point independence.

For the last alternative, if the ACTUAL complement holonomy has a common fixed point, it can be preserved in the formal linear system by adding an unknown point per such complement and the fixed-point equations for a finite generating set of its fundamental group. For fixed linear matrices, evaluating a word is linear in the owner translations, so these are linear equations in translations and point coordinates. They do not require a finite synchronized subdivision.

We obtain:

**DFA_ext.** Suppose the caps are aligned as in §2.1 and all fixed linear parts of actual owner isometries and cap directions lie in a real field K, with b notin K. Suppose each complementary component either has nonnegative Euler characteristic or its based actual affine holonomies have a common fixed point. Then the dissection is impossible.

Proof: the finite linear system including the fixed-point conditions has actual solution with b0+b b1; field separation produces b0-only solution. The preceding height argument gives signed area equality in that solution, contradiction. This handles any number of annuli or Mobius bands without an assumption that their core images are trivial. A higher-rank complement with no common fixed point is not covered; its boundary displacements need not vanish for arbitrary formal assignments. The criterion concerns the actual fixed linear matrices, not just the visibly rational exterior matrices.

### 2.3 Relative-generator budget and full exponent lattices

Let d_N=1 or2 be the number of connected components of N. Set

    beta_tot = sum_P (1-chi(P)).

Each complement admits 1-chi(P) properly embedded disjoint arcs cutting it to a disk: equivalently its usual relative handle decomposition from its boundary consists of that many 1-handles and one 2-cell when read as arcs attached to the boundary. This elementary surface fact holds for nonorientable surfaces as well. Adjoin these arcs to N. The result is connected because the remaining disks cannot connect components. Taking d_N-1 of the arcs to connect the components, van Kampen (or the edge-path presentation after attaching the disk faces) shows that pi_1 X, and hence its surjective image in the owner free group F of rank k-1, is generated by the images of the N component loops, suitably based, and at most

    h_new=beta_tot-(d_N-1)                             (GENRANK)

additional loops. In the connected N case, after cross alignment all owner matrices thus belong to K_l with the entries of at most beta_tot additional actual orthogonal matrices adjoined. This explicitly evaluates how many matrices can escape the visible rational-angle field. It does not force those matrices to be algebraic.

For example in the hypotheses of DFA_ext, if the half-angle parameters of those additional matrices are algebraically independent over K_l, the generated coefficient field is purely transcendental over K_l (a circle matrix is rational in tan(theta/2), with a known determinant sign; constant exceptional angles require no parameter). No new algebraic b can enter that field. Thus generic free angles cannot defeat DFA_ext for b notin K_l. This is a conditional observation, not a claim that actual dissection angles are generic.

A finite, often easier criterion uses integer word exponents. For all relative signs preserving, use F^ab=Z^(k-1) and the sublattice generated by the exponent vectors of exterior loops in the connected N. If it has full rank and finite index I, every relative generator's rotation has I-th power in the l-th roots of unity, so its rotation is an (I*l)-th root. All matrices are in the real cyclotomic field K_(I*l), since l is divisible by 4.

For mixed relative signs, choose a free basis with one reversing generator R0, and all the remaining k-2 generators preserving (multiply other reversing free generators by R0^-1, a Nielsen change). At the linear level R0 is a reflection, R0^2=1 and it conjugates every rotation to its inverse. Each even word has linear image product of the k-2 generator rotations raised to signed exponent vector nu(w) in Z^(k-2), where occurrences following an odd number of R0 factors change sign. Each odd word has this form times the reflection R0. If the nu-vectors of the even exterior subgroup words span a full-rank lattice of index I, the preserving matrices have (I*l)-th-root rotations. If in addition there is an odd exterior loop word, its rational-angle linear map determines R0 in the same K_(I*l). (If the exterior subgroup has no odd loop word, the reflection axis may remain free; do not infer a pinned coefficient field.) These statements use actual word exponents, not just a rank of a length matrix.

Combine with DFA_ext: full exponent rank (plus a visible odd word in the mixed case) excludes all such diagrams with b^2 having a negative real conjugate and nonnegative complement Euler characteristics, or the stated fixed-point alternative. The extension field is totally real, so a negative conjugate prevents b from entering it. For a merely nonsquare b^2 in K_l the index field must be tested; we cannot silently retain the minimal K_l when roots have been extracted.

### 2.4 An unaligned whole-side obstruction

A useful variant removes the need for a cross alignment in a different situation. Suppose in a frame where the first reference polygon directions are in a real field K, after gauging one owner matrix to identity, all owner linear matrices lie in K. Suppose the second cap orientation relative to this frame is arbitrary; its unit reference vertices lie in K. Assume every refined vertex of that cap is either a tip or lies at a fixed K-valued fraction along its full side (in particular all full sides can be whole). Keep the complement hypotheses of DFA_ext.

Use three real scale variables (t,x,y): first cap scale t in fixed directions, second cap complex similarity x+iy applied to its reference polygon. The refined second-cap vertex coordinates are linear in x,y and its origin, using the fixed field-valued subdivision fractions. First-cap signed interval lengths and collinearity are linear in its known directions. All formal return and optional fixed-point conditions are linear homogeneous over K, with origins included as variables. The attainable scale triples form a K-linear subspace of K^3, whose real extension contains the actual triple (1,x0,y0). HD forces on it

    A_m t^2-A_n(x^2+y^2)=0.

This real form has signature (1,2); a totally isotropic real subspace has dimension at most one (projection onto t is injective). Thus the scale subspace is a line defined over K. Normalizing its nonzero t to 1 gives x0,y0 in K, and b^2=x0^2+y0^2. A negative real conjugate of b^2 excludes this when K is totally real algebraic.

The field-fraction hypothesis is essential in this argument as stated: with both the subdivision fractions and the orientation unknown, collinearity becomes bilinear. Allowing arbitrary complex step variables would introduce within-side area terms; we do NOT drop them. This theorem is directly applicable to W=0 below, and is not a blanket no-cross DFA for all subdivisions.

## 3. General GEN equality improvement

For any integer p>=3 put A_p=(p/4)cot(pi/p). It is strictly increasing. No two different regular polygons have equal-area side-length ratio exactly 2: indeed A_(2p-1)<4 A_p<A_(2p). The right inequality is A_(2p)/A_p=2(1+sec(pi/p))>4. For p>=6, cot x>(1-x^2/2)/x at x=pi/p by the elementary sine/cosine bounds, while cot x<1/x. Thus

    4 A_p > p^2/pi-pi/2 > (2p-1)^2/(4pi) > A_(2p-1),

since 4p-1>2pi^2. For p=4 use A_7<49/(4pi)<4; for p=5 use cot(pi/5)^2=1+2sqrt(5)/5>16/9, so 4 A_5>20/3>A_9 (A_9<81/(4pi)); for p=3 the same exact pentagon identity gives A_5^2=(25+10sqrt(5))/16<3=(4 A_3)^2. This proves the assertion.

Let A=m+n-2G as above, with m!=n. If the GEN lower equality k=1+ceil(A/4) holds, set slack d=4ceil(A/4)-A. GLOBAL gives W<=d. If A=0 mod4 then d=0, W=0. If A=3 mod4 then d=1, W=1 by parity. In either case sum chi=G, so all G tip groups are disks. TF excludes a tip-free complement because W<=1. Hence all complements are disks, N must be connected. But no cross is possible with W=0, since all full sides have different lengths between caps. With W=1 only one side is split into two; a cross would require the long split side to pair its two pieces to two full short sides (after one cross no other possible partner for the remainder except another short side). That would force ratio 2, already excluded. Thus no cross, contradiction.

This proves GEN+ for both residues, with no orientation hypothesis. It also gives a general no-cross equality principle: any proposed arithmetic lower equality with at most one refined flat and maximal sum chi cannot be attained.

## 4. A110312: improved bound for ALL odd n>=5

This is a common proof for n=1 mod4; R1 already handles n=3 mod4. It generalizes the remaining square-pentagon three-piece problem without a geometric matching census.

Normalize n-gon side to 1, square side L=sqrt(A_n)>1. Let n=4j+1, j>=1. Assume k=j+2 (R1 SQUARE excludes smaller k), R=2j+2. Put p=n-gon resource and q=square resource. All n tips lie in a single complement Y, and square tip counts are even. Let v be the number of square tips in Y. We have

    q(Y)-p(Y)=2-v/2,
    q(Y)>=ceil(n/2+v/4+w(Y)/2).

In all cases, if every complement is a disk, DFA_min excludes the diagram by §2.1 (gcd(n,4)=1 gives a negative conjugate). If Y has no square tips but exactly one square flat and is a disk, SCV forces both intervals at that flat to cross. We now close the possible non-disk alternatives using only resource and endpoint constraints.

### 4.1 v=4 or 2

If v=4, q(Y)=p(Y)=R, EULER gives 2chi(Y)=1+w(Y), hence w(Y)=1 and Y disk. No resource remains, TF excludes any other component. Impossible (also W=1 no cross).

If v=2, q(Y)=R or R-1. Let Z be the component of the other two square tips.

If q(Y)=R, p(Y)=R-1, Z has (p,q)=(1,0), w(Z)=1, disk. Y has 2chi(Y)=w(Y) so w(Y)=0 or2. If 0, all square resources lie in Y at its two square tips (no open-side flat). J_S>=2 forces two split tips and no open root; SQARC fails. If 2, both disks exhaust all vertices/resources, DFA_min.

If q(Y)=R-1, p(Y)=R-2, then Y is disk with w(Y)=0. Outside it the total resources are (2,1). Z must have (2,1) or (1,0). In the former case w(Z)=1 (chi=0) or3 (disk). If 1, W=1, no cross although Y is a mixed disk; if 3, all disks. Both impossible.

In the latter case Z is disk with w(Z)=1 and the remaining (1,1) resource is in one tip-free component H with w(H)=2 and chi=0, by TF and w<=p+q. There can be no other tip-free component. We have Y containing all n tips and two square tips, Z containing two square tips and one flat, H containing two flats.

SQARC forces at least one open square root here: q(Z)=0, q(H)=1, and Y has no flat. If no open square root exists, all square roots are at the two Y tips; SQARC fails. Hence at least one H flat is square.

If the Z flat lies on the n-gon, the square flats are only those in H. If H has no incident cross, no square proper interval can cross, nor can any full square side (too long). This contradicts Y mixed disk. If H has incident crosses, TFL gives one flat on each cap and two cross intervals adjacent at that flat. The square block is a complete square side of length L, while the n-gon block has total length <=1; impossible.

If the Z flat lies on square, Z has no n-gon vertex. When H has no incident cross, every proper square interval touches H or Z, impossible for a cross. When H has incident crosses, TFL again gives one H flat on each cap. The two square intervals at its flat cannot touch the Z flat (no n-gon vertex in Z). If Z and H flats were on the same side, they would be adjacent. So H is the only flat on its side and its two cross intervals have total length L>1, impossible. This exhausts v=2.

### 4.2 v=0

Now q(Y)=R or R-1, p(Y)=q(Y)-2.

If q(Y)=R, all square resources are in Y which has no square tips, so J_S>=2 implies w(Y)>=2. EULER gives 2chi(Y)=w(Y)-1, hence w(Y)=3 and Y disk. Outside Y the resources are (2,0). The square tips occur either together, with (p,q)=(2,0), w=0, disk, or in two groups of two with (1,0), w=1 each, disks. All resources exhausted; all complements disks, impossible.

If q(Y)=R-1, p(Y)=R-3, then Y disk with w(Y)=1. Outside Y there is square resource 1. Since Y has no square tips, it can contain at most one square root, and the outside resource can supply at most one further root. Thus J_S=2, one root in Y and one outside; SQARC implies both open roots on opposite sides and all square tips unsplit. The unique Y flat is exactly its square root. In particular the two square intervals adjacent to the Y root must cross by SCV.

The resources outside Y are (3,1).
- If all four square tips are together in Z, the only possibilities are (p,q)=(3,1) or (2,0). The first has w(Z)=0 or2; w=0 cannot host the required outside open root; w=2 gives all disks. The second has w(Z)=0, disk, and the remaining (1,1) resource supplies a single H with w=2, chi=0; its square flat is the second root. Z has no n-gon vertex. If H crosses, it has one flat on each cap and its square block is a complete side (the Y root is opposite), impossible L>1. Otherwise H cannot be incident to either Y cross. The other endpoints of the Y crosses are then square tips in Z, which has no n-gon vertex. Contradiction.
- If the square tips split into Z1,Z2 with two each, either one has (p,q)=(2,1) and the other (1,0), or both have (1,0). In the first alternative Z1 (the resource-1 square group) has w=1, chi=0 or w=3, chi=1; the other is disk with w=1. The w=3 alternative gives all disks. For w=1 the unique flat of Z1 is the second square root, opposite Y, and Z1 has no n-gon vertex. The Z2 flat can be on either cap. If on square then Z2 has no n-gon vertex either; the Y crosses cannot meet any other class on the n-gon (nor another Y vertex on square; there is only the one root). If the Z2 flat is on the n-gon, the square side containing Y has no other cut, and both its adjacent cross intervals must meet the unique Z2 n-gon flat at their other endpoint. Their partners are the two intervals adjacent to that flat, total length <=1<L, contradiction.

It remains that both Z1,Z2 have (1,0), w=1 each, both disks, and the residual (1,1) gives H with exactly two flats and chi=0. The second square root belongs to H, on the side opposite the Y root.

If H has incident crosses, TFL gives one H flat on each cap. Its two cross intervals on square must have total length <=1, so the side containing its root must contain an additional flat (L>1). It cannot be Y, whose root is on the opposite side. The extra flat must belong to Z1 or Z2; the nearest such flat is adjacent to H and its class has no n-gon vertex because its sole flat is on square. This contradicts the cross. Thus H has no incident cross.

The two Y cross intervals cannot meet H. Nor can they meet a Z_i flat on square, since a class Z_i with flat on square has no n-gon vertex. Consequently the Y side has no other flat (a nearest one would be adjacent to Y). The Y cross intervals together have full length L. Their partners on the n-gon have one endpoint in Y and the other in a Z_i. Such a partner must be incident to the unique n-gon flat of that Z_i. If both partners meet the same Z_i flat, their combined length is <=1<L. Otherwise both Z1 and Z2 have their flat on the n-gon. Each is a mixed disk with exactly one n-gon vertex, so by SCV both intervals adjacent to each such flat cross. If the two Z flats are adjacent, they lie on the same n-gon side and the two Y partners have combined length <=1<L. If not adjacent, there are four distinct crossing intervals incident to these two n-gon flats. Their other endpoint must be Y (H has no cross; they are not adjacent to each other), but the square has only two intervals incident to Y, contradiction.

This completes all v=0 alternatives.

We have proved d(4,4j+1)>=j+3 for all j>=1. In conjunction with R1 §3.1:

    d(4,n) >= 2+ceil(n/4) for all odd n>=5.

In particular square/pentagon cannot have three pieces in the Jordan model. Notice that the proof depends on the *actual* endpoint classes of the disks and TFL, not on identifying a non-disk component with a single endpoint class. It works for n=5 as well as n arbitrarily large.

## 5. A110312: improved bound for ALL multiples of four n>=8

Write n=4j, j>=2. Assume k=j+1, R=2j (smaller excluded by R1). Normalize the n-gon side to 1, square side L=sqrt(A_n). ANGLE gives t=j i, v=v', i-v' even, with sum i=sum v'=4. Put

    r=(i+v')/2,   sum r=4,   r>=1 for a tip group.
    2 sum chi=4+W,   W in {0,2,4}.

All tip-free groups have even positive w by TF. For a tip group, w parity is t+v'-delta, delta=(i-v')/2.

### 5.1 j even: parity alone forces disks

If j even, w=r mod2. If W=0, all r even, so at most two tip groups; sumchi=2 implies both disks, and no extra exterior vertex. All disks, impossible by DFA_min (or disconnected N since W=0). If W=2, sumchi=3, there must be exactly three tip groups (four would have four odd w). Their r's are 2,1,1. Two small groups consume all W and all tip groups are disks. If W=4, four tip groups, all r=1 and odd w, again all exterior vertices in disks. DFA_min excludes. This extends the R1 octagon parity proof to the entire n divisible by 8 family, not just k=3.

### 5.2 j odd: use the number of cross pairs

Here j>=3, n>=12, L>3 and L is irrational (DFA_min field test in §2.1 in particular implies irrationality). The parity is

    w=(i-v')/2 mod2.

A small group r=1 has exactly three types:
 M=(i,v')=(1,1), mixed tips, even w;
 U=(2,0), only n tips, odd w;
 V=(0,2), only square tips, odd w.

In a no-cross diagram all disk groups are pure in cap, not merely pure in tips. A pure half-tip disk (U or V) requires odd w; a pure full-tip disk uses all that polygon's tips. If W=0, sumchi=2 forces at least two disks. They must both be pure full-tip disks, using all tips; no flats or additional components remain. N cannot be disconnected, contradiction. If W=2 and no cross, at least three disks are required. Three pure half-tip disks would require at least three flats. Thus one is a pure full-tip disk, the other two pure half-tip disks of the other polygon, using all tips and both flats. Again all complements disks and N disconnected, impossible. (If W=4 and no cross, four pure half-tip disks would similarly use all exterior vertices; we will not need to assume no cross in that case.)

For W=2 there is thus a cross. Square full sides are paired in twos, so precisely two square sides are split, one flat each; all n sides are full. Each split square side has at most one crossing interval, since L>2. The number of crosses C is positive and even (square interval count 6), so C=2, one cross on each split side.

If there are three tip groups, all three are disks since sumchi=3. If any tip-free complement exists, it consumes both flats, leaving w=0 in the three tip groups. Their r values are 2,1,1, and the two small groups must be M; the large group then has (i,v')=(2,2), also mixed. Three mixed disks contradict C=2 by CROSS. If there is no tip-free complement, all are disks and DFA_min.

If there are four tip groups, all r=1. U and V types have the same count, and W=2 allows at most one of each. If all four are M, at least three are disks (sumchi=3), contrary to C=2. Otherwise one U and one V each has w=1, both flats on the square, and two M have w=0. The U group, if a disk, would have exactly one square vertex (its flat) and n tips, forcing both adjacent intervals at that flat to cross by SCV. But each split side has only one cross. Thus U is nondisk and the other three groups must all be disks. Both M disks have exactly one square vertex each, their square tip, so they require four distinct square cross intervals: a crossing interval is a proper square subinterval, cannot touch two square tips. This contradicts C=2. Hence W=2 impossible.

For W=4, sumchi=4, all four tip groups are small disks. If no tip-free component exists, DFA_min. Otherwise at least two flats lie outside the four tip groups by TF. Hence there can be at most one U and one V (if two of each, their odd w consume all four).

For clarity bound C<=W_S<=4, where W_S is the number of square refined flats. If W_S=0 no cross. A positive W_S implies at least two split square sides. If W_S<=3, any split side has at most three intervals and L>3 ensures at least one noncross interval on each long side. If W_S=4, the n-gon has no flats, so a long side entirely crossing would have integer length (sum of unit short sides), impossible. Thus on each split square side the number of cross intervals is at most its number of refined flats; summing gives the claim.

If all four groups are M, at most one of them can have positive w, because each w is even and at least two flats lie outside. At least three mixed disks have exactly one square vertex, each its own tip. They require at least six distinct square cross intervals by SCV, since a proper square interval touches at most one square tip. Contradiction.

If one U and one V occur, they each have w=1, both M have w=0, and exactly two flats are tip-free. The two M disks require four distinct cross intervals at their two square tips. Thus C=4 and W_S=4; all n-gon vertices are tips. Every cross interval touches one M tip, its other endpoint is a square flat. The V disk and tip-free component(s) have no n-gon vertices, so these four flat endpoints cannot be in them; nor are there flats in the M groups. The only eligible flat is the single flat of U, which has only two incident intervals. Contradiction.

All W values excluded for odd j as well. The proof used L>3 only for n>=12; the even-j argument is different and handles n=8. The square/dodecagon coefficient-field nonsquare proof of §2.1 is essential for that all-disk case, since negativity is not available there.

Combining §§4–5 with R1 SQUARE proves SQ+. For example n=5,9,12,13,16,17,20 are improved by one over the earlier general square bound; n=8 retains the already proved 4. For n=2 mod4 the stronger formula is not established.

## 6. d(5,6)>=4

Normalize hexagon side to 1; pentagon side L>1. Suppose k=3, R=4. Let p be pentagon resource, q hexagon resource, t pentagon tips, v hexagon tips. By ANGLE all five pentagon tips lie in Y; v is 0,3 or6 in Y, and all hexagon tip groups have v multiple of3. Use DFA_min to exclude all-disk regimes (gcd(5,6)=1). We give the residual proof explicitly.

If v=6 then p=q and p+q>=11-2=9, impossible. If v=3 then q=p+1 and p>=3, so p(Y)=3,q(Y)=4. The other hexagon group has (p,q)=(1,0). EULER makes Y disk with w=1 and the other disk with w=0. All resources exhausted, all disks, impossible (also W=1 no cross).

Let v=0. Then q(Y)=p(Y)+2 and p(Y)>=1. If p(Y)=2,q(Y)=4, all hexagon resources are in Y without hexagon tips, forcing w>=2 by J_hex>=2. EULER gives w(Y)=3 and disk. Remaining (2,0) resources cannot support all six hexagon tips in one group (EULER would give chi>=2); they must be two groups of three, each with (1,0), w=0, disk. All disks.

If p(Y)=1,q(Y)=3, Y is disk with w(Y)=1. Outside Y the resources are (3,1).
- If all six hexagon tips together in Z, RES forces (p,q)=(3,1), w(Z)=0, disk. All pentagon boundary roots would have to lie in Y, which has pentagon resource 1; impossible J_pent>=2.
- If two groups of three and one has (2,1), the other (1,0), the former has w=0 (chi=0) or2 (disk), and the latter w=0 disk. The w=0 alternative again gives no pentagon root outside Y; w=2 all disks.
- Otherwise both groups of three have (1,0), w=0, disks. Residual (1,1) gives one H with w=2, chi=0. Since J_hex>=2 and q outside Y only 1, Y's single flat is a hexagon open root and H also contains a hexagon open root. Since J_pent>=2 and p(Y)=1 and the two hexagon groups have no pentagon vertices, H also contains a pentagon open root. Thus hexagon flats are exactly the Y flat and the H flat; pentagon tips all in Y, one additional pentagon flat in H. SCV at the single hexagon vertex of disk Y forces both its adjacent hexagon intervals to cross. At least one of them touches a hexagon tip (only one other hexagon flat exists), and that tip's disk class has no pentagon vertex. Contradiction.

This is a direct arbitrary-Jordan proof, not a transfer from finite polygonal sectors. It uses the same SCV/TF mechanism as the odd square bound.

## 7. A110000: two infinite equality improvements

Use the R1 triangle normalization side 2. Every piece can contain at most one triangle tip, since every equal-area regular n-gon for n>=4 has diameter <2. Thus every triangle side has an open root, B_T>=3 for every k.

### 7.1 n=1 mod4, 3 not dividing n

Let n=4j+1>=5, 3 not dividing n. Suppose k=j+2, R=2j+2, the lower equality from R1 TRI. The two polygons' complete tip sets are each confined to one group. GLOBAL gives W<=4; B_T>=3 and parity force W=4 and sumchi=2. Thus the two corner groups Y (triangle tips) and Z (n tips) are distinct disks.

Use p triangle resource, q target resource. In Z, delta=-2 and EULER gives p(Z)=(n+w(Z))/2. Its w odd, positive, at most3 from p<=R. All triangle open roots in Z count at most w(Z), and outside Z count at most R-p(Z). Thus

    3<=B_T<=w(Z)+R-p(Z)=(3+w(Z))/2.

Consequently w(Z)=3 and p(Z)=R. All triangle resource lies in Z, so triangle tips in Y are unsplit. Z's three flats must be the three triangle open roots, one on each triangle side. Y has p=0,q=2, and EULER makes its w=1. These consume all W.

If Y's one flat lies on the triangle, every triangle interval touches Y and all n-gon vertices belong to Z, so no cross, contrary to the mixed disk Z. Otherwise Y has its sole n-gon flat, and by SCV both adjacent n-gon intervals cross. They are all the crosses, since every triangle interval touches Y and these are the only n-gon intervals touching Y. Their combined length is <= target side b<2. Their triangle partners belong to two distinct sides (the two intervals of one side sum to 2). Let their lengths be x,y. The remaining two intervals of those sides have lengths 2-x,2-y, while the third side's two intervals sum to2. All four remaining triangle intervals pair among themselves. If the two unused intervals on the crossed sides pair to the two on the third side, then x+y=2, impossible. Otherwise they pair together and the third side self-pairs. Both its outer endpoints are in Y and its middle flat in Z. The latter must map to itself in the pair, producing a singleton class at Z, impossible in its disk containing n tips.

This generalizes the R1 pentagon proof to all n in the indicated residue classes and proves TRI+ there.

### 7.2 n=3 mod4 and 3 divides n, n>=15

Write n=3r=4j+3, n>=15. Suppose k=j+2, R=2j+2, the R1 TRI lower equality. GLOBAL gives W<=4; B_T>=3 and parity force W=4, sumchi=3. ANGLE says t=j' (0..3 triangle tips), v=r i' for integer i', with t-i' divisible by3. A pure nonempty tip group consumes all tips of its polygon, forcing the other polygon's tips to be pure groups (here its whole odd tip set). Thus three tip groups must all be mixed proportional, each with one triangle tip and r n tips. All three are disks. In particular at least three cross pairs are required.

The target side b<2/3: A_n>n sqrt(3)/4>9 sqrt(3)/4 for n>=15, while b^2=sqrt(3)/A_n. The side ratio is irrational by SIG of §2.1. Since B_T>=3 and W=4, there are either six or seven triangle intervals, with each side split into at least two and at most three intervals. A triangle side cannot be entirely crossed because even three target-length-or-shorter intervals sum to less than 2. If six triangle intervals then at most three cross and the number is even, contradiction C>=3. Thus seven triangle intervals, all W on the triangle, n-gon sides full. At most four crosses, and their number is odd, so C=3.

There are four remaining triangle interval occurrences, paired in two pairs. Each of the three triangle full sides has at least one remaining interval. Their side graph thus consists of a path on three side vertices or a loop on one side plus an edge between the other two. If a path, equality of the length row sum at its middle side with the sum at its two leaves would imply 2=(integer)*b after subtracting the cross lengths (all equal to b). Impossible irrationality. Therefore loop+edge. The two edge-connected sides have the same number of crosses, and the total number of crosses is three. The loop side cannot have three crosses (it would have at least five intervals); hence each side has one cross and the loop is on the degree-three side.

We now show that all four triangle flats belong to the three tip disk classes. The two triangle intervals of the ordinary edge pair each touches a triangle tip. The tips lie in distinct classes unless they are the same physical tip. Matching tips to tips is impossible in distinct classes; in the same-tip case it closes a singleton endpoint class, impossible because its disk contains r n tips. Thus their tip endpoints match the other flat endpoints, putting both flats of these two sides in tip classes.

On the third side, if the self-paired intervals are separated by the cross, their outer endpoints are two distinct triangle tips, so cannot match each other; each matches a flat, putting both flats in tip classes. If the two loop intervals are adjacent, their outer endpoints are one tip and one flat. Either the shared flat is mapped to itself, becoming a singleton endpoint class, and the two outer endpoints match; or it is mapped to the outer endpoints, putting all three vertices in the tip class. In the singleton alternative exactly one flat is outside the three tip disk classes. This is impossible by TF, since any additional tip-free complement contains an even positive number of flats, while all tip-bearing complements are disks. Thus in every possible surviving assignment all exterior vertices belong to the three disks. There are no further components. DFA_min excludes (negative conjugate by r_embedding=n-2 as in §2.1).

This proves d(3,n)>=j+3=2+ceil(n/4) for these odd multiples of three. Together with R1's coprime odd bound it gives the stronger formula for every n>=7, n=3 mod4.

The n=1 mod4 multiples of three (e.g. n=9,21,...) and n=2 mod4 remain at their earlier general bounds unless GEN+ or another established bound improves them. No universal d(3,n)>=2+ceil(n/4) is claimed.

## 8. Remaining three-piece hexagon pairs: precise rank restriction and partial obstructions

Using R1's necessary pair list, the inherited Dudeney result, and §§4,6, only (3,6),(4,6) remain. We did not obtain complete exclusion or a construction for either.

A useful common topological restriction follows directly from the ledger. Let g0 be number of tip groups, h number of tip-free complements, o number of tip groups with odd w (equivalently their forced parity). Then TF gives h<=(W-o)/2, and

    beta_tot=g0+h-sum chi(P).

For (3,6), k=3, triangle first, t+v=3r for each tip group, delta=t-r, so w=t mod2. The triangle bound B>=3, GLOBAL and parity give W=3 or5, sumchi=(1+W)/2, g0<=3. The number o is 1 or3. Therefore beta_tot<=g0-(1+o)/2<=2.

For (4,6), k=3, hexagon first, t=3i, v=2j', delta=i-j', w=j' mod2. W=2,4 or6 (W>=2 by parity and the square root bound), sumchi=1+W/2. The number o is 0 or2. If o=0 all square tips are in one group, giving g0<=3; if o=2, g0<=4. Thus beta_tot<=g0-1-o/2<=2. These bounds include non-disk corner components and tip-free complements. GENRANK now permits at most two additional loop matrices, at most one if N disconnected.

Both pairs' all-disk cases are impossible by DFA_min: triangle/hexagon uses the minimal field, square/hexagon a negative conjugate. In either case at least one complement has positive free rank. We also have the following broader conditional exclusions, useful in these hexagon problems and other pairs.

**Single annulus, uniform signs.** Suppose k=3, N connected, all relative owner signs preserve (equivalently uniform signs after a whole-target reflection), all complements disks except one annulus, b^2 has a negative real conjugate, and the exterior unitary character is nontrivial. Then impossible. Here is a proof of the word constraint, generalized from CP §7.5 without the Dudeney endpoint inventory. Let L0 be image of the N loop group in F2, t0 the annulus bridge generator. F2 is generated by L0,t0. Write c0,d0 for the annulus boundary words with N orientations; all other boundary words are trivial. They satisfy d0=t0 c0^(-1) t0^(-1) with appropriate basing because signs uniform and X orientable. If the image of L0 in Z^2 has rank two, the full exponent criterion of §2.3 makes all relative rotations finite cyclotomic; DFA_ext gives contradiction. It cannot have rank zero by generation. In rank one use the integral Heisenberg group with commutator coordinate the determinant of the two exponent vectors (map the two free generators to its two horizontal generators). The images of L0 commute, since their horizontal vectors lie on a line. The sum of coherent boundary words is zero in the abelianization of pi_1 N, so the images of c0 and d0 multiply to identity. Substituting the annulus conjugacy gives det(C0,T0)=0, where C0,T0 are the free exponent vectors; T0 lies outside the L0 line by generation. Hence C0=0. Under uniform orientation the rotation image is abelian, so both annulus boundary linear holonomies are identity. Every other endpoint class has identity (disk). If e=#pairs, disk count=e-4 and endpoint class count c=e-2. R1 CPIECE with nontrivial character yields dim_C H=e-2-c=0. Rational side-scale separation (b irrational by negative conjugate) gives a compatible vector assignment retaining one polygon and collapsing the other; its nonzero area contradicts AQ and H=0. QED. This is NOT a uniform exclusion if the exterior character is trivial. For triangle/hexagon the rank-one part still excludes the nontrivial-character uniform-sign case (b irrational), but full exponent rank may enlarge the coefficient field and needs a separate square-class test.

**Single Mobius, preserving returns.** Suppose k=3, N connected, all exterior returns preserve, exterior unitary character nontrivial, all complements disks except one Mobius band, and b irrational. The endpoint class count is c=e-3 (e-4 disks and one Mobius boundary). Every endpoint linear holonomy is identity because the reversing core's linear square is identity. Thus dim_C H=e-2-c=1. But the two rationally separated side-scale assignments have the 2-by-2 Hermitian matrix [[A0,-iD/2],[iD/2,-B0]], nondegenerate since A0,B0>0; rank two contradicts dimension one. This does not assume original signs uniform (a Mobius band requires reversing loops). It does not apply to reflecting exterior returns or trivial character.

These are concrete exclusions beyond disk-only DFA. They do not cover all mixed annular or rank-two complement cases for the two residual hexagon problems. Do not label the classification complete.

## 9. Four-piece octagon: topology and field-restricted exclusion

Assume d(4,8) has a four-piece witness. Use octagon unit side, square side sqrt(2(1+sqrt(2))), R=6. Let t=2i, v=j, i-j even, sum i=sum j=4. Define r=(i+j)/2 in each tip-bearing group. Then

    sum r=4,   w=r mod2,   delta=q-p=i-r,
    p=(3r+w)/2-chi(P),
    q=(r+w)/2+i-chi(P),
    W in {0,2,4,6,8},  sumchi=W/2,  e=6+W/2.          (OCT)

For each tip-free group, w even positive. If o is number of odd r among g0 tip groups and h the number of tip-free groups, h<=(W-o)/2. Therefore

    beta_tot <= g0-o/2 <= 2.                           (OCTB)

The last inequality follows immediately by the partitions of 4: (4) gives 1; (3,1) gives 1; (2,2) gives 2; (2,1,1) gives 2; (1,1,1,1) gives 2. These are integer tip-group partitions, not geometric matchings. This bounds the total complement free rank even for arbitrary wild interior pieces.

In particular at most one rank-two complement, or two rank-one complements, can occur. Rank-one components are annuli or Mobius bands. A rank-two component has chi=-1 (one of the standard compact surfaces with boundary of that characteristic). Any diagram with all disks is excluded by DFA_min. For connected N, at most two extra relative matrices beyond exterior words occur; for disconnected N at most one. DFA_ext applies if those extra matrices are in a separating field and rank-two complements (if any) have a common affine fixed point.

Some precise W consequences:
- W=8: g0=4, all tip groups disks, each r=1 and odd w. Tip-free components, if any, have chi=0; at least one is necessary by DFA_min, and at most two. If two, each has w=2, all four tip disks w=1. If one, its w is 2 or4; in the first case one tip group has w=3, in the second all have w=1. Thus the rank-two negative Euler case does not occur here. All such diagrams with finite rational-angle original relative rotations/reflection axes are excluded by DFA_ext, because the negative conjugate prevents the scale entering a totally real cyclotomic field after cross alignment. This last statement requires N connected for that alignment, or the actual cap directions also in the field; do not assume a cross merely from W=8.
- W=6: g0=3 or4. If g0=3, the r partition is (2,1,1), all tip groups disks, tip-free groups chi=0; at least one tip-free group necessary and at most two. If g0=4 then all r=1, h<=1 and g0-W/2=1 is the total defect sum of tip-bearing 1-chi plus tip-free -chi. Thus at most one unit of negative Euler/defect beyond the stated disk groups.
- W=4: g0>=2, with the same total beta bound; W=2: g0>=1; these low values are not wholly excluded.

### 9.1 W=0 is particularly rigid

Here all exterior sides are whole; no cross. Since square open roots are absent, J_S=s_S, and SQARC forces s_S=J_S=4. All four square tips are split, so q(P)>=v for each complement. All tip groups have r even, hence at most two. There is no tip-free complement. Sumchi=0.

If g0=1, its group contains both caps' vertices, hence has at least two boundary circles (N disconnected); chi=0 makes it an annulus. If g0=2, both r=2. A disk group must be pure in cap. The only pure possibilities have (i,j)=(4,0) or (0,4). A pure square disk would have q=0 from OCT, impossible q>=4. If the pure octagon group were disk, the other square group would have chi=-1 and q=2<4. Thus no disk, and both groups have chi=0. OCT with q>=j=4-i gives 1+i>=4-i, so each i>=2 and both i=j=2. Both groups are mixed and hence both annuli. Thus W=0 is either one mixed annulus or two mixed annuli, not a general high-rank surface.

If there is one annulus, GENRANK gives h_new=0 since N has two components. Suppose at least one of the two cap loop subgroups consists only of orientation-preserving linear maps. Use the other cap as reference (if both preserve, either). All same-cap return linear maps in their own regular-polygon frames are rational-angle matrices. The two subgroup images, after transporting the second through the connecting annulus arc, generate the owner free group. Conjugation by an arbitrary orthogonal connector maps rotations to themselves or their inverses, so the transported preserving subgroup still consists of rational-angle rotations. The reference cap subgroup includes its own rational-angle reflections if any. Hence all relative owner linear matrices in this reference frame lie in a totally real cyclotomic field. Gauge the first owner matrix to identity; reference cap directions and the other cap's reference vertex coordinates lie in the same field, while the relative cap orientation need not. All refined vertices are full-side endpoints (W=0), so the unaligned whole-side theorem §2.4 applies. The negative conjugate 2(1-sqrt(2)) (or its reciprocal) excludes. The surviving one-annulus W=0 regime must therefore have reversing return loops on BOTH caps. Their relative reflection axes can contribute an unknown angle; no unproved rationality is inferred.

If there are two annuli, each has exactly one boundary on each component of N, so the square band neighborhood has two boundary components. It has chi=1-2=-1 (square disk with two bands), and cannot be orientable with two boundary components (orientable Euler characteristic would be -2g). Thus at least one square return reverses orientation, and in particular uniform owner signs are impossible. Combined with the previous paragraph this excludes ALL uniform-sign W=0 diagrams, and the stated larger one-annulus case allowing reflections. It is not a proof for mixed signs in the two-annulus regime.

No W>0 full elimination or exact four-piece construction has been obtained. OCTB is the main reduction: the remaining problem involves at most two complementary free generators, not an unbounded orbit system.

## 10. Exact side-kernel rank from artificial endpoint cycles (HKR improvement)

The following algebraic theorem is independent of regular angles, topology of the original pieces, and the existence of any geometric realization. It uses the ordered side multigraph of any finite paired-interval system, with an arbitrary linear order of occurrences on each side. It supplies the missing combinatorial mechanism for evaluating the higher-dimensional HKR ranks without forming their large skew matrix. The lower-bound application of complex HKR still requires R1's preserving-return, nontrivial connected character and nonsquare scale hypotheses.

Let n_s be the number of full side vertices, e the number of pairs. M is the unsigned incidence (2 for a loop), N_Q=ker_Q M, and Omega the ordered skew form of R1 §7.3 / DR3. Let d_b be the number of bipartite connected components of the side graph, including isolated vertices if present (in actual side graphs none are isolated). Then rank M=n_s-d_b by the left-null equations lambda_s+lambda_t=0.

**Artificial endpoint cycles.** For each side close its linear list of interval occurrences cyclically, identifying its first and last endpoints to one artificial base vertex. Glue the two occurrences of every pair in REVERSED order in these artificial cycles, irrespective of the original return bit. At each paired endpoint impose scalar transport -1. These are auxiliary endpoint cycles, not the actual physical endpoint classes; closing each side is a new construction. At a vertex its two incident flags share its scalar value, and transport to a paired flag negates it. Each cycle of even length supports one rational potential, all others have zero potential (alternating sign around the circuit). Let c_even be the number of even artificial cycles, with length counted by number of paired-flag switches. Monogons/digons and loops are allowed. The definition is combinatorial even if a monogon is not an ordinary Euclidean polygon.

Theorem:

    rank_Q(Omega restricted to N_Q)
       = e - n_s - c_even + 2 d_b.                    (SKR)

Moreover the radical of this skew form is exactly the image of the artificial coherent potentials under directed differences on the ordered occurrence lists. We give a direct elementary proof.

Take k in N_Q, and write k_i=k_(pair at occurrence i). On each cyclic side the row sum is zero. Let a_{s,i}=sum_(j<i) k_j be its prefix value, initially zero, and a_{s,i+1}=a_{s,i}+k_i. In Omega(k,z), the coefficient contributed to z_i by this side is

    sum_(j<i)k_j - sum_(j>i)k_j = 2 a_{s,i}+k_i
                               = a_{s,i}+a_{s,i+1}.

This formula holds also for the last occurrence and for repeated occurrences of a pair. Thus k is radical on N_Q iff the vector of pair coefficients belongs to (ker M)^perp=im M^T. Equivalently there are lambda_s such that for the two paired occurrences i on s, j on t,

    a_{s,i}+a_{s,i+1}+a_{t,j}+a_{t,j+1}=lambda_s+lambda_t.

Subtract lambda_s/2 from every prefix on side s, writing x_{s,i}. The equation becomes sum of the four new endpoint values zero. Since both occurrence differences equal k_e, this is precisely the two reversed negative-transport equations

    x_{s,i}=-x_{t,j+1},   x_{s,i+1}=-x_{t,j}.

They include the loop case (both on same side). Thus a radical vector is induced by coherent artificial endpoint potentials. Conversely these equations for potentials make their directed differences agree across paired occurrences and their side rows telescope to zero. The coefficient identity then gives Omega(k,z)=lambda^T Mz with lambda_s=-2 x_(s,base), so the difference vector is radical. This proves equality of the radical and the potential image.

The space of coherent potentials has dimension c_even. Its difference-map kernel consists of constants on each side satisfying sign-negative transport across graph edges, one dimension per bipartite component, zero on a nonbipartite component. Hence radical dimension c_even-d_b. Subtract from dim N_Q=e-n_s+d_b to obtain SKR. No skew matrix or topology classification is needed.

### 10.1 Exact HKR cross rank by signed basepoint counts

Retain R1 §7.3 notation: rational side lifts u,v with M u=b_first, M v=b_second, where b_* are the two reference side-demand vectors. Let N_0=radical of Omega on N_Q. For k in N_0 induced by a coherent artificial potential x, the preceding proof shows

    Omega(k,u) = -2 sum_s x_(s,base) (b_first)_s,
    Omega(k,v) = -2 sum_s x_(s,base) (b_second)_s.

This is independent of the choice of potential for k: a constant-per-side negative-transport ambiguity is in ker M^T, hence pairs to zero with b_first,b_second in im M. For each even artificial cycle choose a reference sign, alternate it along that cycle, and form its two signed basepoint sums weighted by b_first,b_second. The resulting 2-by-c_even rational matrix E_base has rank exactly the cross rank t of R1 HKR. Indeed its columns are the images of the one-dimensional cycle potentials, which generate all coherent potentials; passing to the radical quotient does not change the image, as just proved. With unit/integer reference side demands E_base is an integer matrix.

Together with SKR this gives the complete HKR necessary rank in terms of cycle counts and signed basepoint sums:

    2s = e-n_s-c_even+2d_b,
    t = rank E_base,
    k >= 3+s+ceil(t/2).                               (SKR-HKR)

This is a common principle for all side degrees, not an enumeration of orderings. It incorporates actual *order of paired occurrences along each full side*, though the auxiliary reversed bits are a definition of the skew-form model rather than a claim about reflecting-return geometry.

For example if two disjoint sets of side vertices each support kernel variations with nonzero skew pairing within that set, the skew rank is at least four (cross contributions between those supports are zero). Under HKR hypotheses a four-piece dissection is impossible. Equivalently SKR excludes a diagram for k=4 whenever e-n_s-c_even+2d_b>=4, or this number is 2 and E_base has positive rank. It does not assert these conditions are forced for every actual octagon four-piece diagram.

There is a precise higher-rank GAP statement: every radical variation has the ordered prefix coefficient identity Omega(k,z)=lambda^T Mz. In particular it has zero gap pairing with all two-scale assignments iff its two basepoint sums vanish. Thus KR/GAP/PAR are recovered when SKR and E_base ranks both vanish; for k>=4 a kernel variation not in the radical or with nonzero scale pairing cannot be treated as though KR held. At k=4, if s=1 then HKR forces t=0, so all radical variations obey the gap identity for two scales; if s=0,t>0 this conclusion applies only to the kernel of the basepoint-sum map.

### 10.2 Combine with actual endpoint incidence

For preserving returns, DR4 EI gives n_s-d <= e-c+1+b_tip in the connected exterior graph, where d is number of side components, c actual endpoint classes and b_tip dimension of side-tip difference image. Let d_nb=d-d_b. Then SKR yields

    2s >= n_s-e+2c-2-2b_tip-2d_nb-c_even.             (EI-SKR)

This inequality uses both the true endpoint data and the artificial order cycles. Its right-hand side can be weak or negative. It is not a universal lower bound on s from polygon counts alone: bounding c_even and d_nb in terms of the physical tip layout is an additional substantive task. In the octagon four-piece problem n_s=12,e<=10, and the above and OCT give an explicit finite cyclic-rank interface rather than an unsupported assertion of a global HKR contradiction.

### 10.3 Defect-sensitive PIECE (works also in the real reflecting case)

Let L_neg=sum_(chi(P)<0)(-chi(P)). Let z_nd count boundary circuits of nondisk complements whose actual linear holonomy is identity. All disk boundaries have identity. If D_disk is the number of disk complements,

    D_disk=e-2k+2+L_neg
    c-r_hol=D_disk+z_nd.

Substitute into R1 CPIECE and RDIM (f=2):

    dim_C H=2k-4-L_neg-z_nd+2epsilon,                 (DEF-C)
    dim_R H_R=4k-8-2(L_neg+z_nd)+2d0.                 (DEF-R)

Here epsilon is the number of trivial-character face components in the preserving case; d0 is the real dimension of global parallel sections in the general orthogonal case. This is an exact refinement, not just an upper bound. With preserving connected nontrivial character epsilon=0, R1 HKR now gives

    2s+t+L_neg+z_nd <=2k-6.                           (DEF-HKR)

In particular for k=4:
- defect L_neg+z_nd>=3 impossible even with zero kernel rank;
- defect 2 forces s=t=0, restoring KR even with four pieces;
- defect 1 forces s=0,t<=1;
- defect 0 gives the earlier 2s+t<=2.

For W=8 in octagon four-piece problems all nondisk components are annuli or Mobius bands. Every Mobius boundary has identity linear holonomy, and an annulus with one identity boundary has both identity (conjugacy). Thus z_nd is at least the number of Mobius components plus twice the number of trivial-linear-holonomy annuli. Under the preserving connected nontrivial-character hypotheses, two Mobius components or one trivial annulus force KR, while a Mobius plus a trivial annulus is excluded by defect>=3 if such a combination arises in other rank budgets. OCTB supplies at most two non-disk rank-one components here. This is a concrete use of the higher-dimensional dimension formula with actual complementary topology; it is not a claim that all W=8 cases satisfy KR. If some returns reflect, DEF-R remains valid, but SKR-HKR as a complex side-scaling obstruction cannot be applied without an appropriate orientation-cover or real replacement. A general real analogue that forces more than the two real scale dimensions is not established in this round.

No norm test of a two-dimensional split Hermitian plane is transferred without proof to an arbitrary four-dimensional Hermitian subspace. The new formulas instead retain the ambient dimension and the radical/defect information.

## 11. Sequence impact and verification boundary

Use the upper values and OEIS entries as recorded in the fixed R1 §8.1; no new construction witness is claimed or independently rechecked. These are construction upper bounds, not proofs of exact minima. No fresh public literature or sequence-status claim is made.

| n | triangle prior R1 lower | triangle new lower (at least) | square prior R1 lower | square new lower |
|---:|---:|---:|---:|---:|
| 5 | 4 | 4 | 3 | 4 |
| 6 | 3 | 3 | 3 | 3 |
| 7 | 4 | 4 | 4 | 4 |
| 8 | 4 | 4 | 4 | 4 |
| 9 | 4 | 4 | 4 | 5 |
| 10 | 4 | 4 | 4 | 4 |
| 11 | 5 | 5 | 5 | 5 |
| 12 | 4 | 4 | 4 | 5 |
| 13 | 5 | 6 | 5 | 6 |
| 14 | 5 | 5 | 5 | 5 |
| 15 | 5 | 6 | 6 | 6 |
| 16 | 6 | 6 | 5 | 6 |
| 17 | 6 | 7 | 6 | 7 |
| 18 | 6 | 6 | 6 | 6 |
| 19 | 6 | 6 | 7 | 7 |
| 20 | 7 | 7 | 6 | 7 |

The table reports the displayed triangle/square family bounds, not a claim that all possible general inequalities have been optimized for every row. For example apply GEN+ and DIAM/RES in addition where useful. n=4 retains the inherited Dudeney paper result and square n=4 congruent case. R1 catalogue upper for square n=5 is 6, n=6 is5, n=8 is5, n=12 is6; thus in particular new intervals 4<=d(4,5)<=6 and 5<=d(4,12)<=6, while 4<=d(4,8)<=5 unchanged. Triangle n=6 remains 3<=d(3,6)<=5. No A110000 or A110312 entry is newly proved exact. d(5,6)>=4 is outside these two sequences; no upper value asserted here.

Mathematical verification performed in this round: explicit local integer resource alternatives and parity, endpoint bit reasoning (no assumption that non-disk complements have one class), exact trigonometric/square-class inequalities, generator and height-lift algebra, and prefix-sum proof of SKR. Small integer ledger profiles were explored for the residual pairs and octagon to find useful constraints; no enumeration count or floating feasibility test is a proof premise. We have not independently replayed the entire inherited R1 geometry, DR1–DR4 lower proof, or their upper witnesses. No Lean build or independent referee audit. The general all-k geometric supply is used as the pinned paper input, not re-certified in this round.

The unresolved primary problems are the two three-piece hexagon pairs, the four-piece octagon (and now five-piece dodecagon gap), and converting SKR/EI-SKR/DEF-HKR into a universal rank bound for actual four-piece endpoint systems. The coefficient-field tests are rigorous within their stated alignment/fraction and complement-holonomy hypotheses; neither an arbitrary no-cross field argument with unknown interval fractions nor a higher-rank fixed-point claim is assumed. All previously saved research remains unchanged. This is the second manuscript on the independent regular-polygon bounds branch.
