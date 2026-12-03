# γ round 04 — mixed-sign quadratic displacement field and real-embedding obstruction

2026-12-04 JST. Independent mathematical manuscript, not Lean-checked or independently audited. No unrestricted three-piece theorem.

Plan: https://github.com/tara-sooo/math/blob/195ae3dad5abfc59abe6bf683b889578cd1d1c3f/research/dudeney-curved/round-04-synthesis.md (§§1,2,4,6,7).
Previous γ: https://github.com/tara-sooo/math/blob/075a85c4efade98cef82cf07e09951c8086b5d22/research/dudeney-curved/gamma/round-03.md .
Continue the existing γ branch. No other math branch, parent, previous report, or workflow changes.

## Summary

G13 (mixed signs; new quadratic-extension theorem). Normalize a nonidentity relative rotation at zero, and use triangle-side coordinates:
    h1=id, h2(z)=ζz, h3(z)=m conj(z)+b,
    |ζ|=|m|=1, ζ≠1, b≠0.
Let r²=ζ, s²=m (unit square roots), ξ=exp(2πi/24), and
    L=Q(ξ,r,s), F=L∩R, W=L b+L conj(b).
Then for any actual three-Jordan-piece solution, irrespective of translation closure:
(a) 1∈W; W is conjugation-stable of L-dimension at most two.
(b) W contains an actual nonzero square edge vector D of squared length h=√3.
(c) If F admits a real field embedding sending h to -h, then necessarily
    W=L(D) is a quadratic FIELD extension of L;
    E=W∩R is a quadratic extension of F.
    h is a sum of two squares in E, and every real embedding of F sending h to -h has NO real extension to E.
(d) In reflection eigenaxes (b=s(u+iv), u,v real), u and v are nonzero, belong to E, are F-linearly independent and satisfy
    E=F(u/v), [F(u/v):F]=2.
For every negative-h real embedding of F the quadratic minimal polynomial of u/v has negative discriminant after applying that embedding.
These are necessary for actual Jordan dissections, not merely for finite piecewise analytic cuts. No full material boundary closure, signed-area deformation, or external polygonal theorem is required.

G14 (consequences and full subfamily exclusions). If the preserving rotation has finite odd order (and nonidentity), A11/G12 gives m a root of unity; L is cyclotomic, so G13(c,d) apply. The same holds for finite even rotation order with rational-angle reversing linear axis relative to a triangle side. In these classes:
* ALL pure mirror-reflection offsets (u=0), all zero-perpendicular-offset glides (v=0), and ALL ratios u/v∈F are excluded, even for dense translations.
* All transcendental offsets and all ratios whose algebraic degree over F is not exactly two are excluded.
* More strongly, any quadratic ratio with a real conjugate over even one negative-h embedding of F is excluded. Thus ratios in any totally real number field are impossible.
* The unit square directions must lie in L(D,a), extension of L of degree at most four; its centroid is not thereby restricted.
For infinite-order ζ and no half-turn, A11/G12 fixes m=ω^(2j)ζ^(-k), ω=exp(2πi/3). If ζ is transcendental, L=Q(ξ,r) is a rational function field over a cyclotomic constant field; the negative-h embedding extends and the same G13 restrictions hold relative to F (quadratic algebraic dependence on the rotation parameter). A finite rotation order with transcendental m likewise admits a negative-h embedding and obeys G13. No exclusion of ALL mixed rank-two possibilities is asserted.

G15 (exact affine refinement). The actual V, not its field span, gives explicit support-line reversal membership in a finite union of translation-projection cosets when ζ finite, and an exact countable version otherwise. We retain the exact module formula in these tests. This refinement is complementary to, not a replacement for, G13.

G16 (same-sign algebraic infinite groups). Write H≅Z⊕C_n with n even; let ρ be its infinite generator and τ a primitive torsion multiplier. For L0=Q(τ,i,ω) and F0=L0∩R, the Cayley parameter t=(ρ−1)/(i(ρ+1)) is real and algebraic. For each real embedding of F0 sending h to -h, the minimal polynomial of t over F0, transformed coefficientwise by that embedding, has NO real roots. In particular its degree is even and no surviving same-sign algebraic rotation group can have odd extension degree [F0(t):F0] or totally real coefficient field. This is an explicit irreducible-polynomial test stronger than merely saying the rotations are algebraic. For fixed algebraic multipliers it reduces to finitely many real root tests.

## 1. Baseline, notation, and the K3 proof audit

T is side-2 equilateral triangle; S side a=3^(1/4) square; h=a²=√3. The actual pieces are closed Jordan disks, exact cover and disjoint interiors in both placements. The canonical half weights from I1 give area equality even if boundaries have positive plane area. I2 implies three pieces own three distinct triangle vertices and full local corner wedges. Use arbitrary plane isometries; normalize h1=id, majority sign makes h2 preserving. In the nontranslation mixed branch put the center of h2 at zero, with coordinate axes parallel/perpendicular to one T side. h2(z)=ζz, h3(z)=m conj(z)+b as in G13. b=0 is common fixed point, already excluded by I4. V is the actual translation vector subgroup of G=<h2,h3>; its closure N and rational span are different objects. We do not repeat β rank-one analysis or α's K6 ray proof.

Read pinned A11/A12 in α round 3:
https://github.com/tara-sooo/math/blob/b732a93a2c5c99fd81260b203d30b4c165ff746c/research/dudeney-curved/alpha/round-03.md .
A11 ordinary oriented affine line orbit invariant and A12 determinant-twisted point-on-line flag invariant are valid by finite selected straight skeleton (A6/J1): every outer interval included; selected straight internal interval has a selected partner with opposite outward normal and opposite positive boundary orientation. Finite subdivision telescopes endpoint expressions, adds lengths. For orientation reversing map, the physical positive boundary order is the reverse of transported intrinsic positive order, so the endpoint twist det(A) is mandatory. A reversing flag stabilizer gives [f]=-[f], hence zero over R, not equality of actual flags. Supporting-line normals are equivariant without determinant factor. No integration over the wild remainder.

Cross-check K3 (γ R3 G10–G12, exact pin in header): in preserving coordinates after centering h2, W=Kb contains V and has K-dimension one. Every orbit of unoriented lines uses exactly two aligning rotations ±r when -1∈H. For aligned half-edge u and midpoint p, summing the two endpoint expressions gives
    (e(u)-e(-u))(e(p)-e(-p)).
Sign is correct: the negative endpoints are also exchanged by half-turn. Opposite square sides factor into (e(u)-e(-u))(e(v)-e(-v))(e(q)+e(-q)), v=-iu, adding e(iq)+e(-iq) if i∈H. Last factor positive coefficients. Triangle factor for ω∈H uses p=r o+v, r=1,ω,ω², v=-i u/h, and the first moment of its vanishing sum gives 6v=0 in the quotient; v/u∈Q(ω) since h=√3. If ω∉H, at most one source orbit meets the square (ratio of two triangle tangents = r i^k would give ω^j=r^4∈H), so two unmatched sides connect all three triangle vertices in one inversion pair; one chord lies in W.

All aligned case: applying e(z)→z⊙z in Sym²_K(C/W) gives 8p⊙u per side, and centroid sums vanish in both polygons. Triangle total -8ih [1]² and square -8i[a]² (i,ω∈H); hence [a]²=h[1]². With a∉K, either square zero forces both zero, independent nonzero vector squares cannot be proportional, and dependent nonzero vectors would give a∈K. This contradicts one-dimensional W. The shared-orbit intermediate cases use supporting-line offset sums, legitimate in the torsion-free quotient. Thus central K3 argument and signs survive review. No claim of exhaustive independent line-by-line audit beyond these steps.

The difficulty in mixed signs is genuine: a reflection mapping the reference direction to itself gives negatively signed endpoint extraction; if it fixes the entire endpoint label, the label may vanish. Also dim_L W can be two, invalidating the last rank-one contradiction. The present proof uses a different anchor from supporting-line offsets and extracts square endpoints only when reflection transport is absent.

## 2. G13: coefficient-space enlargement

Set L=Q(ξ,r,s), ξ=exp(2πi/24), r²=ζ, s²=m with |r|=|s|=1. This deliberately enlarged field contains i, ω, h, every actual linear multiplier, and the square roots needed to recognize directions that are related by reflection. It is conjugation-stable, since each generator has complex conjugate equal to its inverse. If F=L∩R, then L=F(i): every z in L decomposes into Re z, Im z in F. In particular h=√3∈F, and all triangle edge unit tangents and normals belong to L in our coordinates (the side chosen horizontal may be oriented either way).

Let W=L b+L conj(b), an L-vector subspace of C of dimension at most two and stable under complex conjugation. It is invariant under the preserving rotation and reflection-linear maps, because their multipliers belong to L. All word translations lie in W: both generators have displacement in W, and W is invariant under composition and inversion of their linear maps. In fact W=span_L(V). The affine commutator h3 h2 h3^-1 h2 is translation by (1-ζ^-1)b, nonzero, so b∈span_L(V); conjugating that translation by h3 supplies m conj((1-ζ^-1)b), hence conj(b) in the L-span. This proves the reverse inclusion. This is not the assertion that an actual word can realize arbitrary L-linear combinations of its translations.

Write W_R=W∩R. Conjugation invariance and i∈L give W=W_R+i W_R, and dim_F W_R=dim_L W: an F-basis of W_R is L-linearly independent (separate real and imaginary coefficients) and spans W. The additive quotient C/W is torsion-free and is an L-vector space. Every affine group element acts on this quotient by its linear part, since its displacement lies in W. This quotient is purely algebraic, not a topological quotient of a dense group.

For any complex unit n write n·w=Re(conj(n)w) for real dot product and n·W={n·w:w∈W}, a rational vector subspace of R. For n∈L unit,
    n·W=W_R,                                             (13.1)
because multiplication by conj(n) is an automorphism of W and Re(W)=W_R. For arbitrary unit n and A∈H, (A n)·W=n·W by orthogonal invariance of W under A. This distinction is needed for arbitrary square orientations.

## 3. The support-offset anchor: 1∈W without any half-turn hypothesis

We extract a first moment of the finite support-line orbit invariant. This works with or without -1∈H, including infinite H and both signs.

For an outward unit normal n at side of line n·x=c, take a signed label [n,c+n·W]-[-n,-c+n·W], multiplied by its length. It is equivariant for the actual affine G on these labels, with action on normal by A and scalar offset preserved modulo (A n)·W: the additional displacement belongs to W. In a fixed orbit O of oriented normals under H, map each such label to the formal basis element e(c+n0·W) if n∈O, zero otherwise, where n0 is any chosen representative in O. The offset spaces agree for all normals in O, by §2; this is a finite label map, not a group average. It is invariant under every G element.

By selected straight cancellation, for each O we obtain
    2 C_T(O)=a C_S(O)
in the free real vector space on R/(n0·W), where C_T,C_S are integer sums of positive labels for outward normals in O and negative labels for their negatives in O. Irrationality of a/2 implies C_T(O)=C_S(O)=0 separately, coefficient by coefficient. This is the same argument as A11/J7, retaining offset cosets only. It does not require finite H.

Apply the additive first moment e(c+n0·W)↦c+n0·W. For either polygon, if O and -O are distinct, we obtain
    Σ_{sides with outward n∈O∪(-O)} c ∈ n0·W.
Indeed a negative label at offset -c with coefficient -1 contributes +c; the positive label contributes c. If O=-O, both labels for each such side are present and give 2c; division by two is valid in the rational quotient. Thus the same conclusion holds in both cases. Each unoriented direction orbit is a disjoint union of O and -O (possibly equal). We conclude for EVERY unoriented direction orbit of either polygon:
    sum of the offsets of ALL its outward sides belongs to n0·W.       (13.2)
There is no determinant sign in this normal invariant. In particular no cancellation from a reflection stabilizer has been assumed away.

For T all n belong to L. Apply (13.1) to (13.2) and sum over its at most three unoriented direction orbits. All sums belong to the SAME W_R, including when the orbits are distinct. If o is its centroid, the three offsets are c_j=n_j·o+1/h, since the inradius of side-2 T is 1/√3. The normals sum to zero, hence
    c_1+c_2+c_3=3/h=h∈W_R.
As 1/h∈F and W_R is an F-vector space, 1∈W_R. This proves G13(a). This new anchor does not require any individual triangle side to have a nonzero endpoint flag. It specifically avoids reflection-induced vanishing of endpoint data.

For S each unoriented direction orbit contains both members of every included opposite pair even when -1 is absent: directions are unoriented by definition, and n,-n lie in O∪(-O). The sum of outward offsets of an opposite pair equals a, independent of the centroid. If the two perpendicular directions are in one orbit, sum equals 2a. Thus (13.2) also gives
    a ∈ n·W for every square unit normal n.                (13.3)
If n∈L, then a∈W_R. In that case all square unit tangents belong to L (multiplication by i), and an actual square edge vector of length a belongs to W. This is the first case of G13(b).

## 4. Square endpoint anchor if its direction is outside L

Let t be one positive square unit tangent. The four positive tangents are t,it,-t,-it. Either all belong to L or none do, since i∈L. We handled the first case. Assume t∉L.

Two consequences:
* No triangle direction is in the H-orbit of a square direction, since all T unit tangents are in L and every element of H acts by a multiplier in L, possibly composed with conjugation, which preserves L.
* NO reflecting linear element in H can send either square direction (unoriented) to either square direction. Otherwise for some k∈Z and integer j we have
      ζ^k m conj(t)=i^j t.
  This follows also if the reflected input direction is it: conjugation changes i to -i, which is absorbed into j. Since |t|=1, it implies
      t²=ζ^k m i^(-j),
      t=± r^k s exp(-iπ j/4) ∈ L,
  contradicting t∉L. Here exp(iπ/4) belongs to Q(ξ), and choice of square roots only changes a sign. This is why L includes both square roots rather than just the linear multipliers.

We can therefore use the orientation-preserving endpoint extraction on the H-orbit of one square unoriented direction d=Rt, with determinant twist on the rest of the orbit. Details matter: the orbit may include non-square directions reached by a reflection. For every label [d',x+W] with d' in H d choose A∈H aligning d' to d, and sum
    Σ_{A:d'→d} det(A) e(Ax+W)
in the group ring Z[C/W]. There are only finitely many such A even for infinite H: for each determinant sign a linear map sending a given unoriented direction to another has at most two possibilities, hence at most four total. Outside the orbit output zero. This map is determinant-twisted equivariant: precomposition with B∈H bijects aligners and multiplies their determinants by det(B); affine offsets vanish in W. Thus the finite selected endpoint equality under signed transport gives equality of the two outer expressions. In the present orbit NO reflection aligns a square direction to d, by the preceding paragraph. No triangle side occurs. The square expression alone must vanish.

Use u=(a/2)t, v=-iu, q square centroid, and bars on group-ring arguments understood as cosets modulo W. For the side with positive tangent t, midpoint q+v and endpoints q+v±u; for the opposite side positive tangent -t, midpoint q-v. Write H_+=<ζ>. There are exactly three possibilities.

(i) -1∉H_+. Then i∉H_+ (i²=-1). The only eligible sides are this pair, and each has a single rotation aligning its unoriented direction (identity). Their endpoint difference is
    e(q)(e(u)-e(-u))(e(v)-e(-v)).
This formula does not require an aligning half-turn; the opposite traversal supplies the minus sign.

(ii) -1∈H_+, i∉H_+. Same pair, aligning maps ±1. The expression is the factor in (i) plus its half-turn image. It equals
    (e(q)+e(-q))(e(u)-e(-u))(e(v)-e(-v)).
Both differences change sign under inversion, so their product does not.

(iii) i∈H_+. All four sides eligible; the other pair aligns by ±i. Their contribution is the same as (ii) with iq instead of q. Thus the expression equals
    (e(q)+e(-q)+e(iq)+e(-iq))
       (e(u)-e(-u))(e(v)-e(-v)).
The reflection twist adds no square terms in any of these cases.

The centroid factor has strictly positive integer coefficients on its nonempty support and is nonzero, even if cosets coincide. The additive group C/W is torsion-free, and Z[C/W] is an integral domain: supports of a putative product generate a finitely generated torsion-free abelian subgroup, hence free abelian; the product lies in its Laurent polynomial domain. Therefore e(u)=e(-u) or e(v)=e(-v); 2u∈W or 2v∈W. The group W is rationally divisible, and these are actual square edge vectors of length a. This proves G13(b) also when t∉L.

No claim has been made that one can ignore reflection-twisted signs in an arbitrary mixed orbit: here the square orbit contains no reflecting transport between its eligible outer directions, and the full label map uses determinants for all other directions. If t∈L there may be such transports; the normal-offset argument of §3 was used instead.

## 5. The rank-two space must be a quadratic field

Now assume a field embedding σ:F→R exists with σ(h)=-h. Here a real field embedding preserves 1, addition and multiplication, and its image lies in the ordinary real numbers. This prohibits h being a sum of two squares in F.

By §§3–4, 1 and D are in W, D an actual square edge vector, D conj(D)=h. If D∈L then its real and imaginary parts belong to F and their squared sum equals h, contradiction under σ. Thus D∉L. As dim_L W≤2,
    dim_L W=2, W=L+L D.                                 (13.4)
In particular every rank-one mixed displacement span over this enlarged L is impossible. This differs from the rank-one translation CLOSURE excluded by K6; (13.4) concerns field dimension, even if V is dense in the plane.

Conjugation preserves W, so write conj(D)=α+βD for α,β∈L. β≠0, because otherwise D=conj(α)∈L. Then
    h=D conj(D)=αD+βD².
Thus D is algebraic of degree at most two over L; it is not in L, hence exactly two. The nonzero-leading-coefficient equation also shows multiplication closes on L+L D. Since L(D) is a quadratic extension, W=L(D) as a subset of C. In particular the previously arbitrary L-vector space of affine offsets is forced to be a field. Let E=W∩R. Conjugation stability gives W=E(i) and E is a field. We already proved dim_F W_R=dim_L W, hence [E:F]=2. Write D=x+iy, x,y∈E. Then
    h=x²+y².                                            (13.5)
Every real embedding of F sending h negative admits no real extension to E; otherwise (13.5) maps to a sum of nonnegative real squares equal to -h. This proves G13(c). In particular if a proposed ratio generates a quadratic extension admitting a real extension of even one such embedding, it cannot be the displacement field of a solution.

In reflection axes write b=s(u+iv), u,v∈R, where s²=m; changing the sign of s changes both signs simultaneously. Rotation of coordinates by conj(s) makes h3's linear part conjugation, so u is the displacement along the glide axis and v twice its signed perpendicular offset from the rotation center. Because s,i∈L and W stable under conjugation,
    W=L u+L v,    W_R=F u+F v.
For the first equality use b/s=u+iv and conj(b)/conj(s)=u-iv; for the second separate real and imaginary parts of the L-coefficients and use u,v real. By (13.4), u,v are F-linearly independent and nonzero. Both are in E. The ratio λ=u/v is not in F and belongs to E, hence E=F(λ) and its degree over F is two. Since 1∈W_R, there are α0,β0∈F such that
    α0 u+β0 v=1,
so
    v=1/(α0 λ+β0), u=λ/(α0 λ+β0).                       (13.6)
This gives an explicit necessary parameter representation with denominator nonzero. The field-theoretic condition alone does not determine α0,β0 or the sign of u,v.

Write the monic minimal polynomial of λ over F as X²+B X+C. For any embedding σ:F→R with σ(h)=-h, if σ(B)^2−4σ(C)≥0, the transformed quadratic has a real root. Evaluation at that root defines a real extension E→R of σ (the minimal polynomial presentation remains irreducible over σ(F); the root in R realizes the embedding). This is impossible by (13.5). Hence
    σ(B)^2−4σ(C)<0                                      (13.7)
for EVERY negative-h real embedding. In the original embedding the discriminant is positive, since λ real and characteristic zero. This is a concrete arithmetic obstruction, not merely a restriction on the topological closure of a translation module.

Finally actual square direction t satisfies D/a equal to one of ±t,±it; thus t∈L(D,a), extension degree over L at most four. If t∈L originally, W contains a and a∉L (under σ, a real would violate h=a²), so W=L(a), E=F(a). This aligned-direction branch is strictly stronger: the unique quadratic displacement extension must be the particular field generated by a=3^(1/4), not any quadratic field with the desired embeddings. In the general branch E need not equal F(a); no such assertion is made. The square centroid and actual source corner positions have not been shown to lie in these fields.

## 6. G14: consequences in the actual mixed group families

### 6.1 Finite odd order, and finite even order with rational-angle reflection axis

Suppose ζ has finite odd order n≥3. Its preserving linear subgroup is cyclic <ζ>, contains no -1. J6/G12 (also A11) implies m=ω^(2j)ζ^(-k) in the chosen triangle-side coordinate frame. Thus ζ,m,ξ,r,s are roots of unity and L is cyclotomic. In particular L=Q(ξ_N) for some N (the lcm of the generator orders) and contains h. Its Galois group over Q is abelian; the nontrivial embedding of Q(h) extends to a field automorphism of L sending h to -h. It commutes with complex conjugation, hence restricts to a real embedding of F. All of §5 applies. The same conclusion holds for finite even order ζ if the linear reversing axis has rational angle modulo π relative to a triangle side, since then m is a root of unity. For finite even order without this restriction no such assertion about m is inferred from J6.

Consequences for EVERY such finite mixed candidate:
* u,v must both be nonzero, and u/v cannot belong to F. This excludes all pure reflections (u=0) and all glides through the rotation center (v=0), including noncrystallographic finite rotation orders with dense V.
* λ=u/v must have degree exactly two over the real cyclotomic field F. Both physical offsets are algebraic over Q (indeed in the SAME quadratic extension E). All transcendental ratios or displacements, ratios of degree greater than two over F, and ratios in F are excluded.
* Any λ lying in any totally real number field is impossible. Indeed F is totally real, the compositum of two totally real fields is totally real (any embedding restricts to real embeddings on both generating fields), and E=F(λ) would then have a real extension of each embedding of F, including a negative-h one, contradicting §5. Equivalently (13.7) fails. This covers many quadratic ratios NOT in F and is stronger than just degree two. It does not assert that λ cannot be any real algebraic number of absolute degree two: those are totally real, so indeed excluded here; absolute degree four or higher can have both real and nonreal conjugates and may survive.
* In the aligned square-direction case E=F(a) and formula (13.6) implies u,v∈F+F a. The only possible λ are nontrivial quadratic elements of that particular field (with the additional exact module and geometric constraints).

Concrete full-family exclusions among the previously dense groups (not dissections):
1. For any finite odd noncrystallographic n (e.g. 5), take ζ primitive, m=1 and b=i v with v≠0. G6 ensures N=C, since V nonzero and the rotation order noncrystallographic. But u=0, excluded by G13. This eliminates the entire pure-reflection subfamily at those orders, not merely an example. More generally the same pure-reflection exclusion holds for all finite orders in this rational-axis branch.
2. ζ=exp(2πi/3), m=1, b=1+i√2. Here v/u=√2∉√3 Q, so G6c gives N=C even at crystallographic order 3. The ratio is totally real (indeed √2∈Q(ξ)), so G13 excludes it. The same applies to every crystallographic rotation 3,4,6 with rational-axis mirror multiplier and totally real displacement ratio, whenever G6 would otherwise make the group dense.
3. ζ primitive of order 5, m=1, b=1+i cube_root(2): dense by G6. The ratio cannot have degree 2 over F. In fact X³−2 is irreducible over F because a reducible cubic has a root in F, F is real so it would be the unique real root cube_root(2), and that root cannot belong to a totally real field (its other Q-conjugates are nonreal). Thus λ=1/cube_root(2) has degree 3 over F, excluded. Similarly every ratio of degree >2 over F is excluded, regardless of the numerical size of the glide.
4. ζ primitive of order 4, m=1, b=1+i a: N=C by G6c since a irrational. L=Q(ξ,r) is cyclotomic with r a primitive eighth root; F contains h but not a by the negative-h embedding. Here u=1,v=a, E=F(a), degree two; every negative-h embedding makes X²−h have no real roots, and h=a² in E. This passes the FIELD necessary conditions (13.4–13.7) with W=L(a); it does NOT assert that the square-direction anchor, actual affine flags, positivity, or geometry can be realized. It is an explicit algebraic noncontradiction, demonstrating why the new field step by itself cannot exclude all mixed rank-two groups. One may instead take an odd primitive noncrystallographic ζ and m=1 to obtain the same kind of remaining rank-two field example.

The difference from the previous round is important: no assumption that selected straight chains close, and no use of F10's full polygonal signed-area deformation. The field now arises from actual straight support/endpoint orbit identities and a two-dimensional quotient, so the exclusions hold for general Jordan curves.

### 6.2 Infinite-order rotation with transcendental multiplier and no half-turn

For mixed signs the preserving linear subgroup is <ζ>. If ζ has infinite order it does not contain -1 (otherwise a power gives 1). G12 therefore applies:
    m=ω^(2j)ζ^(-k).
Choose r²=ζ; then a square root s of m can be chosen ω^j r^(-k) (other sign does not change the field). Thus L=L0(r), L0=Q(ξ) cyclotomic. If ζ is transcendental, r is transcendental. Choose automorphism σ0 of L0 sending h negative and commuting with conjugation; extend coefficientwise to the rational function field by fixing r. Since conj(r)=r^-1, the extension commutes with conjugation on all generators. Its restriction to F is the required real embedding. Consequently G13(c,d) apply: the mixed displacement ratio must generate a quadratic extension of this real rational-function field, not be arbitrary or transcendental over it. In particular every rank-one displacement span over L is excluded, including pure reflections with arbitrary nonzero perpendicular offset and zero-offset glides. If the offset ratio is algebraically independent of the rotation parameter over F's constant field, then it is transcendental over F and excluded. We do NOT thereby exclude all transcendental ζ in mixed signs: offsets in a suitable quadratic extension can still pass these field tests.

### 6.3 Finite-order rotation and transcendental reversing multiplier

If ζ finite even and m transcendental, r is a root of unity, s²=m implies s transcendental, L=Q(ξ,r)(s). Exactly the same coefficientwise automorphism fixing s, commuting with conjugation because conj(s)=s^-1, applies. This gives the same rank-two field and ratio restriction for this different mixed infinite-coefficient-field family even though H itself is finite. Finite odd ζ cannot have transcendental m in a solution by G12. No analogous conclusion is asserted for arbitrary algebraic m in the even branch unless the negative-h embedding exists; the theorem is stated with that precise hypothesis.

## 7. G15 — retain actual affine reversal constraints, not just field spans

G13 uses a larger field span; it can only be a necessary condition. We now record an explicit sharper actual-word test from A11 and the exact module of G6 (γ R2). Set R=Z[ζ,ζ^-1], Mlin(z)=m conj(z), t0=(1-ζ^-1)b. The actual translations satisfy
    V=R t0+R Mlin(t0)+R(b+Mlin(b)).                      (15.1)
Proof (G6 in arbitrary triangle-side axes): h3 h2 h3^-1 h2 translates by t0; h3² translates by b+Mlin(b); conjugation by h3 transports t0 by Mlin. The displayed R-module is invariant under H (Mlin semilinear with conjugation of R, and Mlin²=I). Quotient by its translations; h3²=id, h3 h2 h3^-1=h2^-1, h2 has its actual order if finite. Each word reduces to h2^k h3^e, e∈{0,1}; if its linear part identity then e=0 and ζ^k=1, giving identity in quotient. Both inclusions hold. For reflection-axis coordinates m=1 this is exactly G6c. The actual translation vectors may form a dense group, but (15.1) retains their integer module constraints.

Every affine element with reversing linear part ζ^k Mlin is a translation by v∈V followed by h2^k h3, hence displacement ζ^k b+v; conversely every such v is available. For an actual triangle side line (unit outward n, offset c) a reversing map can carry the oriented line to its negative exactly iff for some k:
    ζ^k m conj(n)=-n,
    2c−n·(ζ^k b) ∈ n·V.                                (15.2)
Indeed the oriented offset under the affine map is c+(−n)·(ζ^k b+v), so equality to -c is precisely this test. The actual mirror/glide axis then lies ON the triangle side, not merely parallel. When no half-turn exists, A11 ensures that at least one of three sides passes (15.2). For finite odd order reduce k modulo n because h2^n=id, giving finitely many candidate linear elements, each with exact module membership. For infinite order the countable set of actual k is required. Density of V is not a reason for membership. This is an explicit displacement test using the same axes as G13, not a relaxation based on W.

In the no-half-turn case, m is already constrained by G12 and (15.2) further ties c to the ACTUAL R-module generated by the two affine displacements. In the field-restricted branches, (13.6) plus (15.1) permits rewriting these conditions in a finite extension of the specified coefficient field for fixed algebraic parameters. We do not claim that the resulting integer constraints always have a solution, or are sufficient for Jordan realization. We also do not claim that (15.2) alone is new in principle: it explicitly substitutes G6's module and gives a usable exact form of α A11, complementary to the new rank and field results.

## 8. G16 — same-sign algebraic infinite rotations: even-degree and real-root tests

By K3/G11, for preserving-only remaining groups H≅Z⊕C_n with n even. Both relative maps are nonidentity rotations about distinct centers (a cyclic H generated by one rotation could not be infinite and contain -1). All multipliers algebraic, and with L=Q(H,i,ω), F=L∩R, h must be a sum of two squares in F.

Choose τ primitive finite torsion multiplier, ρ an actual infinite cyclic factor generator of H (not an arbitrary generator of its closure). Let L0=Q(τ,i,ω), F0=L0∩R. L0 is cyclotomic, L0=F0(i), and F0 is totally real. Define the real Cayley parameter
    t=(ρ−1)/(i(ρ+1)).
The denominator nonzero since ρ infinite order. To verify realness, conjugate using conj(ρ)=ρ^-1 and conj(i)=-i:
    conj(t)=(ρ^-1−1)/(−i(ρ^-1+1))
            =(ρ−1)/(i(ρ+1))=t.
Solving gives ρ=(1+it)/(1−it), valid since t real. Hence
    L=L0(ρ)=L0(t)=F0(t)(i), F=F0(t).
The last equality follows by writing elements of the quadratic extension by i as x+iy with x,y in the actual real field F0(t); a real element must have y=0. In particular t algebraic over F0.

Let P(X) be the monic minimal polynomial of t over F0, of degree d. There exists at least one real embedding σ0:F0→R with σ0(h)=-h, as in the cyclotomic proof of §6.1. For ANY such embedding, the polynomial σ0(P) (apply to coefficients) cannot have a real root: if it did, the presentation F0[X]/(P) embeds into R by sending coefficients through σ0 and t to that root, extending σ0 to F. G11's sum of squares would then give -h≥0, contradiction. Thus
    σ0(P) has no real zeros for every negative-h embedding.          (16.1)
In particular d is even, because every odd-degree real polynomial has a real root (intermediate value theorem at large positive/negative inputs). Also F cannot be totally real, since every embedding of F0 into C extends to an embedding of F into C and if F were totally real that extension would be real. This excludes all odd-degree algebraic extension cases, not just transcendental rotations, including when t is itself in the cyclotomic real field.

For fixed algebraic multipliers this gives a finite exact arithmetic test: compute the real constant field F0 and its finitely many embeddings, transform P at negative-h embeddings and check real roots (e.g. Sturm's theorem over the real algebraic coefficient field). The proof does not require actually executing this algorithm to establish the theorem. There is no claim that passing (16.1) is sufficient for a dissection or even for G11's sum-of-squares criterion (that would require further field arithmetic).

Exact illustration of the exclusion: take infinite unit multiplier ρ=(1+i t)/(1-i t) with t=cube_root(2), and H=<ρ,-1>. It has infinite order because if ρ were a root of unity then t would be in a cyclotomic real field, impossible for cube_root(2) with nonreal Q-conjugates. The polynomial X³−2 is irreducible over the totally real F0 by the same cubic argument as §6.1. Thus d=3 and (16.1) fails. Relative affine rotations h2(z)=ρz, h3(z)=-z+b for any b≠0 generate such a linear group and N=C by G6, so this is an actual dense affine family excluded for every nonzero b and every target pose, not a hypothetical solution.

Contrast: choosing t=a=3^(1/4) gives F=F0(a), degree 2 since a∉F0 and a²=h∈F0. At every negative-h embedding X²−h becomes X²+h and has no real zeros. G11's h=a² condition is also satisfied in F. The multiplier ρ=(1+ia)/(1-ia) is algebraic infinite order (otherwise a would belong to a totally real cyclotomic field), and H=<ρ,-1> passes the new field test. This is a coefficient-field example only. It does not demonstrate feasible motions, and explains why the polynomial test does not finish the remaining preserving algebraic branch.

## 9. Scope, dependencies, and next tasks

New proof-level progress: in mixed signs with a negative-h real embedding of the enlarged linear coefficient field, rank-one field spans are impossible and rank-two spans must themselves be a quadratic field with specified embedding obstruction. This includes all finite odd rotation orders, all finite even orders with rational-angle reflection axis, finite even orders with transcendental reversing multiplier, and infinite transcendental rotation multiplier in the no-half-turn branch. For finite odd noncrystallographic orders the pure reflection and totally real ratio cases are genuine dense-plane exclusions. No assertion that ALL mixed finite groups or all mixed transcendental groups are impossible; rank-two quadratic field cases remain, including fields passing the arithmetic test. General mixed even groups with algebraic mirror multiplier whose enlarged coefficient field has no negative-h real embedding are not excluded by §5. Algebraic infinite preserving groups satisfying (16.1) and G11 remain open.

All new G13–G16 deductions use the finite selected straight cancellation of A6/J1, area normalization I1, ordinary prior common fixed-point exclusion I4 when b=0, and (for applying the cyclotomic/transcendental conditions to mixed no-half-turn) J6/G12/A11. They are not conditioned on the polygonal impossibility theorem or finite saturation, nor on K6's necessity of a nonlinear ray. This round does not reprove K6 or use its conclusion as a lemma. No restriction on arclength, differentiability, null boundary or cut smoothness has been added. G13 is stronger than a fractional Hall constraint and not claimed for arbitrary fractional solutions without finite selected straight skeleton. The actual affine refinement G15 retains the exact V and does not silently replace it by its rational/field span or closure.

Suggested next audit:
* Verify support-offset first moment (13.2) in the case O≠-O, particularly the positive sign of c from the negative label at -c; all triangle normals in L give a common offset space.
* Verify the square reflection dichotomy t²=ζ^k m i^(-j) and the signed alignment map on non-square directions; check factorization when -1 absent separately from the two-aligner case.
* Verify rank-two field conclusion (13.4) using D conj(D)=h, conjugation stability and dimension, and the real-subfield degree and discriminant obstruction.
* For finite mixed algebraic groups use (15.1–15.2) in the quadratic field E=F(λ), especially λ generating F(a) in aligned square directions. Seek exact integer flag constraints or more independent direction anchors to eliminate the remaining quadratic-field cases; do not infer full F10 closure.
* For preserving infinite algebraic groups, combine Cayley polynomial exclusion with exact side-line/flag constraints in A11/A12 and G7 positivity; seek an additional obstruction on the specific non-totally-real extension, not just another restatement of h as a sum of squares.

Pinned dependencies:
- Round-04 synthesis at header, K1 (α actual line/flag), K3 (γ field audit), K6 context only; own assignment §7.
- α R3 A11/A12 at b732a93a2c5c99fd81260b203d30b4c165ff746c, actual section read, URL in §1.
- γ R3 G10–G12 at 075a85c4efade98cef82cf07e09951c8086b5d22, exact branch blob 563bf3a0a0a2759a689ed34282df57f8879fec03 confirmed.
- γ R2 G6 at e83e401a0f1536414a0788c03daa9dab256f9f37, module and dense criterion carried from prior integrated proof.
- A6 selected finite straight skeleton from α R2 fa3ce3d20ca814aeb50e56e6ca07367517962866, prior integration J1.
Standard algebra used: cyclotomic Galois automorphisms, embeddings of finite field extensions, group ring of torsion-free additive group, quadratic polynomial presentation and Cayley parametrization. All new algebraic deductions proved above; no external web literature search or priority claim, no numerical experiment, code, Lean proof/build, independent audit or new external theorem verification this round. No worktree or dependency copies. Only own round-04.md added.
