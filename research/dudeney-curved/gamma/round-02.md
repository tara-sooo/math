# γ round 02 — dense translation groups, exact Hall relaxation, and quantitative exclusions
2026-12-04 JST. Paper-level independent proofs; not Lean-checked, not yet independently audited. No claim of a complete solution.

Plan: https://github.com/tara-sooo/math/blob/71c8871b63d0d4be0e28702c150613c46951bc5c/research/dudeney-curved/round-02-synthesis.md (§§2–3,6,8).
Previous γ report: https://github.com/tara-sooo/math/blob/833d5bfc54100c82c46d1c2109e05f9f2797b5cb/research/dudeney-curved/gamma/round-01.md .
Continue the existing γ branch; no other role or parent-branch edits.

## Summary of new results

G6. Exact algebraic classification of the dense-plane case for two normalized relative motions. In the mixed crystallographic rotation orders 3,4,6, the dense-plane case survives precisely for nonzero glide component and an incommensurable perpendicular axis offset, specified below. In the mixed translation+reversing case the translation closure can never be the whole plane. Explicit translation modules for both determinant classes, including degeneracies.

G7. For fixed arbitrary motions, support-constrained fractional feasibility is equivalent to measurable Hall inequalities, equivalently to Hall inequalities for a countable family of rational box unions, equivalently to feasibility of a nested sequence of finite transportation/max-flow problems whose coefficients are areas of polygonal intersections. Any infeasible fixed triple has a finite strict certificate. Incorporate the full triangle corner wedges by forced small corner triangles and residual Hall tests. This is an exact reduction of a necessary relaxation, not an equivalence with the Jordan problem or a 0/1 or half-integral rounding theorem.

G8. A quantitative exclusion for arbitrary linear parts, in particular actual dense-plane groups: at every test center, the displacement of that center by the two relative motions bounds the possible change in quadratic radial moment. At the triangle centroid the bound is strictly positive, uniformly over target pose. Explicit mixed crystallographic and same-sign noncrystallographic dense-plane examples violate this bound even though their three assigned corner images can fit in a square. No external polygon theorem is required for G7–G8.

G9. Compactness strengthens G8 in a different direction: there is a uniform positive parameter separation of all possible three-piece solutions from both the set of all-translation triples and the set of common-fixed-point triples (including unbounded fixed centers). This applies to the corner-anchored fractional relaxation, using the accepted β radial rigidity and oriented projection obstruction. The uniform constant here is existential; G8 gives an explicit constant for a specified center.

These results do not exclude every dense-plane group; the finite transportation criterion is a route to further exact certificates.

## 1. Setup and audit of I9/I10

Identify the plane with C when convenient. Normalize h1=id, h2 orientation-preserving, h3 either preserving or reversing, using the majority determinant sign and a target isometry as in the plan. The ordered triangle vertices v1,v2,v3 are assigned to P1,P2,P3; every actual three-piece solution admits this notation. Put a=3^(1/4), T the side-2 equilateral triangle, S a square of side a in arbitrary pose. Use baseline I1: the canonical measurable functions w_i=(1_{P_i}+1_{int P_i})/2 satisfy
  sum w_i=1_T, sum U_{h_i}w_i=1_S a.e.,
  U_h f(x)=f(h^{-1}x).
They have values 0,1/2,1, and vanish off T∩h_i^{-1}S almost everywhere. By I2 each v_i has an entire relative neighborhood in P_i; h_i(v_i) lies in S. All conclusions use these actual affine maps, not just their linear parts. No regularity of cut boundaries is added.

Let G=<h2,h3>, H its linear image, M the additive subgroup of pure translation vectors of G, N=closure M. Conjugating a translation by g multiplies its vector by A_g, so N is H-invariant.

Audit I9:
* If M=0, the preserving subgroup of G injects into SO(2), is abelian, and if nontrivial contains a nonidentity rotation. Every commuting element fixes its unique center. The common fixed set of the preserving subgroup is thus a singleton, invariant under all G by normality. If the preserving subgroup is trivial, G has at most two elements and fixes a point (a nontrivial order-two reversing plane isometry is a reflection). I4 excludes these cases.
* With t∈M nonzero, nondiscrete G has a sequence of distinct nonidentity elements tending to the identity (a topological subgroup is discrete iff its identity is isolated). Eventually these are preserving. If infinitely many are translations, M has nonzero elements tending to zero. Otherwise their nonidentity rotations A_j→I yield nonzero commutator translations (A_j-I)t→0. Nonzero follows because a nonidentity planar rotation fixes no nonzero vector. Thus N is nondiscrete.
* A nondiscrete closed additive subgroup contains a line: choose nonzero t_j→0 with t_j/|t_j|→e, then integer multiples converge to any se for real s. Projection of N along this line to its orthogonal complement is closed, since N contains the whole line; a closed subgroup of R is 0, dZ or R. Hence N=line, line plus transverse lattice, or plane. In either rank-one case its identity component is the unique line, so H preserves that line and is contained in the four diagonal sign matrices in its axes. Transverse projected translations in M lie in a discrete subgroup of R, and the affine projected group is a union of at most four cosets of the projected M (which need not equal the kernel of its projected linear part). Each coset is discrete with finite intersection with bounded sets in the projected isometry group, so the projected action is proper. This checks I9 without asserting that transverse periodization resolves the rank-one case; that task belongs to β.

Useful lemma: if M≠0 and H contains a rotation A other than I,-I, then N is either a rank-two lattice or the entire plane. Indeed t,At are independent, and a rank-one connected component would be invariant under A, impossible. If N is a lattice, the matrix of every linear rotation in H in its lattice basis has integer entries, determinant 1, and trace 2cosθ∈Z. Thus every such rotation has order in {1,2,3,4,6}. In particular any rotation of another finite order, or infinite order, forces N=C. For a finite cyclic group apply this to its primitive generator, not merely the two given angles. An infinite subgroup of SO(2) cannot consist only of the finitely many roots with orders in that list.

Audit I10 follows in §2 from exact modules. The exclusion of discrete G by I6 uses the external polygon theorem as in the synthesis; the present classification does not depend on it.

## 2. G6 — exact translation modules and dense-plane classification

### 2.1 Both relative motions preserving

If both are translations, M is generated over Z by their two vectors. It is discrete if independent, and otherwise lies on a line. This is already excluded by I4/I5.

Otherwise exchange the two preserving motions if necessary and put the center of one nonidentity rotation at the complex origin. Write
  h2(z)=ζ z,  h3(z)=η z+b,
where |ζ|=|η|=1, ζ≠1; η=1 is allowed (h3 is then a translation). For b=0 both fix the origin. For b≠0 the commutator h2 h3 h2^{-1} h3^{-1} translates by c=(ζ-1)b≠0.

For precision even when the angles are infinite-order and rationally related, set
  R=Z[ζ,ζ^{-1},η,η^{-1}],
  L={(p,q)∈Z² : ζ^p η^q=1}.
For (p,q)∈L, the translation h2^p h3^q has vector
  d(p,q)=ζ^p b(1-η^q)/(1-η) if η≠1,
  d(p,q)=ζ^p q b if η=1.
These formulas hold for negative powers by direct inversion. If l_1,...,l_r is any integer basis of L (r≤2), then exactly
  M=R c + sum_{j=1}^r R d(l_j).                         (G6a)
Proof: the right hand side is an H-invariant additive subgroup of translations in G, since generators are translations in G and conjugation realizes the linear group. Quotient G by this normal translation subgroup. The two generators now commute (commutator killed), and all relations in L vanish because the basis relations vanish in the abelian quotient. Every element of the kernel of the linear-image map has, in this quotient, the form h2^p h3^q with (p,q)∈L, hence is trivial. Both inclusions follow. This is an exact module, not a claim that all of bR is realized by translations.

Every affine word has its displacement in bR by multiplication and inversion. If H is finite of order m=2,3,4,6 then R=Z[ω] for a primitive m-th root ω (because ζ,η generate it, including inverses). For m=2 it is Z, for 3,4,6 it is Z+Zω by the monic quadratic relation; the latter is a discrete planar lattice. Consequently M is discrete, and G is discrete as a finite union of affine translation cosets. For m not in {1,2,3,4,6}, or infinite H, b≠0 and the useful lemma in §1 give N=C. Thus in the same-sign nontranslation branch the exact dense-plane criterion is:
  b≠0 AND (H infinite OR finite cyclic of order not in {1,2,3,4,6}).
This includes a rotation plus a nonzero translation, as well as rotations about distinct centers; for η≠1 the second rotation center is b/(1-η). If b=0 the group fixes a point even if its rotations are dense. I10 verified.

### 2.2 Mixed signs with h2 a translation

Choose orthonormal axes of the linear reflection of h3 (origin arbitrary):
  h2(x,y)=(x+p,y+q),
  h3(x,y)=(x+u,-y+v).
Then exactly
  M=Z(p,q)+Z(p,-q)+Z(2u,0).                           (G6b)
Indeed the second vector is the conjugate of the first, the third is h3², and their subgroup is normal under h3. Modulo it only the order-two reflection remains. Conversely all three are actual translations. The vertical projection is contained in qZ (0 if q=0); therefore N is never C. If p,u are nonzero with irrational ratio, the horizontal pure translations (2p,0),(2u,0) are dense on the horizontal line; otherwise the two horizontal generators lie in a common discrete subgroup of R (including zero cases), so M is discrete. This also describes the possible rank-one closures but does not repeat β's projected-density analysis. In particular h2=id itself and glide-axis degeneracies are included.

### 2.3 Mixed signs with h2 a nonidentity rotation

Center h2 at zero, then rotate coordinates so the linear part of h3 is complex conjugation. Write
  h2(z)=ζ z,  h3(z)=bar z+b,  b=u+iv, ζ≠1.
Here u is the glide displacement, the axis is the line Im z=v/2, and v is twice its signed offset from the h2 center. h3 is a genuine reflection iff u=0. Let R=Z[ζ,ζ^{-1}]. Direct calculation:
  h3² translates by d=2u;
  h3 h2 h3^{-1} h2 translates by t=(1-ζ^{-1})b.
Then exactly
  M=R t + R bar t + R d.                              (G6c)
The RHS is invariant under the linear group (multiply by ζ or conjugate), and its generators are actual translations by the two relations and conjugation. Quotienting by it gives generators with h3²=id and h3 h2 h3^{-1}=h2^{-1}; also h2^m=id if ζ has finite order m, since h2 is centered. By rewriting, every quotient word is h2^k h3^e (e=0,1). Its linear part is identity precisely if e=0 and ζ^k=1, in which case it is already identity in the quotient (also for infinite order, k=0). This proves equality with the kernel.

If b=0 there is a common fixed point. If ζ=-1 then t=2b; G6c gives exactly Z(2u)+Z(2iv), a discrete subgroup in all degeneracies. This is I10's mixed half-turn case. For all other ζ, b≠0 implies M≠0 with independent t,ζt. If ζ has infinite order, or finite order m outside {1,2,3,4,6}, N=C by §1.

For m=3,4,6 there is a further exact arithmetic criterion. Set K=Q(ζ) and R=Z+Zζ as above. Since t≠0, R t is a rank-two lattice. A discrete subgroup M containing it is itself a rank-two lattice and its rational span equals tK (a discrete containing lattice has finite index over the contained full-rank lattice, by a compact fundamental parallelogram). Hence M discrete implies d/t and bar t/t belong to K. Conversely if both ratios belong to K, clear their rational denominators in the basis 1,ζ; then G6c lies in (t/n)R for a positive integer n and is discrete.

Now d/t∈K iff u/b∈K, because 1-ζ^{-1} is a nonzero element of K. This condition implies bar b/b=2u/b-1∈K, hence bar t/t∈K automatically. Thus for b≠0,
  M discrete iff u/b∈K.
If u=0 this is automatic. If u≠0 invert the nonzero number u/b; the condition is equivalent to b/u=1+i(v/u)∈K. For m=4, K=Q(i), so v/u∈Q. For m=3 or 6, K=Q(i√3), so v/u∈√3 Q. If the condition fails, N is nondiscrete, hence C by §1. Therefore the exact remaining crystallographic mixed dense-plane families are:
  m=4, u≠0, v/u∉Q;
  m=3 or 6, u≠0, v/u∉√3 Q.
This is an essential distinction from the same-sign case, where these orders never produce dense translations. Pure reflection u=0 and zero-offset glide v=0 do not survive at crystallographic orders. There is no assumption on a center of the glide (it has none when u≠0).

### 2.4 Consequence after the integrated exclusions

Conditional on I6's external polygon theorem, and without duplicating the rank-one analysis, any solution with N=C must belong to one of the following:
* same sign, a nonidentity rotation and nonzero b, cyclic linear image noncrystallographic or infinite;
* mixed sign, preserving generator a nonidentity non-half-turn rotation, nonzero b, either noncrystallographic/infinite order or one of the two crystallographic irrational-ratio families in §2.3.
All formulas are for actual normalized affine maps and independent of S's pose.

## 3. G7 — exact fractional feasibility, Hall and finite certificates

We work temporarily for compact polygonal outer sets A,B of equal positive area, and finitely many fixed isometries h_i. More generally the proof works for bounded measurable A,B, with Borel representatives; polygonality is only needed to compute finite intersection areas. The fractional problem F is:
  f_i≥0, sum_i f_i=1_A, sum_i U_{h_i}f_i=1_B a.e.
Functions are in L∞, automatically bounded by 1 and supported a.e. in A∩h_i^{-1}B. Indeed nonnegativity of each target summand and vanishing target outside B imply the latter support restriction. No infinite group averaging.

The following are equivalent:
  F;
  H: for every measurable E⊂B,
       |E| ≤ |A∩union_i h_i^{-1}E|;
  H': for every finite union E of half-open rational-coordinate rectangles in the plane,
       |B∩E| ≤ |A∩union_i h_i^{-1}E|;
  D: for each n≥0 a finite max-flow instance described below is feasible.
All sets and statements can be read modulo null sets. We give full proof.

### 3.1 Hall necessity and sufficiency by duality

Necessity by integrating the target identity over E:
  |B∩E|=∫_A sum_i f_i(x) 1_E(h_i x) dx
         ≤ |A∩union_i h_i^{-1}E|.
H implies the same inequality for arbitrary measurable E by replacing E on the left by B∩E and enlarging its preimages on the right.

For sufficiency, let K be a bounded box containing B and all h_i A, ignoring boundary null sets. Let C be the convex set of tuples f_i∈L∞(A), f_i≥0, sum_i f_i=1 a.e. It is weak-* compact: unit ball compactness by Banach–Alaoglu, positivity and the sum relation weak-* closed by testing L1 functions. Extend f_i by zero. The linear map F(f)=sum_i U_{h_i}f_i to L∞(K) is weak-* continuous since pairing with ψ∈L1(K) pulls back to ψ∘h_i in L1(A). Thus its image D0 is convex weak-* compact. If 1_B is not in D0, strict separation of a point from a compact convex set in a locally convex space gives a real weak-* continuous linear functional, i.e. pairing with some ψ∈L1(K), with
  ∫_B ψ > sup_{f∈C} ∫_A sum_i f_i(x) ψ(h_i x) dx
           =∫_A max_i ψ(h_i x) dx.                    (G7d)
The last equality is attained by assigning all mass to the smallest index achieving the pointwise maximum, a measurable selection among finitely many real functions, with arbitrary values on null sets.

H prohibits G7d. For bounded nonnegative ψ, integrate the Hall inequalities for E_s={y∈K:ψ(y)>s} over s≥0. Layer cake gives exactly ∫_B ψ≤∫_A max_i ψ(h_i x), since max of finitely many nonnegative values has superlevel set the union of their preimages. Extend to bounded real ψ by adding a constant (equal outer area); then to L1(K) by truncation. Indeed |max_i ψ(h_i x)-max_i φ(h_i x)|≤sum_i |ψ(h_i x)-φ(h_i x)| and integration bounds this by k||ψ-φ||_1. The contradiction proves sufficiency. Reversing ψ gives the lower min inequality. This establishes a true characterization of F, not merely the previously known necessary dual inequality.

H' is equivalent because bounded measurable subsets of K are approximable in measure by finite unions of rational rectangles (regularity of Lebesgue measure and rational rectangles forming a base). For measurable E,F,
  ||B∩E|-|B∩F|| ≤ |E△F|,
  ||A∩union_i h_i^{-1}E|-|A∩union_i h_i^{-1}F||
    ≤ sum_i |h_i^{-1}(E△F)|=k|E△F|.
Thus a strict Hall violation persists under sufficiently close approximation. Conversely H implies H' as above. In particular there is always a finite rational-rectangle certificate if the relaxation fails. A test E may be intersected with B for a tighter witness; it need not be G-invariant.

### 3.2 Finite transportation instances with exact polygonal coefficients

Choose a half-open box K with rational endpoints enclosing A,B and all h_i A strictly inside (A included for convenience). Take nested partitions of K into axis-aligned half-open rectangles C_j^(n) by dyadic subdivision of its coordinate intervals, with mesh→0. At a fixed n let J be the finite index set. For every tuple j=(j_1,...,j_k)∈J^k define
  A_j=A∩intersection_i h_i^{-1} C_{j_i},
  c_j=|A_j|,
  b_j=|B∩C_j| (here j in J, not a tuple).
The A_j partition A modulo null sets. A finite network has source supply c_j at each tuple node, edges to target cell nodes j_i for i=1,...,k (parallel edges allowed or keep labels), and cell demand b_l at each target node l∈J. All flows nonnegative, total supply and demand both |A|. Edges may be assigned capacity |A|. Equivalently variables m_{j,i}≥0 with sum_i m_{j,i}=c_j and sum_{j,i:j_i=l} m_{j,i}=b_l.

If F holds, m_{j,i}=∫_{A_j} f_i is feasible. Conversely a feasible finite flow gives f_i^(n) constant m_{j,i}/c_j on each atom with c_j>0, arbitrary zero on zero-area atoms, whose source sum is 1 and whose target sum integrates to the prescribed demand on every grid cell. For k fixed this is finite, not necessarily small; zero-area atoms can be discarded. By finite max-flow/min-cut, feasibility at this level is equivalent to Hall inequalities for unions of grid cells: demands for any collection of cells must not exceed the total supply of atoms adjacent to at least one of them. For E a union of cells, that total is exactly |A∩union_i h_i^{-1}E|. This also gives an explicit finite cut certificate if infeasible.

If every level is feasible, the inequalities hold for all finite unions of cells of every level, and hence all measurable E⊂K by approximation in measure with these nested dyadic cells (same regularity proof as for H'). Then §3.1 yields F. Alternatively the sets of source tuples whose target masses match at level n are nested nonempty weak-* compact subsets of C, so their intersection is nonempty; equality of integrals on the generating rectangles gives target equality a.e. This proves D equivalent to F. No claim that a single fixed resolution suffices for a feasible instance or that any finite level yields a Jordan piece.

For polygonal A,B, all c_j,b_l are polygonal intersection areas (possibly unions or differences); if h_i and input vertices have real algebraic coordinates, these coefficients are exactly computable by finite line arrangements, algebraic sign tests and shoelace formula. Max-flow can then use exact algebraic comparisons and arithmetic. For transcendental input the criterion remains exact mathematically but a general effective arithmetic oracle is not asserted. No program or numerical instance was run in this round.

### 3.3 Enforce corner ownership without assuming regular boundaries

For the actual three-piece problem order v_i by their owners. For any rational 0<λ<1/2 define closed corner triangles
  W_i=v_i+λ(T-v_i).
They have disjoint interiors (indeed barycentric coordinate at v_i≥1-λ>1/2, so disjoint even as closed sets). Every actual partition has some sufficiently small positive rational λ with W_i⊂P_i, using I2 and the fact that W_i shrinks uniformly to v_i. Then f_i=1 on W_i a.e. for the canonical w_i, since int W_i⊂int P_i; edges null. The transported W_i have pairwise disjoint interiors and lie in S. These are elementary exact polygon tests before running the flow.

For fixed λ and motions satisfying these containment/disjointness tests, remove the forced regions:
  A=T\union_i W_i,  B=S\union_i h_iW_i.
A,B have equal area and polygonal boundaries; the theorem applies to bounded measurable sets. F on this residual problem is equivalent to fractional feasibility on T,S with f_i=1 on W_i a.e. (add 1_{W_i} to the residual f_i, or subtract it from the constrained solution; nonnegativity and both sums preserved). In particular every actual three-piece solution must pass all finite Hall tests for some λ>0 and one of the six assignments. If for fixed motions and each admissible rational λ there is a strict failure, these motions cannot realize actual Jordan pieces; if a failure occurs already at λ=0 no corner search is needed. A single failing positive λ alone only excludes that wedge size, not all actual solutions. One may use a sequence λ→0 to search systematically, but passage to zero loses the forced wedge property.

This is still only a relaxation: existence of a fractional solution (even with fixed wedges) does NOT establish a half-integral canonical solution, measurable integral rounding, connectedness or Jordan curves. No such implication is used. The point of G7 is to turn dense-group support constraints into a countable complete family of finite certificates for failure of the relaxation. The full G-action may be dense while the finite network has only the actual three allowed edges per source atom.

## 4. G8 — quantitative obstruction using radial moments and a fixed corner

Let the triangle centroid be o and square centroid q. Put
  R=2/√3, r=a/√2 (circumradii), σ²=a²/6=√3/6.
For uniform area measure on T, E|x-o|²=1/3; for S, E|y-q|²=σ². To check the triangle value, use barycentric coordinates λ_i of a uniform point, with Eλ_i²=1/6 and Eλ_iλ_j=1/12 for i≠j by integration on the standard 2-simplex. With centroid zero, sum |v_i|²=4 and sum_{i<j}v_i·v_j=-2; substitution gives 4/6-4/12=1/3. Square coordinates centered in [-a/2,a/2] each have variance a²/12.

For every test point c∈R² define
  ε(c)=max_i |h_i(c)-c| (including the identity).
Any fractional solution of F satisfies
  | sqrt(σ²+|q-c|²) - sqrt(1/3+|o-c|²) | ≤ ε(c).     (G8a)
Proof: put probability measure of density f_i(x)/|T| on T×{1,2,3}. Its x marginal is uniform T; the y=h_i(x) marginal is uniform S by the two equations. For every (x,i),
  ||h_i(x)-c|-|x-c|| ≤ |h_i(c)-c|,
since |h_i(x)-h_i(c)|=|x-c|. Reverse triangle inequality of L² norms gives G8a using the two second moments and centroid identities. This is a finite-generator bound, valid even if G has no nonconstant continuous invariant at all. Equivalent one-sided bounds follow by squaring with the nonnegative terms as appropriate.

Moreover h_i(v_i)∈S in the actual problem. Thus
  |q-c| ≥ max_i (|h_i(v_i)-c|-r)_+.
Combine with G8a to obtain the explicit target-pose-independent necessary inequality
  sqrt(σ² + [max_i (|h_i(v_i)-c|-r)_+]²)
      ≤ sqrt(1/3+|o-c|²)+ε(c).                         (G8b)
Here z_+=max(0,z). In particular the anchor h1(v1)=v1 is enough, and does not depend on the assignment because all three vertices are at distance R from o. Taking c=o gives
  max_i |h_i(o)-o| ≥ δ0,
  δ0 = sqrt( (2/√3-a/√2)² + √3/6 ) - 1/√3 >0.      (G8c)
To prove positivity without decimal approximation, note R>r by 4/3>√3/2. The difference of the radicands is
  (R-r)²+σ²-1/3 = 1+2√3/3 - 4a/√6.
Both sides of the comparison 1+2√3/3 > 4a/√6 are positive; the difference of their squares is (7-4√3)/3>0 because 49>48. Hence δ0>0. This gives a nonzero explicit displacement threshold for every actual three-piece dissection. It also excludes the corner-anchored fractional relaxation in this range. No cut topology or angle at cuts is used.

The condition is not merely the exact common-fixed-point case: it excludes nonzero relative shifts producing a dense translation subgroup, with arbitrary target placement and with linear parts separated by large angles. For a rotation h_i through θ about c_i, |h_i(o)-o|=2|sin(θ/2)| |o-c_i|. In mixed case in the reflection-linear axes with origin o, |h3(o)-o|=sqrt(u²+v²). Thus one obtains explicit open excluded regions in the two-generator parameter space.

### 4.1 Exact dense-plane examples excluded by G8c

Choose o=0, v1=R, v2=R exp(2πi/3), v3=R exp(4πi/3).

Mixed crystallographic example:
  h2(z)=exp(-2πi/3)z,
  h3(z)=e^{4πi/3} bar z + b,
  b=e^{2πi/3} (δ0/4)(1+i).
In the eigenaxes of h3, h3's displacement has u=v=δ0/4>0. Rotation order 3 and v/u=1∉√3 Q (otherwise √3 rational), so by G6c N=C. But |h2(0)|=0, |h3(0)|=δ0√2/4<δ0, contradicting G8c for every square pose. The three assigned vertex images are v1,v1,v1+b; they can even all be in the interior of a square of side a centered at v1 (|b|<a/2). To see the last strict inequality without numerics, δ0< R-r+sqrt(σ²) < R (since sqrt(σ²)<r), and |b|<R√2/4< a/2 by R<√2 a. This example therefore survives the simple corner-image inclusion and distance tests in at least one pose, but cannot satisfy the full area/moment constraints in any pose. It is not a dissection.

Same-sign noncrystallographic example:
  h2(z)=exp(-4πi/5) z,
  h3(z)=exp(4πi/5) z + δ0/4.
Both rotations have order 5, distinct centers, hence N=C by G6a; ε(0)=δ0/4<δ0. Thus these too are excluded for every pose. The assigned images of v2,v3 have angles -2π/15,+2π/15 before the added displacement. Their distances from v1 are at most 2R sin(π/15)+δ0/4<a/2: indeed R<7/6, π<22/7, and δ0<1/15, the last following by rationalizing δ0 and the positive difference of squares in §4 (√3>17/10 and both positive rationalizing denominators exceed 1). Therefore 2R sin(π/15)+δ0/4 < 22/45+1/60 < 3/5 < a/2. All three corner images lie in the interior of the square centered at v1. Both examples thus pass corner-image inclusion and distance constraints in at least one pose. They illustrate actual dense groups not covered by the earlier fixed-point, invariant-line, translations or discrete-group exclusions.

### 4.2 Additional elementary corner-distance bound

For any two owners i≠j in an actual solution, their mapped corners both lie in S, so
  |h_i(v_j)-h_j(v_j)| ≥ |h_i(v_j)-h_i(v_i)| - |h_j(v_j)-h_i(v_i)|
                     ≥ 2-√2 a>0.
The same inequality at v_i follows by exchanging i,j. In particular the relative motions cannot be uniformly close on T, even if G is dense. When their linear parts are equal this bounds the difference of their displacement vectors from below. This is weaker than G8 in a different direction; the mixed example above passes this distance lower bound at the assigned vertices despite violating G8.

## 5. G9 — uniform exclusion neighborhoods by compactness

This section uses the accepted baseline β2.1 and β2.2, which prove that equal-area T and S cannot have equal radial distributions about any common center, nor equal distributions of an oriented linear coordinate. These arguments are target-only tests of invariant functions, so they apply to F, not just to actual pieces. Source: β R1, https://github.com/tara-sooo/math/blob/d268ae8f04117e16debd39be6297477924539d42/research/dudeney-curved/beta/round-01.md , §§BETA2.1–2.2, as accepted in I4. For rank-two translations use R1 G4a, whose periodic fractional equations are valid on F; collinear translations preserve an oriented coordinate and are excluded by β2.2. This section needs neither polygon theorem nor boundary straightening.

Center T at 0 and fix its vertices. For each possible owner assignment, restrict to parameters
  (Q,q,A2,b2,A3,b3),
where Q∈O(2) is the square's linear pose, q its center, A_i∈O(2), b_i∈R², and h1=id. A fixed centered reference square is transformed by Q,q. Demand h_i(v_i)∈S, relabeling for the assignment. This bounds |q|≤R+r and |b_i|≤|q|+r+R≤2(R+r) (since |A_i v_i|=R). These vertex constraints are closed by continuity, and the orthogonal groups and bounded boxes are compact. Thus the corner-anchored parameter space is compact. The admissible determinant cases form closed subsets.

Claim: the subset F0 admitting the fractional relaxation is compact. For parameters converging to a limit and feasible functions f_i^(n), take a convergent weak-* subnet in the product of unit balls of L∞(T). Its limit preserves positivity and source sum. Test the target equation against any continuous compactly supported ψ. Because all motions converge uniformly on T, ψ(h_i^(n)x)→ψ(h_i x) uniformly on T. Therefore weak-* convergence plus the uniform bound on f_i^(n) gives convergence of ∫ f_i^(n) ψ∘h_i^(n) to ∫ f_i ψ∘h_i. Also ∫_{S_n} ψ→∫_S ψ by parametrizing the fixed reference square. The resulting identities for all continuous tests imply target equality a.e. The vertex constraints pass to the limit. So F0 is closed in the compact parameter space. The projection of F0 onto motion parameters alone is compact, including the finite union over assignments. If it is empty, the desired impossibility already follows; otherwise call this compact set M0.

All-translation triples are excluded from M0 by the target-only arguments above, and the set of triples with A2=A3=I is closed in the ambient Euclidean parameter norm (matrix entries plus b vectors). Hence M0 has strictly positive distance from it. In particular there exists a uniform η>0 such that ||A2-I||+||A3-I||<η excludes every actual dissection, even if the two centers are very far away and N=C for each nonzero angle. This η is existential, not computed.

For common-fixed-point triples, it is not enough simply to use disjointness from their set: centers may escape to infinity and the set need not be closed. Consider any convergent sequence of such motion parameters h_i^(n) with common fixed points c_n. If c_n has a bounded subsequence, the limiting maps have a common fixed point by continuity, impossible in M0. Otherwise pass to a subsequence with |c_n|→∞ and u_n=c_n/|c_n|→u, a unit vector. Since
  b_i^(n)=(I-A_i^(n))c_n,
the boundedness of b_i^(n) gives A_i u=u in the limit. Orthogonality implies the exact identity
  b_i^(n)·u_n= |b_i^(n)|²/(2|c_n|),
obtained by expanding |c_n-b_i^(n)|²=|A_i^(n)c_n|²=|c_n|².
Thus b_i·u=0. For every x,
  u·h_i(x)=u·x,
because A_i^t u=u. The limiting group preserves an oriented coordinate, so β2.2 excludes it from M0. This argument covers mixed reflections as well as preserving rotations and allows the centers to diverge arbitrarily.

Therefore M0 is disjoint from the closure of the entire common-fixed-point parameter set, and compactness again gives a strictly positive distance. This proves a uniform open exclusion neighborhood of that entire set, not just fixed centers in a bounded ball. Distances here concern the actual affine coefficients in the fixed T coordinate system; no claim is made of a coordinate-invariant angular gap around all groups, or an explicit numerical distance. G8c is an independent explicit bound at the centroid.

## 6. Remaining gaps, next audit and reproducibility

The exact dense-plane classification G6 includes broad infinite-order and noncrystallographic cases. G8–G9 exclude open subsets of those cases, not all of them. No claim that the Hall conditions fail for every remaining motion; a full solution of the fractional problem would still require an analysis of Jordan realization. G7 neither rounds fractional solutions nor gives a universal terminating decision procedure for feasibility across arbitrary real motion parameters. It guarantees a finite certificate for infeasibility of a fixed relaxed instance. Positive-area interfaces are included through I1; no BV/rectifiability claims have been added. For null-boundary, finite-length or piecewise smooth pieces the same results apply (actual indicators a.e.); for finite-perimeter pieces no extra derivative statement is used.

Suggested next task: combine G7's finite cut certificates with explicit parameter bounds G8/G9 and corner-image constraints; on a specified compact algebraic parameter box, seek a strict Hall violation uniform over that box (intersection-area coefficients are continuous in motions for polygonal A,B). A finite cover of such boxes would give a genuine global certificate if attainable. Incorporate α/δ actual partial boundary words later; do not infer all group words act on each cut. First audit G6c's exact module and irrational-ratio criterion (especially mixed crystallographic cases), G7's separation/layer-cake and residual forced wedges, and the escaped-center limit in G9. A further round could develop explicit constants for G9 or a finite parameter-cover implementation; neither was executed here.

Dependencies: integrated I1, I2, I4, I5, I9, I10 at the exact pinned synthesis in header; G9 additionally uses the exact pinned β R1 BETA2.1–2.2 and γ R1 G4a, previously integrated. The module computations, Hall equivalences and explicit moment exclusion are proved here. Standard tools used: basic plane isometries, lattice arithmetic, compactness, Banach–Alaoglu, locally convex separation, layer cake, regularity of Lebesgue measure, finite max-flow/min-cut. No outside novelty claim, no new literature search needed for these self-contained derivations; no Lean proof/build, external theorem build, computation, numerical search, code or independent proof audit performed this round. I6 is only used conditionally to describe the already integrated discrete exclusions, not as a lemma in G7–G9. No worktree or dependency copy created. No changes to α/β/δ or parent branch, previous γ file, polygonal project, CI or root tooling.
