# Curved Dudeney — α round 10: scalar return holonomy, odd boundary circuits, and the affine endpoint polarization

2026-12-04 JST. Independent ordinary mathematical proof report, continued alpha branch.
Pinned handoff: https://github.com/tara-sooo/math/blob/9f5bff4f438697d285e0332874b411fe800a19af/research/dudeney-curved/round-10-synthesis.md (blob 53ee8289ff5ac30cec53bf61abf9da86e6f724a4).

## 0. Main results

A41 — independent audit of δ49–50 and Q6–7. The two variable exterior normal system genuinely works over the smaller rotation-only field in mirror axes. Rational length size projection is full, and the anisotropic pullback argument and zero-defect holonomy argument exclude every finite global linear group at the stated dependencies. Q6 rank <=2, its dependent-column case and radical localization, and Q7 preserving circularity and capped surface classification all pass. No old anisotropic-residual assumption is used in the new theorems below.

A42 — scalar affine holonomy from an arbitrary invariant nonatomic measure. On an actual material component, the sum of the two phase measures gives a positive full-support measure of each intrinsic material arc, preserved by BOTH actual link colors. Measure coordinates give an exact auxiliary affine action on the REAL LINE on every actual material edge, with linear sign minus det M. The scalar holonomy of a boundary circuit fixes its actual measure-coordinate endpoint, so every EVEN-length boundary circuit is scalar identity, and every ODD-length circuit is a scalar reflection. Thus the scalar representation factors through the surface obtained by capping ALL even boundary circuits, whether or not their physical rotation monodromy is identity. For every actual recurrent material component the pure translation subgroup of this scalar holonomy must be nondiscrete (indeed dense in R); a discrete subgroup would give only finitely many actual returns in a bounded coordinate interval. This construction is independent of regularity, physical field, and arc length.

A43 — new topological exclusions and restrictions. In a circular component the material graph is bipartite, by the sign of oriented angle on its fixed-radius material arcs: every link exchanges the signs. Consequently ALL its boundary circuits have even length. Combining A42 with Q7, a rank-zero mixed circular component would give a scalar action of the closed Klein bottle group with orientation-reversing scalar crosscap maps, whose translation subgroup is cyclic, contradiction. Thus EVERY rank-zero material component has preserving linear holonomy, and its capped surface is a closed torus, even when global G is mixed. If a noncircular rank-two component has physical capped surface N_{1,2}, its ORIGINAL material surface must have at least FOUR odd-length boundary circuits. With zero or two such circuits the scalar capped genus-one surface group has only a cyclic translation subgroup, contradiction. If the physical capped surface is closed N3 and every original boundary circuit is even, the scalar character on the three standard crosscaps must be uniform (all + or all -); a mixture forces cyclic translations by the square relation. These are genuine restrictions on actual material graphs and do not use a forbidden anisotropic rank-two form. Odd circuits must visit a triple-contact point in at least one placement; a graph of points with at most one partner per color has only even closed walks. No bound excluding four odd circuits in general has been proved here.

A44 — exact affine endpoint polarization, and all-offset capping of the rank-two component. Write B_Q for the symmetric polar form of Q_C. For ACTUAL endpoint flow w*, and EVERY formal flow w, in centered-h2 coordinates,
    2 B_Q(w*,w) = b·A3 D_C(w).
This is a mixed identity, not just δ31's actual value Q_C(w*)=0. It follows by differentiating ordered shoelace P and summing shared-edge midpoint contributions. In rank-two Q6, D_C kills the radical, so every identity-linear boundary word is affine identity for ALL formal values of b, not just the actual one. All affine cap relations extend as identities in b. Moreover for any b' in the plane the finite material endpoint matching equations have a formal solution: choose one fixed point per boundary circuit (free for identity, unique for a nonidentity rotation), and propagate along its band sides. This gives a linear endpoint-flow map b'→w(b') over the chosen field, with the same polarization. Its class modulo radical independent of choices. No actual Jordan deformation asserted.

A45 — rank-two offset and module constraints. Let a noncircular rank-two component be expressed in any allowed real field F, in particular the smaller F=Q(h,cosθ,sinθ) in mirror axes. Its D_C rank is 1 or 2 (not 0). If rank 2, Q_C=D_C^T R D_C for a nonsingular split binary F-matrix R. The actual nonzero offset b lies on one of the TWO F-defined null lines of A3 R^-1 A3^T, because
    Q_C(w(b'))=(1/4)b'^T A3 R^-1 A3^T b',
    Q_C(w*)=0.
Thus b is F-projective in mirror axes, independent of the physical triangle-side field. If rank 1, Q_C=ell L with D_C=d ell, independent linear forms ell,L; every formal endpoint solution has D_C=0 and Q_C=0, including actual endpoint data. Every identity-linear formal component word has translation vector C_word b with C_word^T image in F A3 d, hence t=(b·A3 d) v_word, v_word∈F². The scalar b·A3 d must be nonzero in the actual configuration. In either rank, all ACTUAL component translations lie in a common nonzero real scalar multiple of F². This is local holonomy, not all global translations. Rank-one case is NOT excluded; no claim the two null directions at rank two violate exterior geometry. The polar identity and endpoint construction provide exact new algebraic tests for the two capped noncircular presentations.

A46 — angular period restriction for circular components. For circular materials use actual continuous angular lifts (rather than arbitrary measure) to form a scalar holonomy. Its preserving real periods reduce modulo 2π to the physical rotation angles of corresponding words, by actual compatible circle centers. For a rank-zero torus component these periods form a free abelian group of rank exactly two with irrational ratio. In the remaining global preserving rank-one-with-torsion branch, or mixed global infinite dihedral branch, its intersection with 2π Z is nonzero. Thus a closed material word with actual affine identity necessarily has NONZERO real angular winding, and the angular-period group is a rank-two free additive module with a primitive generator that is a rational multiple of 2π (an integral multiple in the torsion-free case). This is an exact obstruction to angular models with only one real rotation period or with no winding. It does not put a full circle in any single physical piece or placement, since the developed angle may travel through different material centers.

No complete exclusion of N1,2 with >=4 odd circuits, closed N3, or all-preserving torus circular components. No whole infinite-order family eliminated by assuming field incompatibility. Finite global H exclusion is an independent audit of inherited δ50, not a new original claim. No complete three-piece impossibility, new whole unlabelled topology pair, or actual T/S construction. Ordinary proofs pending integration audit; no numerical search, Lean build, literature priority claim or new external theorem build.

## 1. Model, exact sources, and scope

T equilateral side 2, S square side a=3^(1/4), h=sqrt(3)=a². Three closed Jordan disks with exact closed covers and disjoint interiors in both placements; h1=id, h2 preserving nonidentity rotation, h3 arbitrary. Center origin at h2's rotation center when writing h3(x)=A3 x+b. G actual affine isometry group, H linear image, V pure translations. F any real field containing h and all motion linear matrix entries in a chosen proper orthonormal Cartesian frame. In mixed mirror eigenaxes F_rot=Q(h,cosθ,sinθ) suffices; K physical field in triangle-side axes may be larger. Distinguish component affine holonomy L_C from global G and actual translation module from closure or rational span.

Inherited I1–I3: equal area even Osgood boundaries, unique source corner/full wedge per piece, finite embedded original boundary graphs. L6 finite seed-generated recurrent core plus selected straight material and whole-matched complementary arcs. A14 finite compact nondegenerate phase omega-support, contained ray, every tail dense, Z nonlocally-straight locus. A18 local property propagation, A22 invariant nonatomic full-support measures, actual bounded return gaps and finite IET in measure coordinates. A24 local noncircular translation closure dense; finite local linear group rank_Z>=4. A27 refinement by individual projected support frontiers and circular changes: each material component covered exactly by each assigned ray; circular iff common affine center after refinement. A37 universal cut graph including finite seed-path vertices; actual intrinsic first-return subgroup (ignore phase) equals full formal holonomy, including parity. We use exact graph/actual containment and, where needed, A37's established group equality, not re-prove all its jump/coset lemmas. A39 physical ribbon boundary circuits track actual endpoints, identity-linear boundary maps actual identity, hence actual affine cap representation. A40 rank-zero noncircular impossible, general rank and finite local holonomy bounds. A32 D_C identically zero implies common center. Q6/Q7 rank and classification audited below.

Read actual alpha R9 at current branch blob fd2a900752508cc1ba8d9a6511bea49c40ff27f6, pin https://github.com/tara-sooo/math/blob/ff963363327d3b112a38b617fbfdee947c66785a/research/dudeney-curved/alpha/round-09.md. Read actual delta R9 §§3–4 at https://github.com/tara-sooo/math/blob/702d360d3b9b874a1329d78c265b706e43ae42c0/research/dudeney-curved/delta/round-09.md (blob 50fc497ee15d48f6257cec9eb5dcbb0c5825b526), and full pinned R10 synthesis Q1/Q4/Q6/Q7. Use earlier A36 independent δ42–44 audit and A31 δ36 winding audit. No fresh full rederivation of L6 or γ arithmetic and β Hall results not used in new proofs.

Prior external polygon theorem I6 (kanicoro0 v1.0.0 arbitraryScale, source and reported axiom log inspected in earlier integration, not independently built) enters J3 forcing a nonempty infinite simple actual residual ray from a hypothetical T/S solution. The conditional material component/flow theorems themselves do not apply that external theorem to signed virtual paths. No new literature search.

## 2. A41 — independent audit of δ49–50, Q6 and Q7

### 2.1 Two-variable exterior normals and rational size freedom

Use inherited δ29 finite material system, over F in arbitrary proper orthonormal frame. Noncore selected straight material has independent scalar subdivisions in each placement and common intrinsic normal; free whole-matched material replaced by a single chord in each placement. Scalar length equations rational homogeneous, normal vector equations F-linear homogeneous, independent. Internal paired scalar lengths equal and normal vectors opposite after motion. Core flow equations at material arc A and shared elementary edge e:A→B:
    sum_e w_{A,e}=0,    w_{B,e}=−M_{BA,e} w_{A,e}.
M actual linear link. w source intrinsic normal-displacement, target negative intrinsic normal-displacement. Q_C=sum P(source intrinsic order)−P(target intrinsic order), P(v)=1/2 sum_(j<k)det(v_j,v_k); D_C=sum source w on owner3. Total W direct sum, D=sum D_C, Q=sum Q_C. Reflection traversal sign and det A_i cancel in intrinsic target order, checked A36.

Let variable triangle normal p and its rotations R120^j p, variable square normal q and J^j q, not constrained unit. Rotations defined over F since h∈F. Actual real p,q nonzero; linear solution space over F extends to real one, so there is F solution with both nonzero (avoid two proper subspaces). This remains valid when F omits actual triangle and square direction coordinates, precisely the point of δ49. No scalar length choice depends on these normal variables.

Projected rational length solution space on (b_T,s_S) contains actual (2,a), irrational ratio, so full dimension two. Choose rational length basis l_T,l_S projecting to (1,0),(0,1). Actual positive lengths used only for this rank; formal negative/zero lengths allowed. Internal and exterior cancellation separately gives sum ν_i=sum A_iν_i=0 and same for U_i from core. Since A2−I invertible, only closure ν3+D=0. Integrate closed face increments on original finite plane graph, opposite chords cancel, collapse core paths to chords and subtract P, congruent base chains after reflection correction. This gives for every signed closed assignment:
    Q(w)=h ||p||² b_T²/4 − ||q||² s_S².
No claim formal signed chains are embedded; no wild-boundary area integral.

Fix allowable nonzero F normal pair and these length bases, C=[c_T c_S] the F defect matrix, B(z)=h||p||² z_1²/4−||q||² z_2². For all w,z with C z+D(w)=0,
    Q(w)=B(z).                                         (2.1)
If ratio h||p||²/||q||² nonsquare F, B anisotropic. C singular would give nonzero size kernel w=0 contradicting anisotropy, hence C invertible. Then Q is pullback of B by −C^-1 D on whole W. Every component rank even (δ47; invariant-line splitting off-diagonal blocks in reducible case, surface formula in irreducible case); any nonzero rank-one D_C gives rank-one Q_C impossible; rank-two D_C gives rank-two indefinite quotient that splits over F by δ43, contrary anisotropy. Hence D=0. This verifies δ49 universal nonsquare test, independently of actual component Q_C values. If F admits real embedding h→−h, any such ratio maps to negative (nonzero sums of squares stay positive), so D=0.

### 2.2 δ50 finite global linear groups

When D_C=0, for every formal identity-linear closed material walk g(x)=x+t, fixed-vector incidence flow w(r) for arbitrary r∈F² gives r·t=−b·A3 D_C(w(r)) by A29 dot telescope. Thus t=0, affine component holonomy injects into H. If H finite, every root return belongs to finite orbit, impossible distinct infinite actual ray required by J3/I6. For mixed finite rotations choose mirror eigenaxes, F_rot totally real cyclotomic subfield, negative-h embedding exists by extending embedding of Q(h) to real cyclotomic field (all embeddings real). Actual exterior normals variable, so no requirement mirror angle relative T belong to F_rot. Hence D=0 even in old exceptional physical mirror fields. All-preserving finite similarly. Degenerate mixed with preserving map pure translation v, reversing map Cx+b: translations generated by v,Cv,(I+C)b by rewriting, rank<=3, excluded A16/A24, finite H prevents circular recurrence. All translations prior exclusions. Audit passes; no new independent external polygon theorem build. Finite global H archived.

### 2.3 Q6 rank bound, all three matrix cases

No anisotropy premise now, B nondegenerate real signature(1,1). In (2.1):

rank C2: solve z=−C^-1 D(w) for every w, Q=B pullback. Rank Q<=2; if rank2 then D rank2 and rad Q=ker D, indefinite split by δ43. If D rank1 then Q rank0 by even rank.

rank C0: w=0 every z closes, B nonzero, contradiction.

rank C1: choose u nonzero in ker C. w=0 gives B(u)=0; polar orthogonal line of u is ker C (nondegenerate binary). If D(w)∈im C, solve C z=−D(w). Vary z+t u for every t; B constant forces polar B(z,u)=0, z∈ker C, hence D(w)=0. Thus im D∩im C=0, rank D<=1. For w∈ker D choose z=0, Q zero on this hyperplane if D rank1. Factor Q=ell L over F (ell scalar linear form of D), rank<=2; rank2 iff ell,L independent, split indefinite; rank1 excluded even rank. If D=0, Q=0. This correctly uses (2.1) only where closure solved, not all w in rankC1 case.

Therefore total Q rank0 or rank2 split indefinite, and if rank2 then D(rad Q)=0 in either case. At most one component Q_C nonzero by direct sum and even ranks. For each rank-zero component in rank2 situation D_C=0. No implication Q=0 => D=0 in general mixed case. Audit passes.

### 2.4 Q7 classification

All-preserving global motions: J on each incidence preserves W and Q, D(Jw)=J D(w), so D nonzero ⇒rank2. Q6 rankC1 impossible; rankC2 gives rank2 indefinite Q. J descends to radical quotient, square −I, preserves form; nonzero Q(v) gives independent orthogonal equal-valued v,Jv, impossible signature(1,1). Thus D=0,Q=0, all components circular by A32/δ52. No finite-order assumption, no new field condition.

Rank-zero component circular by A40 (actual affine caps, rank formula). Compatible centers by A27. Every boundary circuit fixes its tracked actual endpoint by A39 and also root center, two distinct points since radius>0. Its linear preserving map therefore identity. Cap all boundaries. Infinite orbit implies H_C infinite (common center injects into H_C). Rank formula gives closed orientable genus1 if preserving, closed nonorientable genus2 if mixed. Q7b passes; A43 below eliminates the latter.

Noncircular component by A40 rank>=2, Q6 unique such C0 rank2 split, others rank0 circular D_C=0. Its linear holonomy cannot be preserving (same determinant-sign-gauged J complex structure on Q_C), cannot be mixed real-reducible (A40 rank>=4), hence mixed irreducible. General rank formula gives g+k=3 with g nonorientable genus, k nonidentity-linear boundaries, k≠1 (crosscap squares linearly identity, product boundary rotations identity). So physical capped surface N1,2 or closed N3, actual representation factors by A39. N1,2 generated by crosscap and one nontrivial boundary rotation; N3 by three reversing maps with square product identity. These facts do NOT make crosscap generators actual isolated return maps. New arguments below use actual scalar and vector data to strengthen this classification.

## 3. A42 — scalar affine line holonomy from actual invariant measures

### 3.1 A single measure on projected material arcs, both colors

Fix one assigned simple actual ray of component C, with finite phase support Kappa. Use invariant nonatomic full-support probability μ on Kappa from A22, for the next-color forward partial map T0. On intrinsic circles forget phase and take measure λ=sum of the two phase measures on their projected support. It is finite, nonatomic, and positive on every nondegenerate relative open subarc of projected support: every such interval has some open phase lift by finite interval supports and projected tail density. More explicitly the projection of full-support μ has full support on the projected compact set.

For a used-color ordinary link f:A→B, consider a Borel subset E in its open branch (on A). With color c, the phase c part transports forward to phase 1-c on B; the phase 1-c part transports by inverse to phase c on B. μ invariance and the actual forward/inverse local bijections imply equality of the respective masses, after intersecting with phase supports (membership equivalent on actual branch). Summing gives λ(f(E))=λ(E). Finite exceptional endpoints have zero mass. Thus λ preserves each actual link on core interiors, NOT merely the alternating two-step map. This step works even if the two projected phase supports overlap, and does not require ergodicity or physical length.

On each proper compact material arc A, choose intrinsic positive linear order and coordinate
    t_A(x)=λ([start_A,x]).
It is a continuous strictly increasing homeomorphism to [0,l_A], l_A>0, by nonatomicity/full support. For each actual shared elementary subarc, its map f has intrinsic order sign s_e=−det M_e (opposite physical positive face order, reflection correction). Since λ measures transported exactly,
    t_B(f(x)) = s_e t_A(x)+c_e                         (3.1)
on entire paired compact subarc, with real constant c_e. Extension to endpoints by continuity. Define an affine isometry of the REAL LINE
    k_e(t)=s_e t+c_e
for every directed material edge; opposite orientation gives inverse. This is an auxiliary scalar representation of the graph fundamental group. It is not claimed to factor through the physical affine group or to have coefficients in F. Distinct formal words with same physical affine motion might act differently on scalar coordinate outside their actual domains. We keep the graph group and the scalar action distinct.

An actual ordinary return segment to root material arc A has scalar coordinate transported by the composition of these k_e, since every intermediate coordinate is the same value regardless which incident color is next. Thus actual return positions on A lie in one orbit of scalar holonomy L_C^sc⊂Isom(R). Projected tail dense A and simple, infinitely many distinct coordinate values in bounded interval. The preserving subgroup of an affine isometry group of R consists of translations; denote its additive subgroup P_C⊂R. If P_C is discrete (including zero), any orbit under full group is at most two translates of that discrete subgroup, because reversing coset at most one. Intersection with bounded interval finite. Contradiction. Hence
    P_C is nondiscrete, and therefore dense in R.       (3.2)
Elementary fact: a nondiscrete additive subgroup has nonzero arbitrarily small elements, whose integer multiples approximate every real number. In particular P_C cannot be cyclic or generated by zero/one real number. This requirement holds for EVERY recurrent material component, circular or not, arbitrary physical H, and any full-support phase invariant measure. It does not assume all scalar words admissible.

### 3.2 Boundary circuits and scalar cap

Use δ42/A39 ordered ribbon surface: at disk A, attachment intervals in source intrinsic increasing order then target intrinsic decreasing order. Each gap of disk boundary corresponds to a common actual intrinsic endpoint of adjacent elementary subarcs; at material start/end switches same endpoint. On either free band side actual f matches endpoints by order sign −det M, exactly ribbon gluing. Therefore each boundary circuit transports actual t_A endpoints by the maps k_e (same proof as A39 physical endpoint tracking). On its return the scalar map fixes that scalar endpoint.

Let length of circuit be number of band traversals, counting multiplicities; parity character χ is (−1)^length. Linear physical monodromy of boundary preserving because orientation character of collar +. Scalar linear sign product s_e=χ times physical det =χ on boundary. Hence
    even boundary => scalar map identity;
    odd boundary => scalar map a genuine reflection in a point.
                                                               (3.3)
The parity is independent of choices of root or conjugating graph paths. In particular capping ALL even boundaries extends the scalar representation to the capped surface fundamental group. Unlike physical cap of Q7, this includes even boundaries with nonidentity physical rotation. Conversely an odd boundary scalar reflection cannot be capped in the scalar representation. These conclusions require actual measure-coordinate endpoint match, not just abstract linear graph pairing.

There is also a relative local-system description: transport sign s_e on band gives rank-one system σ=χ·o, where o=det M. Assign the coordinate t_A to both source and target attachment intervals, constant common endpoint on disk gaps; choose any continuous extension into disk. The differential of coordinate in local system glues across bands because (3.1), is zero on free band sides. Thus a relative scalar cocycle has zero along boundary. We need no analytic integration along actual wild curves: affine maps and endpoint tracking already establish (3.1)–(3.3), and all subsequent group relations use them directly.

## 4. A43 — topological restrictions from scalar holonomy

### 4.1 Circular components have even parity holonomy

In a circular component after A27 circular refinement, each material arc lies on a circle of same positive radius r with compatible center c_A, transported by every actual edge affine f. It is proper arc (distinct endpoints, cannot be full circle because intrinsic proper Jordan interval injective). Choose continuous angle lift θ_A along it, strictly monotone in intrinsic order; let ε_A=+1 if increasing, −1 if decreasing. Under f angle relative to transported center changes with physical orientation sign det M. Its intrinsic order sign is −det M. Thus ε_B times order sign equals det M times ε_A, i.e.
    ε_B=−ε_A
on every material edge, regardless determinant. Consequently material graph bipartite and EVERY closed graph walk has even length, χ trivial. This is an intrinsic signed circular-material assertion, not just center graph pairing, and does not imply exterior boundary contains any full circle. It holds for all circular components including possible rank2 circular one.

In particular scalar character on such component is exactly physical orientation character o. All boundary circuits even and scalar identity. Physical boundaries also all affine identity as Q7b explains (fix both center and radius endpoint), so both cap all.

### 4.2 Rank-zero mixed circular component impossible

By A40/Q7, every rank-zero component circular and capped surface closed torus if preserving, closed Klein bottle N2 if mixed. Suppose latter. By §4.1 scalar action factors through Klein bottle group with standard crosscaps a,b both orientation-reversing. Since scalar character=o, their scalar maps R_a,R_b are reflections of real line, squares identity. Group generated by two line reflections has pure translations generated by one difference of their centers times2 (if equal, zero); all preserving words powers of R_a R_b, so cyclic discrete. Contradiction (3.2). Thus
    Every rank-zero recurrent component has PRESERVING holonomy.
                                                               (4.1)
And its capped surface is a closed torus. This strengthens Q7b without any field premise or regularity. It applies even to mixed global G, so if unique noncircular rank2 component exists all other circular components are preserving torus components, not Klein bottle ones. If global Q=0, all components preserving torus. It does not say all circular components have rank0, nor rule out mixed rank2 circular N3. The latter has two independent line reflection differences available.

### 4.3 Noncircular N1,2 requires at least four odd boundary circuits

Assume unique noncircular rank2 component C0 from Q7. Original material surface nonorientable genus g=1 or3. Let q_odd be number of its original boundary circuits of odd band-traversal length. By (3.3), cap all even circuits for scalar representation; resulting surface N_{g,q_odd}, interpreting q=0 as closed. Relation of surface group standard:
    a_1² ... a_g² c_1 ... c_q = 1,
where a_i crosscaps, c_j retained boundary loops. Scalar images of c_j are reflections (their based versions conjugate actual fixed-point reflections); crosscap scalar maps may have either sign, since χ need not trivial. Taking scalar orientation sign of relation shows q_odd even. No assumption retained scalar boundaries same as retained PHYSICAL boundaries.

If physical capped surface N1,2, original genus g=1. Suppose q_odd=0: scalar image factors through projective-plane π1=<a|a²=1>, finite. Impossible (3.2).

If q_odd=2, scalar image generated by crosscap map A and two boundary reflections R1,R2, relation A² R1 R2=id. If A reversing, it is a line reflection, square id, hence R1=R2. Generated by at most two reflections, translations cyclic. If A preserving, translation by t, then R1 R2 translation by −2t. Every word reduces to translation generated by t and difference of reflection offsets, followed by R1^ε, so translations generated by t alone. Again discrete. Both contradict (3.2). Therefore
    physical cap N1,2 => q_odd >=4.                     (4.2)
This is stronger than existence of a reversing physical return or nonzero glide; it is a restriction on the actual ordered graph's original boundary cycles, not just the abstract physical group. In particular at least four original material boundary circuits remain after capping all scalar-even ones. Since physical cap has only two retained boundaries, at least two of the odd circuits have identity physical linear monodromy and actual physical affine identity. They act as reflections in auxiliary scalar line action. No contradiction between those statements: a formal word acting trivially on plane need not have an actual nonempty return domain, and scalar representation not assumed to factor through physical G.

### 4.4 Closed N3 with no odd boundaries: scalar crosscap sign restriction

Suppose physical cap closed N3 and q_odd=0. Scalar cap also closed N3, presentation with three crosscaps A1,A2,A3 and relation A1² A2² A3²=id. If scalar signs mixed:

- exactly one translation (positive sign), two reflections: relation forces translation square zero, so that translation identity; two reflections generate cyclic translations;
- exactly two translations t1,t2 and one reflection: relation gives 2(t1+t2)=0, so translations opposite. Group generated by one translation and one reflection has cyclic translations (reflection conjugates translation to its negative).

Both impossible by (3.2). Thus in ANY standard such crosscap presentation, scalar signs must all positive or all negative. For the former σ trivial; for latter σ equals orientation character o since all crosscaps generate and o sends each to −. Since σ=χ o, necessary parity character on this capped surface is χ=o or χ=1 respectively. Here χ extends because all boundaries even. If q_odd>0, this argument does not apply to closed scalar cap; retained scalar boundaries may supply extra independent periods. No proof excludes all N3 cases.

### 4.5 Odd circuits encounter triple contacts

For each boundary circuit use A39 actual intrinsic endpoint walk with edges colored source or target. Its vertices are occurrences (piece label, intrinsic point), not just physical point; edges always between different labels. Along a gap assigned endpoint unchanged. If along that circuit every used placement contact had at most two incident owners, each occurrence would have at most one possible partner per used color (ordinary or endpoint). In the finite subgraph of occurrences and colored edges visited by the circuit, every vertex has degree<=2 with at most one edge of each color (parallel different-color edges allowed). Its components are paths or even cycles (cycle colors alternate), hence every closed walk even length. Contradiction for odd circuit. Thus every odd circuit uses an endpoint where a placement has triple contact. All such occurrences in original M; this is valid even at singular endpoints, since endpoint pairing is actual. More precisely if a triple point is present but only one of its two possible partner edges used at each occurrence, still no odd cycle in that subgraph; an odd circuit requires some actual occurrence with two different partners of same color in its visited subgraph.

Material arcs split at original M, so a marked occurrence on a boundary circuit corresponds to one of at most two material end gaps in that intrinsic circle (each side of point can have at most one material arc). Thus (4.2) requires at least two distinct marked occurrences on odd circuits, each associated to triple contacts in some placement. No claim four distinct geometric triple points; multiple circuits may use different germs at one point. Current topology counts alone have not excluded four odd circuits, because core endpoints and repeated labels may meet the finite triple-contact set in multiple ways. This is a concrete target for further original seam-graph enumeration.

## 5. A44 — polarization of the actual endpoint flow

### 5.1 Exact mixed identity

Fix a material component C. For any vertex A, list incidence vectors in cyclic order S increasing followed by T decreasing, as δ42. With actual endpoint coordinates, assign to each disk gap its actual intrinsic point x. If one follows the attachment interval in that cyclic order, actual w* is
    w*_{A,e}=J^-1(x_end−x_start).
For source this is intrinsic normal increment; for target decreasing it is minus intrinsic normal increment, exactly convention. All consecutive gap endpoints match, so w* is a closed polygon increment list at each disk. No need to define polygon as embedded.

Let B_Q(v,w)=(Q_C(v+w)−Q_C(v)−Q_C(w))/2 be symmetric polar form. For any closed increment list v_j with polygon vertices y_j (y_k=y_0), and any test closed increments w_j, derivative of P at v is
    d/ds|_(s=0) P(v+s w)
      = sum_j det((y_(j−1)+y_j)/2, w_j).                (5.1)
Proof: write P=1/2 sum det(y_(j−1),y_j), choose cumulative variation z_j with z_j−z_(j−1)=w_j, z_k=z_0. Differentiate and use telescoping
    sum [det(y_j,z_j)−det(y_(j−1),z_(j−1))]=0
to replace terms det(z_(j−1),v_j) by det(y_j,w_j). Then (5.1). Equivalently differentiate the pair sum directly. Initial y_0 arbitrary since sum w=0.

For actual disk list y_j=J^-1 x_j. Since det(J^-1 x,w)=x·w, disk contribution to derivative 2B_Q(w*,w) is sum over incidences of intrinsic endpoint midpoint xbar_A,e dotted with w_A,e. Across an actual paired edge f(x)=M x+t, midpoint at B equals M xbar_A+ t (orientation of endpoint order irrelevant to midpoint). w_B,e=−M w_A,e. Sum the two contributions:
    xbar_A·w_A + (M xbar_A+t)·(−M w_A)
        = −t·M w_A.                                   (5.2)
Source t=0. Target edge owner i→j has t=A_j^-1(b_i−b_j), M=A_j^-1 A_i, so contribution
    −(b_i−b_j)·A_i w_A.
Sum over target edges: equals −sum_i b_i·A_i (sum target incidences on owner i). Vertex balances replace target sums by negatives of source sums. Center h2, b1=b2=0,b3=b, yielding
    2 B_Q(w*,w)= b·A3 D_C(w).                          (5.3)
This is exact for ALL real formal flows w, and F flows in particular. It does not use actual ray order, Q rank, or field condition, only actual endpoint congruence and ordered material lists. Setting w=w* recovers δ31 Q_C(w*)=1/2 b·A3 D_C(w*), sign check. δ36 gives Q_C(w*)=0 separately even wild, so b·A3D_C(w*)=0. For w in rad Q_C, (5.3) gives scalar b·A3D_C(w)=0, strengthening the earlier boundary-specific proof A39. No assertion full D(rad)=0 without Q6.

### 5.2 Every identity-linear boundary word is identity for all offsets in rank2 Q6

Assume global Q rank2. Q6 D(rad Q)=0, hence for each component D_C(rad Q_C)=0. For a physical boundary circuit with identity linear monodromy, its fixed-vector coefficient flows for any r∈F² are boundary homology cycles, hence in rad Q_C by δ42. The formal word in variable offset b' has map x↦x+C_word b' (fixed linear parts, h2 centered, no other offsets); A29 gives C_word^T r=−A3 D_C(w(r))=0. Taking coordinate basis implies C_word=0 identically. Thus
    each identity-linear boundary word is affine identity
    for EVERY formal b', not merely actual b.          (5.4)
This extends A39 actual capping to a whole affine parameter family. It does not require those varied b' yield real dissections. Nonidentity-linear boundary word preserving rotation has unique fixed point for any b' (I−M invertible); these rotation fixed points depend F-linearly on b'. Therefore original component affine representation, evaluated formally with arbitrary b', factors through the SAME physical capped surface group. For N3 relation a1²a2²a3²=id holds as a coefficient matrix identity for all b'; for N1,2 relation a1² c1 c2=id also holds for all b'. No claim each crosscap generator is an actual first-return word.

### 5.3 Formal endpoint solution for every offset

Use finite ribbon graph, gap set at each vertex, one abstract unknown point x_g∈R² per gap. A disk gap is shared endpoint of its two adjacent attachment intervals; at color switch this identifies material endpoint. Each gap incident to exactly two longitudinal band sides (one from each adjacent interval). The graph of gaps and these side identifications is disjoint union of boundary circuits of ribbon surface. Along band side require
    x_{g'}=f_{BA,b'}(x_g),
where f identity source or A_j^-1 A_i x+A_j^-1(1_i3−1_j3)b' target; inverse on reverse. This finite affine equation system can be solved separately on every boundary circuit. If monodromy identity linear, (5.4) says full word identity for every b', so root value free (choose 0). If nonidentity rotation, unique root fixed point (I−M)^-1 C_word b'. Propagate along circuit. All these root choices and coordinates F-linear in b', with no need actual endpoints distinct or real curves embedded. Multiple gaps may correspond to the SAME original physical intrinsic point in actual data; we do NOT impose any extra equality between different circuits, because the formal vector flow system requires only elementary paired increments and material closure. Actual data satisfy this weaker system. No assertion full original point synchronization or genuine dissection deformation.

Define w(b') at each attachment interval to be J^-1 difference of the two assigned gap positions along cyclic order. Vertex sum zero by telescoping. Across band paired interval orientation sign −det M, difference at B equals (−det M)M difference at A, so J^-1 transport gives w_B=−M w_A as required (J^-1 M=(det M)M J^-1). Thus w(b')∈W_C, linearly depending on b' over F. Endpoint solution w* at actual b is another solution of the same gap equations. The computation (5.1)–(5.3) uses only these gap equations, so
    2 B_Q(w(b'),w)= b'·A3 D_C(w)                       (5.5)
for every w. In particular for actual b difference w*−w(b) in rad Q_C; same for any choices of free gap root points. The quotient class is uniquely determined by b', and the rank of the quotient map b'→[w(b')] equals rank D_C (by nondegeneracy of quotient pairing). This is a finite affine-coordinate realization of the dual defect map, not a geometric deformation.

The result uses Q6 rank2 only to force (5.4) and hence solve for arbitrary b'. Formula (5.3) for actual data holds unconditionally, including rank0. In rank0 it implies b·A3 D_C=0 for every w; this need not imply D_C=0 as b is only one actual vector. Do not resurrect the former anisotropic residual or assume rank0 Q always gives zero D.

## 6. A45 — exact offset directions and local translation modules

Suppose C0 noncircular rank2 by Q7. Work over any F as §1. By A32/A24 D_C0 nonzero, since zero map would give translation-free common-center group. Also actual b≠0, otherwise all relative motions fix h2 center, prior I4. Write D=D_C0, Q=Q_C0, w(b') as above. Q6 D(rad Q)=0. δ36 Q(w*)=0 separately even wild. Consider its two possible D ranks.

### 6.1 rank D=2

Then D induces an isomorphism W/rad Q→F², since quotient dimension2. There is a unique symmetric nonsingular F matrix R such that
    Q(w)=D(w)^T R D(w).
It is split indefinite over F by Q6/δ43. Use (5.5) and D surjective:
    2 R D(w(b'))=A3^T b',
    D(w(b'))=(1/2) R^-1 A3^T b',
    Q(w(b'))=(1/4)b'^T A3 R^-1 A3^T b'.                 (6.1)
These equalities are also valid over real extension. Actual w* congruent modulo radical to w(b), thus last expression zero at actual b. Nondegenerate split binary form A3 R^-1 A3^T has exactly two isotropic real lines, both F-defined: choose F isotropic basis of R or use congruence/inversion (if v null for R then Rv null for R^-1). Therefore
    b is a nonzero real multiple of one of two specific
    nonzero F-vectors determined by the finite material system. (6.2)
Moreover D(w*)≠0 by first formula and b≠0, and b perpendicular to A3D(w*) as (5.3) predicts. This is stronger than the old δ31 projective field obstruction in anisotropic residual: here form is split, no impossibility assumed, and null lines in F itself.

Apply in mixed reflection eigenaxes F_rot=Q(h,c,s) (c=cosθ,s=sinθ). This field does not include the physical mirror orientation or actual b by definition. The affine offset direction MUST be F_rot-projective, with two explicitly computable candidate lines for a fixed ordered component. Its norm not determined, and no theorem says either line incompatible with T/S corner geometry. For each formal identity-linear word its translation t=C_word b, C_word has F entries; thus actual component translation subgroup lies in λ F² for single real λ≠0 (choose b=λ b0,b0∈F²). This is actual module containment, not equality with F² or span closure.

### 6.2 rank D=1

Q6 rankC2 exterior matrix would give Q=B pullback of rank at most1, then even rank forces 0. Thus rankC1 in (2.1) for any allowable fixed nonzero exterior normals and length bases. In Q6's rankC1 proof, choose nonzero d∈F² spanning im D, write D=d ell with nonzero F-linear ell. Q vanishes on ker ell and has rank2, so
    Q(w)=ell(w) L(w)
with F-linear L independent of ell. Polarization:
    2B_Q(v,w)=ell(v)L(w)+L(v)ell(w).
Comparing (5.5) gives
    ell(w(b'))=0,  L(w(b'))=b'·A3 d,
since ell,L independent. In particular
    D(w(b'))=0, Q(w(b'))=0 for every b',
    D(w*)=0.                                          (6.3)
But D as a MAP nonzero. The actual endpoint data may be nonradical; indeed if actual scalar b·A3d≠0, L(w*)≠0. This distinction is important: actual zero defect is not A32's hypothesis D identically zero and does not give circularity.

For any formal closed identity-linear word x↦x+C_word b' in component, fixed-vector flow construction A29 gives
    C_word^T r=−A3 d ell(w(r)) for all r∈F².
Hence image C_word^T⊂F A3d, i.e. C_word=v_word (A3d)^T for some v_word∈F² (sign absorbed). Consequently all translations of component affine holonomy at actual b are
    t_word=(b·A3 d) v_word.                            (6.4)
Actual scalar b·A3d nonzero: if zero all pure translations trivial, contradiction A24 noncircular dense translation closure. Thus local actual translations lie in λ F² with common λ=b·A3d≠0. No restriction forcing b itself F-projective in this rank-one case; component translation coefficients share a common right factor, and scale depends only on one scalar projection of b. Along offset kernel (A3d)^⊥ all component pure translations vanish formally, and component affine image then has common center if infinite; this is formal parameter specialization, not a genuine dissection.

### 6.3 Application to exact return groups, limits

By A37 the actual intrinsic first-return generated affine group on any universal-cut material arc equals component formal holonomy; at least inclusion suffices for (6.2)/(6.4). Thus these same module conditions apply to every local group in corresponding based coordinates (conjugate by actual linear F transports on other roots). In mixed infinite case F_rot number field when c,s algebraic; the local pure translation group lies in scalar multiple of the finite-dimensional Q-vector space F_rot². This is compatible with dense translations and does NOT contradict finite rank>=4 conditions from earlier finite H. It does not bound actual denominators, finite generation as Z-module for infinite H, or imply global V containment if component proper subgroup. In rank2, projective offset restriction may be checked against γ's exact Laurent module and exterior flag constraints, not merely field closure. Rank1 remains a different unresolved alternative, with actual zero D but nonzero formal D and one-dimensional offset dependence.

## 7. A46 — real angular periods on circular torus components

This is a further necessary condition, independent of A45 noncircular case. Fix a circular component, compatible centers c_A and common radius r>0, proper arcs. Choose continuous real angles θ_A along each A, in standard physical axes. For each edge f with linear M, on its paired arc
    θ_B(f(x)) = det(M) θ_A(x)+κ_e
with constant real κ_e (since angle modulo 2π relation and connected interval, unique real lift offset). This is an affine line map with scalar sign det M. Opposite edge gives inverse. Since graph bipartite by §4.1, one can equivalently use increasing coordinates ε_A θ_A (sign and additive origin choices), whose edge sign is −det M, as in A42. So actual return positions in angular coordinates are in a line affine holonomy orbit, and its preserving period subgroup nondiscrete by §3.1. Boundary circuits identity in this scalar action: actual angle endpoints tracked, boundary det+ and fixed coordinate. Thus all physical and angular holonomy factor through fully capped surface. This does not depend on arbitrary invariant measure; circular arclength itself is preserved along edges and gives this angular measure.

For rank-zero component A43 now implies preserving holonomy and torus cap. Its angular line holonomy consists only of translations, generated by two periods p,q from two torus fundamental generators. Nondiscreteness forces p,q nonzero with irrational ratio; hence P=Zp+Zq free rank2 (dense). For each closed word its angle period reduced modulo 2π is the physical rotation angle about root compatible center, from the same compositions of actual affine edge maps and angle offsets. Thus image of P in R/(2π Z) is exactly physical root rotation subgroup (affine injects into linear by common center). In remaining global all-preserving infinite case H has free rank1 and finite torsion by K3/G16 (inherited); in mixed infinite case preserving linear subgroup cyclic generated by ζ, hence same rank1 without torsion. A subgroup of either has Q-rank<=1. Our circular component's physical H_C infinite by actual orbit, so its rank exactly1 with possible finite torsion. Therefore the reduction map P→H_C has nonzero kernel:
    P ∩ (2π Z) = 2π k Z, k positive integer.           (7.1)
Proof: two integer generators with images of Q-rank1 give nonzero integer combination of images torsion, multiply by torsion order to kill; corresponding real period nonzero since irrational ratio. The kernel is a rank-one subgroup of cyclic 2π Z, as stated. If H_C torsion-free then this kernel is primitive in P (quotient torsion-free); choose integer basis (2πk, p0). If H_C has torsion t>1 then generator 2πk may not be primitive; choose primitive period 2πk/t (necessarily real number with that value) and a second period p0, with torsion t in quotient. More generally choose Smith normal form of rank-one subgroup of Z²; first basis generator times t=2πk. Thus the phrase "period group has a basis generator integral 2π multiple" is valid only in torsion-free case; with torsion it has a primitive rational multiple of 2π and its t-th multiple is nonzero integral winding.

There exists formal closed graph word giving nonzero period 2πk and actual affine identity. This follows from P being image of capped graph π1 under angular representation, and center-fixing affine holonomy with identity rotation is identity. It does not assert this word is an admissible single return (actual same-state return with angle displacement 2πk would not fit inside a proper arc). It gives an exact necessary winding condition on angular exchange/center graph models. A developed angular loop may traverse many material arcs at different centers, so (7.1) does NOT produce full circle contained in one physical boundary union and is not contradicted directly by δ16/21. Need further actual geometry to rule out winding; no uniform lower bound on number of centers or complete angular E7 elimination here.

For possible mixed rank2 circular component, all physical boundaries identity and cap N3 (rank formula g3,k0); graph bipartite and scalar character=o; three crosscap line reflections can generate two independent periods. Thus A43's Klein bottle obstruction does not automatically extend to N3. No counterexample actual T/S claimed.

## 8. Remaining work, audit targets, and verification

- A41 central independent audit δ49–50, Q6 rank cases, Q7 circularity/cap classification passes. Critical: both exterior normals variable over smaller F, rational scalar projection full, dependent C1 closure only when D intersects im C, even rank, D(rad)=0 at rank2. Inherited δ47–48/δ42–44 checked in prior A36; not a full independent rebuild of every historical L6/δ29 lemma or I6 external theorem. Finite global H closed; no renewed finite-order search.
- A42 scalar holonomy is from projected sum of phase measures, both ordinary colors preserve it by forward/inverse phase transport. It is an affine line action of material graph group, not necessarily quotient of actual physical group. Even boundary scalar identity by endpoint tracking; cap all even boundaries regardless physical monodromy. Nondiscrete scalar pure translations required by actual distinct bounded root visits. Audit exact phase/measure transport and ordinary endpoint continuity.
- A43 circular bipartite sign calculation, rank0 mixed Klein bottle impossible; all rank-zero components preserving torus. Physical N1,2 noncircular needs >=4 odd original boundary circuits, at least2 of them physically capped identities. Closed physical N3 with no odd boundaries scalar character trivial or orientation, mixed signs impossible. Odd circuits must encounter triple-contact occurrence, no current count proves >=4 impossible. This is new actual topological restriction, not complete N1,2/N3 exclusion.
- A44 midpoint derivative (5.1), shared edge pairing sign (5.2), exact polar identity (5.3). With Q6 rank2 D(rad)=0, all identity-linear boundary maps identically affine identity for variable b; formal endpoint gap equations independently solvable each boundary, gives linear endpoint-flow lift and polar equality (5.5). Do not add equality constraints between distinct gap circuits or infer genuine Jordan deformation. Audit determinant signs and use of boundary coefficient flows in radical.
- A45 rank2 D => b on two F-defined null lines, specifically mirror-axis rotation-only F. Rank1 D => actual D(w*)=0 while map nonzero, all pure translation matrices common right factor; component actual translations λ F² in either rank. No global module equality, not all b F-projective in rank1, no proof either rank impossible.
- A46 torus circular angular periods rank2 and nonzero kernel mod2π in remaining rank-one linear group; primitive generator nuance with finite torsion (integer multiple of primitive). Formal winding loop not actual repeatable return, no full-circle inference. Audit use of K3/G16 free rank1 and exact angular reduction.
- Remaining global algebraic infinite cases: all-preserving circular torus components with winding; mixed all circular (rank0 torus and possible exceptional rank2 N3 circular), or one noncircular split rank2 mixed irreducible, physical N1,2 requires >=4 odd circuits, N3 parity restriction, plus A45 offset/module conditions. Q6 no general upper bound on number of material arcs. Main target next: bound odd circuits via original finite triple-contact/germ graph, exploit A44 cap identities in actual Laurent module, and constrain angular winding by actual centers and T/S corner/straight flags. Do not assume scalar representation factors through affine G, or that formal kernel loop admissible. No full theorem or actual construction.
- Ordinary independent proof manuscript only, no computation, numerical search, Lean verification, literature novelty search or new external theorem build. Pending independent integrator audit. Only own role report and Context state written, no other role/parent/main/CI/toolchain/public submission changes.
