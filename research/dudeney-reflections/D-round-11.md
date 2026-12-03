# D — round 11: surface-group rank obstruction eliminates the octagon 4B frontier

2026-12-03 JST. Continue research/dudeney-reflections-D from c8ace898fae111c37e96d94cd06a3fa3fe72866a.
Assignment: [round-11-synthesis](https://github.com/tara-sooo/math/blob/8bc79b773bdcf45c0bb58ac9b2f27e342e130828/research/dudeney-reflections/round-11-synthesis.md).

**Main new paper theorem:** no actual octagon-square 4B three-piece dissection, with either one or two flats, in the polygonal disk model. Combining with A32/A42–43/B9/C49/F32 and the already audited A43.2 (F39), this proves the octagon lower bound a(8)>=4 in that model, subject to the ordinary independent review of this NEW argument and the cited structural/flag lemmas. Existing upper 5 is unchanged. This is NOT a new Lean theorem, not an exact minimum, not a claim of chronological novelty.

The proof below is independent of the B10 finite census. The census was separately regenerated and checked against the new necessary conditions. In particular the proof does not require an audit of A46's exclusion of the all-four-source-split profile, of A49's 12 cyclic layout calculation, or of the completeness of B10's generator. It uses the actual tree/terminal structure, the virtual-interval construction and universal rigidity (A48/D57–59). Standard algebraic topology (Nielsen–Schreier and mod-2 Poincare duality) supplies the new short rank argument; no external dissection-specific theorem or code is used.

## D62. Inputs, division of labor, exact reproduction scope

Round11 five-role allocation: A actual Lean geometry, E downstream integration, F independent audit, B finite model, D affine/algebraic closure; C paused. No new geometry module or Lean implementation by D this round. Do not edit C or A/E branches. Verified E10 baseline per S11: code pin 6c617a1d16a36a2eca04facfae7f0bb4fcb18a9b, dedicated strict run 47064695472/job144108584402, 171 standard-axiom reports. This is the existing verified baseline, not a new run in D. Full actual geometry-to-ResourceData and feasible nonempty in Lean remain A/E tasks.

Actual round10 inputs retrieved at immutable commits under research/dudeney-reflections/ in tara-sooo/math:
- A 66b91ad2c1d0af5fd70c6b581145e08171d202f5 route-a-round-10.md, read A46–49 especially A48.1–4 actual flags, A49.2 conditional center argument.
- B 05a9ed1a270bb1df553548a828da87db0a3f3db8 B/round-10/README.md. Both exact source files at f8e5cc09310ff70ef2cdcbb9b7fe4a33656df278: B/round-10/one-flat-local.js blob 12dee150a39533930eaac9b84fb4817123e0b6df, B/round-10/two-flat-local.js blob 2e28c32df775b0b51e5a2adad06900053ad91d33. Inspected emit and role/owner logic, actually regenerated 120+480 records from unmodified run functions. B10 model remains a necessary relaxation, not actual geometry.
- C a3970535f14d8200343f0fd8d17f1fda0e19c091 C-round-10.md, C53–56, in particular C55 exact virtual affine composition. C50/C51 at c9c25ead9f4a9598977e589849f942c5ad409dfb C-round-09.md remain valid inputs, but new proof does NOT need homogeneous specialization or pure-cycle constraints.
- D c8ace898fae111c37e96d94cd06a3fa3fe72866a D-round-10.md, D57–59 actual rigidity; D60 generic-center constraints superseded by universal argument for this frontier.
- E 0db6176ecff99bb0b06095130534310d0c153cd4 E/round-10.md, read scope/verified status; no new E run.
- F 79b35e16ebcc03e062d90d549c66a947ee8bacbd F-round10.md, F37–39 and F38.2 tree potential idea (linear potentials only in its prior test). F39's independent acceptance of A43.2 and C38–D53 used within stated scope.

Earlier dependencies (internal, immutable paths):
A1 full ED signed endpoint transport at d630d12c32388abfd3f3ff0f891ece289ca64f68 route-a-round-01.md; A24 at d3d7692a8df7eeca4dc578bfd78153637173f043 route-a-round-06.md; A32 at 13caea1edbe105ea0880469def671216c72e154d route-a-round-07.md; A42/A43 at b26a8ae97b7ea2b5c804cbd3f6c363add7ba430d route-a-round-09.md; B8.6 at e52d4cbe398172cd39a517f666513ec5ac8a2f97 B/round-08/README.md; B9 at 717068abf097a8d7fe32f7e024f7745baaa69f8e B/round-09/README.md; C49 at c9c25ead9f4a9598977e589849f942c5ad409dfb C-round-09.md; F32 at 62e9b1e7ce79e611c7309a33b221bff41dfd8804 F-round9.md.
C29 negative area conjugate and C31 signed field theorem at 0e1ef786ef92cd2f27480cf1d53c1fdcb52c92f1 C-round-06.md; C38 all-sign extension at 0a3549a547885bc95fe93991f3bb063eab806a1d C-round-07.md; D35 local direction coinvariants at e209090186211078ff46e5173f69ff3c49bedda7 D-round-07.md; D44/D46 endpoint quadratic evaluation at 91acb5b4b18a9c0aabe5fc48c0c93f3cc20a0b50 D-round-08.md. A39 true endpoint no-return at eb656eeba712df0ca7531a84db3249a3af8a735f route-a-round-08.md. F2 simple polygon bridge at c1234a36aac1367c8f3e234751876c47e3e0ea09 F-round1.md, or B8/F25 convex-cell bridge.

Model: actual finite regular closed polygonal pieces (finite unions of closed triangles), connected interiors and complements, disjoint interiors and exact covers, arbitrary isometries. Nonempty pieces, discard empties if broader formulation; general per-feasible-k resource bound already gives >=3 for n=8. No restriction on reflex count, ordinary bends, pure length cycles or actual affine word lengths.

Normalize source regular octagon P side 1, h=sqrt2, D=1+h (twice apothem), A=2D, square S side a=sqrt(A)>2. Complex coordinates with one source side horizontal. Let W=Q(zeta_8)=Q(i,h), real subfield Q(h). In particular
    a not in W.                                       (62.1)
Indeed a is real, and a^2=2(1+h) has negative conjugate 2(1-h) under h->-h; if a belonged to W it would belong to the totally real field Q(h), impossible. The new proof does not use approximate lengths or numerical tolerances.

## D63. Virtual boundary matching, with FORMAL word labels and exact vertex potentials

### D63.1 Actual prerequisites and coverage

Use precisely the established 4B structure: four exceptional VD (physical vertex correspondence) components, all trees; each contains two P corners, one S corner, resources p=q=1, one combined noncorner root/flat. S corners unsplit, no P noncorner boundary root, F=1 or2; U=F whole S sides, B_S=4-F. Other VD components are ordinary-only cycles and are not used or removed. This is the S11 structural frontier; if an earlier separate structural exclusion were invalid, its affected signature would need restoration, not a claim this proof covers it.

D58/A47/C54/F37/B10 show all flats are independent elementary long blocks, with long a paired to one whole S side. D57–59/A48 show:
- all eight P exterior sides full length1;
- each S side is either actually divided at a root or virtually divided by the two genuine shorts of its paired long. The two intervals in each row have lengths 1 and a-1, one each;
- four P sides pair P-P in two pairs and four pair to the four unit actual/virtual S intervals. These two kinds alternate around P. The four longer S intervals pair among themselves;
- all square unit intervals use the same cyclic end convention (all at start, or all at end), including virtual rows. Hence longer interval midpoints have a common signed offset delta=+/-1/2 along their respective CCW tangent from full-side midpoint.

We rely on actual FULL ED path matching with the same ordered affine word at both endpoints, not an arbitrary pairing of endpoint colors. The virtual transport is C55, recalled below with its formal word strengthening. D57's use of distinct true-sector flags at split vertices/nonflat triple and D58's full positive-overlap partition proof were re-read; A48 independently derives the same rigidity by restoring at most one mark per tree. The new proof does not require A46's additional all-four-source-split exclusion or root gaps2,3,3, nor the 12 A49 layouts. It therefore covers all eight previous 4B inventory records, irrespective of the pending review of A46–49. The structural reduction and actual flags are necessary prerequisites, not newly kernel-checked here.

### D63.2 Free words, not just equality of actual isometries

Normalize one piece map to identity (compose target placement by its inverse). Denote the other actual relative maps g2,g3. Let F_free be the abstract free group on two symbols corresponding to them, and evaluation ev:F_free->Isom(R²) the homomorphism sending symbols to actual maps. Write a "word" for the formal element, with inverse on reverse traversal. We NEVER assume ev injective. The actual group may have many relations and dense translations.

In a true VD tree each edge is an intrinsic material corner occurrence, joining its two placement vertices. Orient P->S and label by its owner map symbol g_i (identity for owner1); reverse label inverse. Fix arbitrary base vertex in each tree, and define potential U_v in F_free as product of formal labels along unique path base->v. Composition convention: first walk u->v, then v->w gives product W_vw W_uv. Then every walk u->v within this tree has formal word U_v U_u^-1, not merely equal evaluation. Proof: cancel immediate backtracking along the same edge (formal inverse); remaining path unique in tree. In particular closed walks reduce to identity in free group. Arbitrarily many ordinary degree-two vertices on tree paths allowed.

An actual full ED terminal path has a single sequence of material transports and identity switches at full shared intervals. Both of its endpoint traces follow that sequence (possibly read backward when reversing terminal pair direction) on actual VD links. Thus for oriented terminal pair word H in F_free, at BOTH endpoints its evaluations and its formal words are U_v U_u^-1 in their respective trees. One does not choose independent word lifts at the two endpoints. The statement is true even if a walk backtracks after a later virtual composition.

### D63.3 Virtualize each whole square side without losing the free word condition

For each whole S side let L be the actual full ED word transporting it to its matched elementary long. At each long endpoint y corresponding to S corner c, the actual endpoint trace lies in one exceptional tree and
    L = U_y U_c^-1                                    (63.1)
as a formal word. Both endpoints use the SAME L; their tree bases may be different, but the equality holds separately in each tree.

Transport the two complete shorts of this long back to the whole side by ev(L)^-1. This gives two virtual square intervals and their common virtual mark z (the image of actual flat f). On these effective endpoints use potentials L^-1 U_y and L^-1 U_f. By (63.1), the potential at each virtual outer endpoint equals the existing actual square corner potential U_c. At the virtual mark the two shorts use the same L^-1 U_f. Thus a virtual vertex has ONE potential in its own actual B tree, independent of which of its two virtual side flags is used.

For actual P/S endpoints use their ordinary U_v. For any remaining paired terminal intervals, with original word H from bank A to B, let T_A,T_B be the formal transforms of their banks to virtual square (identity on actual intervals, L^-1 on a short). The effective word
    H_eff = T_B H T_A^-1                              (63.2)
maps effective interval A to B and at BOTH endpoints equals U'_v (U'_u)^-1 for the effective potentials just defined. This is a formal identity in F_free. It is the crucial strengthening beyond C55's effective affine normal identity and F38's linear-potential test.

Remove consumed whole-long pairs; keep original P octagon with eight full sides and square boundary with eight marked intervals, two per side. Exactly eight matched interval pairs remain (two PP, four PS, two SS). Every endpoint identification preserves its B color. No geometric dissection of the interior of this virtual square is asserted. Only the boundary maps and formal endpoint compatibility are used.

For a matched pair oriented A->B, outward normals satisfy
    n_B = eta ev(H_eff)_lin n_A,
    eta=+1 for cross-placement, -1 for same placement.    (63.3)
Indeed original full ED sign law is A1; at each virtual short, its outward normal is opposite to the long's; composing as in C55 cancels this with the effective placement sign. CCW tangent orientation changes by eta times determinant. These identities also hold after an overall isometric change of the square frame, including a reflection (outward normals move by its linear map, and CCW endpoint order reverses when necessary).

## D64. Surface co-rank lemma: effective matching subgroup generated by at most TWO isometries

This is the main new idea. It concerns an ABSTRACT auxiliary closed surface, not a geometric folding of actual pieces and not a new assumption of manifold topology for the original cut graph.

Glue the boundaries of the two marked polygonal disks P and S along the eight paired intervals, using their effective endpoint bijections. The interiors remain separate 2-cells. Every marked interval is glued to exactly one DISTINCT interval, with endpoints matched by a bijection; equal colors do not identify additional vertices by themselves. The resulting quotient Sigma is a connected closed topological surface (possibly nonorientable).
Justification: away from vertices, two half-disks glued along a side make a disk neighborhood. At a vertex class the link consists of the corner-sector arcs, whose two ends are paired by the incident side gluings. Every link node has degree two and each vertex class is by definition one connected equivalence class of these endpoint identifications. Thus its link is a connected circle, including loops/parallel edge occurrences. Its cone is a disk. The cross pairs join the two faces, so the surface is connected. Straight virtual marked points on square sides are simply corners of angle pi in this topological construction; no problem. This is the standard polygonal side-pairing CW construction and does not need actual vertex coordinates to be distinct across the two placements.

Let v be the number of vertex classes of Sigma. Each class lies in a single B color and all four colors occur, so v>=4. There are 8 edge classes and 2 face interiors. Hence
    chi(Sigma)=v-8+2 >= -2.
Over F2, a connected closed surface has b0=b2=1 (mod-2 Poincare duality), so
    dim H^1(Sigma; F2)=2-chi=8-v<=4.                  (64.1)

Use the dual cell decomposition: two dual vertices (polygon interiors), one oriented dual edge for each paired interval (possibly a loop), one dual face going around each vertex class of Sigma. One may construct it by truncating neighborhoods of polygon corners and connecting interiors through strips across glued sides. Its face boundary walks are exactly the cyclic successive side identifications in the vertex links. Label each oriented dual edge by its effective word in F_free, inverse in reverse. The product of labels around every dual face is the FORMAL identity: each such walk passes through virtual/actual endpoint nodes in one B tree, and telescopes by D63.3. This uses free-word compatibility, not just the fact that a composition of actual isometries fixes a point.

Choose one cross pair, orient from P to S and call its formal word T. Use it as dual spanning-tree edge, and change the square's frame by ev(T)^-1. At the formal level replace a PS word H by T^-1 H, SP word by H T, SS word by T^-1 H T, PP unchanged. Equivalently multiply all S-side potentials on the left by T^-1. Then the chosen dual edge has identity label and all dual-face relators still hold. This is just a gauge change on the same finite graph and an actual isometry of the square; the original two-generator free group and its evaluation are unchanged. It aligns a square side with one P side, so all effective exterior normals are now eighth roots of unity, up to the common choice of horizontal source frame. A reversing T is explicitly allowed.

Let K_free be the subgroup of F_free generated by these gauge-adjusted effective words. Contracting the one dual spanning-tree edge gives the standard presentation of pi_1(Sigma) with the remaining dual edges as generators and the dual faces as relators. Since those relators map to identity FREELY, the labels induce a SURJECTIVE homomorphism
    pi_1(Sigma) -> K_free.                             (64.2)
The surjectivity is by definition of K_free; no claim ev(K_free) equals the entire original affine group. By the Nielsen–Schreier theorem, K_free is a finitely generated free group, of some rank r (possibly smaller than the number of its listed generators).

For clarity the standard surface co-rank bound is proved here. Take a wedge of r circles X, a K(K_free,1). The map (64.2) is realized by a continuous map Sigma->X: map contracted dual edges to representative loops, extend over dual faces because their boundary words are trivial. It induces an injection
    H^1(X; F2) -> H^1(Sigma; F2)
by surjectivity on fundamental groups (equivalently H^1(-;F2)=Hom(pi_1,F2)). Every cup product of two classes in its image is zero by naturality, since H^2(X;F2)=0. The mod-2 cup pairing on H^1 of a closed connected surface is nondegenerate by Poincare duality, ALSO in the nonorientable case. If U is the image subspace, U subset U^perp, so
    2 dim U <= dim H^1(Sigma; F2).
By (64.1), r=dim U<=2. This does not assume orientability or classify the surface by genus. All ingredients are standard topology, not an external proof about dissections.

Consequently the actual subgroup
    K=ev(K_free)                                       (64.3)
is generated by at most TWO actual Euclidean isometries. It contains ALL effective paired interval maps in the aligned frames, including both PP and both SS maps (SS now conjugated by the chosen square-frame change). It need not be a free group itself. It is NOT obtained by assuming the original translation group is discrete or by quotienting out arbitrary pure cycles.

Transferable statement: if two marked polygonal disks have p paired interval classes, v vertex classes and compatible formal potentials as above, a cross gauge yields a free-word matching subgroup of rank <=floor((p-v)/2). Here p=8,v>=4 yields two. No application to other n without proving their actual forest and terminal structure.

## D65. First contradiction: small linear group implies FOUR rationally independent translations

Let K be the subgroup from D64. Suppose its linear part group is contained in {I,M0} for a single linear reflection M0 (including the trivial case). Any group generated by at most two such isometries has exact translation subgroup Lambda_K of Q-rank at most 3.
Proof: if both generators preserve, they are translations and rank<=2. Otherwise choose a reversing generator g(z)=M0 z+t and a translation p as the other generator; if both reverse replace the second by its product with g^-1 (keeps the generated group). Every translation vector is an integer combination of p,M0 p,(I+M0)t, since g conjugates translations by M0 and g² translates by (I+M0)t. Conversely all three occur; thus rank<=3. One generator is a special case. No discreteness assumption.

We now get four independent translations INSIDE K from its actual effective interval maps alone.

### D65.1 Four equidistant directions lemma, including shifted midpoints

Consider four intervals of equal length whose outward normals n_j=i^j n_0, j in Z/4, lie in W. Their midpoints, relative to one common center O, are
    p_j=(b/2)n_j+delta J n_j,
where b>0 and delta is common, J multiplication by i. Suppose the four intervals are paired in two same-placement pairs by actual affine isometries in K satisfying n_j=-L n_i for pair i->j. This is exactly (63.3) with eta=-1. We claim their words and products yield two translations of the form
    b u_1+w_1, b u_2+w_2,                             (65.1)
with u_1,u_2 in W linearly independent over R, and w_1,w_2 in W if delta rational. All vectors are actual translation vectors, not just formal length defects.

There are only two pairing types on four cyclic indices: both opposite, or both adjacent.
- Opposite pair i->j: if the map preserves then L=I and its translation is midpoint difference b n_j+2 delta J n_j. If it reverses then L=M0 fixes n_j, and its centered displacement is b n_j, because M0 n_i=-n_j and M0 Jn_i=Jn_j. Squaring it gives exact translation 2b n_j. The two opposite pairs cannot both reverse with a common M0 (their normals perpendicular, would require reflection fixing two independent vectors). In any allowed choice the two resulting translations have leading directions perpendicular. If both preserve, both are direct translations.
- Adjacent pairs: neither can preserve (would need a quarter-turn). Both reverse with M0. Orient the two maps so their destination normals are n_j and -n_j respectively; this is possible for either adjacent perfect matching. In coordinates about O the maps are M0 z+b n_j and M0 z-b n_j, since the tangential offsets cancel for det=-1. Their product with the second inverted translates by 2b n_j. Squaring the first translates by b(n_j+M0 n_j). Since M0 n_j=-n_i and i,j adjacent, this second leading vector is nonparallel to the first. Shifting back from O does not change translations. Both leading vectors lie in W. No claim that the two reflection axes as affine lines coincide; their LINEAR reflection is common.

This proves (65.1) for every allowed matching. In the trivial linear group only the opposite-preserving case occurs.

### D65.2 Apply separately to octagon PP and square SS

The four P-P sides alternate around the octagon, hence normals spaced by pi/2, their midpoints relative to P center have b=D, delta=0. Their paired maps in K give two real-linearly independent actual translations P_1,P_2 in W by (65.1) because D in W.

The four square longer intervals, one per S side, have equal length a-1. Their midpoints relative to the square center have b=a, delta=+/-1/2 COMMON to all four by D59(c). Moving the square by a reversing gauge changes the common sign if needed, not the formula. Their two matched maps give actual translations
    S_1=a u_1+w_1, S_2=a u_2+w_2
with u_1,u_2 nonparallel in W and w_1,w_2 in W by (65.1). The pairs need not be opposite; no reliance on C55's finite row pattern enumeration.

The four translation vectors are Q-linearly independent. Indeed a rational relation would imply
    a(c_1 u_1+c_2 u_2) in W
since the other terms belong to W. If c_1 u_1+c_2 u_2 !=0, divide in the complex FIELD W to get a in W, contradict (62.1). Thus c_1=c_2=0 by real independence, and then the coefficients of P_1,P_2 vanish. So rank_Q Lambda_K>=4, contradict the two-generator bound <=3. QED.

Important: this rank is over Q for the actual subgroup of effective maps, not over an enlarged field and not the rank of the original entire affine group. The original relative group can have arbitrary large rational rank. It is the TWO-GENERATOR subgroup conclusion of D64 that makes the contradiction possible. This argument handles BOTH common-axis adjacent reflections and opposite translation/glide pattern, and also all translations. No numerical search or arbitrary word length needed.

## D66. Second contradiction: finite preserving linear group and quadratic boundary moments

Suppose K has only orientation-preserving elements and its linear image is nontrivial (the trivial case already contradicted in D65). Since effective maps align rational-angle rays, the linear image is a subgroup of the eighth roots of unity. Let V=span_W Lambda_K. With at most two generators, one has nonidentity rotational linear part; center its actual rotation at the origin. The other generator has offset t, and both linear parts lie in W. Every word translation belongs to W t, by stability under the linear parts and their inverses (or if only one generator, all translations zero). Thus
    dim_W V<=1.                                       (66.1)
All vector differences in source/square directions still in W after change of common origin; no assertion about absolute target centers.

We show dim_W V>=2, using D35/D44/D46 in the following precise weaker boundary-only setting. NO actual dissection by K is assumed; effective maps are only terminal matches. Their existence with the sign law (63.3) suffices for the endpoint coinvariant equality.

For any oriented CCW boundary interval [X,Y] with outward normal n, use formal endpoint difference [d,Y+V]-[d,X+V], labelled by its unoriented normal line d. The action of each affine isometry on cosets C/V is well-defined; V invariant under its linear part because Lambda_K is invariant by conjugation, and enlarged to W. For a match within one placement, (63.3) makes the CCW signs opposite for preserving maps; under the coinvariant relation the two endpoint contributions cancel. For a cross match they agree. Therefore the sum for P equals the sum for S, including virtual S marks, which telescope along each full square side. This does not require interior piece boundary additivity or positivity; boundary pair equality proves it directly.

Use D35's finite local averaging at an unoriented direction orbit (or average over whole finite linear image, using affine representatives; offsets differing by Lambda_K vanish). Its stabilizer finite; move each opposite side pair to a representative normal n. For a regular even polygon side b and apothem r0, local contribution is a positive integral multiplicity of the shifted template
    ([c+r0 n]-[c-r0 n]) ([b Jn/2]-[-b Jn/2])
in the formal additive group algebra on C/V (here first factor includes center c, so product centers the four endpoints at c). D44's quadratic test evaluates [x] by f(x+V)^2 for any W-linear functional f:C/V->W. Direct expansion cancels center c and gives
    4 f(r0 n) f(b Jn).
This calculation is valid even with dense V. No group-algebra domain needed for the quadratic test. The transport multiplicities are positive integers when the polygon meets the orbit. No reflecting elements in K; signs as above.

Choose any source direction orbit and its representative source unit normal n in W. Its source quadratic contribution is a nonzero W-scalar times f(1)^2, since b=1, r0=D/2 and n,Jn in W nonzero. If no square side in this orbit, equality forces f(1)=0. If matched, square contribution is nonzero multiplicity times 2 f(a n) f(a Jn). Both polygons use the same representative normal. Cancelling the nonzero common factor n*(i n) gives
    f(a)^2=c A f(1)^2, c positive rational.            (66.2)
The constant c only depends on integer multiplicities and 4r0/A=1 (A=2D). We do not need its value. If f(1)!=0, f(a)/f(1) in W would have square cA. Since cA>0 at actual real embedding, any complex square root of it is real, so belongs to W cap R=Q(h); the conjugation h->-h would give negative square, impossible. Thus f(1)=0 in the matched case too. W-linear functionals separate cosets, so 1 in V.

Now all source quadratic evaluations are zero in every direction orbit (all source normals in W). For any square direction orbit take representative n either source normal or square unit normal in W, which is possible by alignment. Its quadratic contribution is nonzero scalar times f(a)^2; equality forces f(a)=0 for every f, so a in V. Since a not in W, 1,a are W-linearly independent in V, contrary (66.1).

This is a boundary-only rank contradiction. It works for ANY nontrivial preserving finite linear group of K, including order2,4,8. We did not apply the original three-piece field theorem to the two-generator effective subgroup (which is NOT known to realize a dissection). We used only endpoint pairings. In particular we do not need A49's PP quarter-turn classification or D52's specific finite mirror family.

## D67. All original motion classes covered; complete 4B paper exclusion

After D64's alignment every effective word sends a rational pi/4 boundary ray to another up to sign (63.3). Its linear map belongs to the finite dihedral group of the eight source directions (rotations multiples pi/4, reflections with twice-axis angle multiple pi/4). Hence the linear group of K is finite, even if the original group has infinite rotations.

Normalize original three-piece maps with one identity, and distinguish:
(1) All same determinant signs originally: relative maps all preserve. All effective words including alignment preserve. So K is preserving-only; if trivial linear D65, otherwise D66.
(2) Mixed signs with distinct equal-sign relative linear parts: normalize those to I,R and third reflection M (original affine offsets irrelevant). For R of finite order, suppose a reversing effective linear map occurred. In the original linear group <R,M> it is R^j M, because M R M=R^-1. Effective reversing map has rational-angle axis in source frame; R also rational-angle. Thus M rational-angle axis, all linear entries belong to a totally real cyclotomic field together with source normals and A. C38/C31 signed field theorem for actual three pieces R!=I gives A as sum of two squares over that field. Negative real conjugate of A (C29) contradicts. Hence no reversing effective map: K preserving-only, D65 or D66. Covers every finite original order, no separate N divisible8 or N==4 mod8 needed.
(3) Mixed signs with infinite-order R: every preserving linear word is R^j. A finite rational-angle subgroup of this cyclic infinite subgroup is trivial. Thus every preserving element of K has linear I. If there is a reversing linear map, all reversing linear maps in K coincide (product of two is preserving, hence I). So K has linear image contained in {I,M0}, D65.
(4) Mixed signs with identical equal-sign relative linear parts: after normalization R=I, original linear group already {I,M}. Thus K linear image at most that group, D65. No need prior F28.2/D54 rank-three field argument.
All cases impossible. **This proves the full 4B exclusion** (F=1,2) from structural/rigidity prerequisites, without any B10 enumeration assumption. It does not discard pure ordinary length/VD cycles; they may be present but do not affect the tree potentials of the exceptional vertices or the surface.

Combine with the prior octagon structure proof: A32/B8.6 reduce three-piece octagon to exceptional signatures, A42/B9/C49/F32 exclude flat-free and 2A+2C one-flat; A43.1/B9/C49/F32 exclude A+2B+C one-flat; A43.2 excludes its two-flat cases (independently accepted by F39, also B10 review); only 4B F1/F2 remains as specified in S11. D67 excludes that entire family, including all-four-source-split type. Therefore in the same regular closed polygonal disk model, the existing general lower bound >=3 now strengthens for n=8 to
    a(8)>=4.
Known upper5 from previous ledger, so possible values 4 or5; no exact minimum or new construction claimed. This is a new completed PAPER route for the remaining octagon case, using internal independent prior results. It needs independent review of D63–67 (particularly formal word lift and surface dual group presentation) before being treated as a reviewed project theorem. Not a Lean kernel theorem and not a public submission. If structural antecedents are challenged, restore only the affected signatures; D64–66 apply whenever their explicitly stated boundary conditions hold.

## D68. Actual B10 reuse and exact validation ledger

The computation below is complementary to D63–67, not the coverage premise of the theorem. It tests the exact local-model records against effective virtual maps, aligned group restrictions, formal-cycle linear compatibility, and the translation witnesses. No new independent coarse geometry enumeration. Actual B10 sources at pin f8e5cc09310ff70ef2cdcbb9b7fe4a33656df278 were fetched and their unmodified run(log,true,emit) functions executed in the available JavaScript runtime. This genuinely regenerated 120 F1 and 480 F2 records. No claim of a separate Node execution in this turn; CLI scripts can be replayed with Node as below.

Filter [D-round-11-filter.js](https://github.com/tara-sooo/math/blob/0824c12537aa6fb730235b915d3b06c461f67dee/research/dudeney-reflections/D-round-11-filter.js), commit 0824c12537aa6fb730235b915d3b06c461f67dee, blob 5bb6a7b240e996901ba47ca9cc5f62840e6c31ac. Uses emitted ds endpoint roles, not only row numbers. Reconstruct actual pair permutations; consume each long-whole pair; map short outer endpoints to actual square corner IDs and its flat to a virtual row mark. Reorient virtual endpoints in original square cyclic order, compose endpoint permutation with both virtual reversal bits. Verify colors, distinct pair occurrences, effective count16 intervals, alternating PP, one unit per row and common convention. Test all 16 alignments (square-frame sign +/- and k mod8): moving S by reversing group word MUST be included. For same-placement effective determinant is -times endpoint-order sign, for cross original order sign multiply square-frame determinant. Normal angle formula gamma=angle_end+(same?4:0)-det*angle_start (units pi/4). All preserving for same-sign original or finite mixed original after alignment; for infinite mixed require preserving angles0 and common reversing gamma. Check endpoint potentials by composition in finite dihedral group on effective link cycles. This is only a NECESSARY linear check; not a claim of finding actual words or constructing actual affine realization. The first exploratory filter considered only square-frame preserving alignment; the saved final filter includes BOTH signs, corrects that omission and was actually rerun.

Results of final filter (record counts, not unique physical shapes):
- F1 profiles 1,2,3,4: 24,24,24,48 =120; all rigid, all mixed-infinite passes, none all-preserving effective alignment.
- F2 profiles i,ii,iii,iv: 96,96,96,192 =480; all rigid, mixed-infinite passes 32,32,32,64 =160; none all-preserving effective alignment.
- Total 600 rigid; same-sign effective passes0, finite-mixed effective passes0, mixed-infinite passes280. Link holonomy check retains the same 280. A46 root-gap condition (optional, not needed for theorem) would leave 72 F1+96 F2=168 mixed-infinite records. Do not count this as independent elimination or require A46 in proof.
- Of all 280 mixed-infinite passes, those in first three profiles each flat count have one preserving PP opposite pair and one reversing PP opposite pair. Fourth profile has two adjacent reversing PP pairs with common axis. Both SS longer pairs preserve and join opposite rows in all 280. D65 handles both patterns and also any other theoretical allowed matching; thus proof is not limited to these computed patterns.

Rank and link test [D-round-11-rank-check.js](https://github.com/tara-sooo/math/blob/98f4de6ce3fa91f113747655e4724e439fc35b56/research/dudeney-reflections/D-round-11-rank-check.js), commit 98f4de6ce3fa91f113747655e4724e439fc35b56, blob 537ce714d733eb3b9485301281e61638c332d57b. Builds actual virtual corner link incidence graph and checks degree2 at all16 marked vertices, counts connected components, verifies at least4. In all600 there are exactly4 classes. For every allowed mixed-infinite alignment of every remaining record, constructs the two leading translation directions for each of PP and SS as in D65.1, and checks determinant nonzero by exact integer arithmetic with coordinates scaled by2 in Q(sqrt2). No floating-point approximation. Actually executed 560 alignments for 280 records (two per record), all pass rank4 witness condition, thus all would contradict D64's two-generator bound if actual. Exact results and stable emitted candidate indices (1-based within each flat count at exact B10 pin) saved as [D-round-11-results.json](https://github.com/tara-sooo/math/blob/bad32267e4c7cab5e50b14efc92a99b599e26167/research/dudeney-reflections/D-round-11-results.json), blob 67255d2c6761e9fa0ae730a5438b535c51268a0f. Actual stats:
    F1 120; F2 480; rigid 600; vertices {4:600};
    finite 0; same 0; infinite 280; alignments 560; rank4 280.
All three files exact remote readback matched. No unnecessary copy of the large B census or other branch. A/B/F can reproduce using exact source pin; B owns full census/owner data.

Replay (in a small directory with the two B10 sources at the exact above pin and both D scripts, no packages):
    node one-flat-local.js --emit > F1.jsonl
    node two-flat-local.js --emit > F2.jsonl
    node D-round-11-filter.js F1.jsonl F2.jsonl
    node D-round-11-rank-check.js F1.jsonl F2.jsonl
Compare the JSON count object and stable indices/alignments to saved results. The filter CLI also emits SHA256 of each optional root-gap survivor's JSON serialization for convenience; that optional digest CLI path was not separately run here. Actual saved results use exact source pin and emitted sequence indices, not invented SHA values. The scripts do NOT prove the free-group/topology theorem computationally; D63–67 give its paper proof.

Handoff: B11 can stop spending effort on 4B affine realization if F accepts this paper argument, or use the precise tests to locate any disputed case. F should independently audit D63.2–3 (formal equality of word lifts including virtual long endpoints), D64 surface link/dual relators and free-group co-rank, D65 exact translation independence, D66 boundary-only endpoint averaging and D67 original sign cases; independently review D57–59/A48 actual rigidity if needed. A/E focus on assigned general lower bound Lean geometry/consumer, not parallel octagon finite exploration. C remains paused. No new Lean test, no other branch modifications, no shared merge, no external proof import, no public submission/priority claim.
