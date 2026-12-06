# Round 03 — Strip words, unified charges, and finite area exactness

2026-12-07 JST. Third independent research round, starting from e1fe3fa0672dd827cb7f2713096e89fef6ade46f. The replacement lower-bound manuscript is COMPRESSED-PROOF.md; AUDIT.md records the verification and corrections, and LEAN-PLAN.md gives the replacement formalization architecture. The original Round 01/02 documents and integrated proof are unchanged.

## 1. Result

The lower-bound proof has been rederived from the original closed Jordan-piece assumptions through the two terminal sizes. The new manuscript includes the proofs of the active specialized intermediate lemmas, rather than just giving a chain of references to previous research rounds. The main mathematical compression is in the geometry-to-endpoint interface and in the linear/holonomy constraints.

The following are removed as dependencies:
- run-bank inventory and full internal-run Connected theorem;
- closed-surface classification and Euler-genus analysis, special surface fundamental-group presentations, duality and cohomology;
- the long planar-regime junction/added-cut profile analysis;
- the second direction-field projection, torus universal cover and flat-local-system exactness argument;
- the separate no-two-added-singletons lemma, exact order12 classification, and the remaining split-tip subcases of singleton existence.

The first direction-field obstruction is replaced by finite linear-system separation. It still needs that the fourth root of3 does not belong to a totally real algebraic field. Thus algebraic-number separation is not eliminated entirely.

Finite residual saturation is still proved by the gap/port argument and the normal crossing obstruction. Arbitrary Jordan topology is used through Jordan–Schoenflies, the crosscut theorem and induced boundary orientation. A finite disk-and-strip complex is constructed, but there is no classification of general surfaces. The 6- and 7-pair endgames share a charge invariant and a local edge-type parity law; they still have separate, exhaustive small structural cases. The paper proof does not establish a single case-free inequality for every possible diagram.

## 2. Main new results

### 2.1 One endpoint charge for all split-tip profiles

In the synchronized bipartite corner graph let beta be the cycle rank of a connected component C. Let t,s count its triangle and square tips, F_T,F_S count exterior flats including artificial cuts, K_T,K_S count artificial cuts, and b_T,b_S count degree-three sites. Let sigma be the number of split S tips. T tips are unsplit. Summing shifted corner angles over its two placements gives

    2t/3 + F_T − K_T + b_T
      = s/2 + F_S − K_S + sigma + b_S.

The graph leaf identity gives

    b_T+b_S = t+s−sigma+K_T+K_S−2+2beta.

Eliminate b_S. In particular, sigma cancels, exactly, even when a tip itself has several owner occurrences. Put z=b_T−K_T. Then

    F_T−F_S+2z = t/3+3s/2−2+2beta.             (C)

The global T branch budget gives z<=1. The use of (C) avoids tracking separate angle capacities for split and unsplit S tips in many cases.

Applications in the new proof:
- In the planar regime two original T singleton flats are in two annular components. All exterior classes are then these four exceptional classes and the tree classes. For m=6 the three possible S-tip allocations are enough: a four-tip tree would need z=2, and each other allocation exhausts the single T branch and forces an elementary length contradiction. For m=7 all classes are one-flat, and the mixing-side count suffices.
- For m=6 without a singleton, the entire forced class inventory has five flats and one annular component containing exactly two S tips. Its three-flat class satisfies F_T+z=3. This proves singleton existence without the old split-tip classification.
- For m=7 the same identity immediately recovers the single-S tip-tree rule, the added T cut requirement for a sole Y flat on T, and the H-flat balance.

### 2.2 Strip complement identity

Construct the finite owner rectangles, glue their internal twins at each level, and cap both exterior cycles. Take N to be the two cap centers and the middle bands belonging to exterior-to-exterior paths. Its boundary circuits are the exterior endpoint classes.

The synchronized corner graph has only trees and rank-one components. The corner blocks are consequently disks, annuli or Möbius strips, as is seen by contracting their spanning trees. Closed occurrence cycles have annulus/Möbius strip middle blocks. The gluing graph of complementary blocks has maximum degree two; a component with no exterior attachment would disconnect the full complex. Each tree disk already attaches to the exterior because its tree has at least two leaves. Thus the complement consists of those disks, chains of annuli, and chains of annuli ending in one Möbius strip.

There are m−4 tree disks, by the corner-graph degree identity. If A,B denote the number of complementary annuli and Möbius strips, then

    c=m−4+2A+B.                               (R)

Here c counts endpoint classes and m counts paired exterior intervals. This is a combinatorial boundary-count identity, not an Euler-genus inequality.

Map the complex to the theta graph with an edge for each owner. Both level graphs are connected, so the image of its loops generates the free group F2. The image of N loops and the complement bridge/core words therefore generates F2. Boundary-word sums in the abelianization of the N graph have even coefficients (zero for coherent orientations). A Möbius boundary is a square of its core; an annulus identifies its boundary words up to bridge conjugation and sign. This gives the formerly surface-based constraints by word algebra.

In mixed infinite-order signs the rotation-parity character rules out c=m−4 and c=m−3 directly, the latter by canceling 2 in free abelianization. In the preserving regime the complementary annulus forces two nonidentity endpoint rotations. The oriented boundary words sum to zero. If the bridge reverses, its conjugate identifies the two oriented words without inversion, so 2C=0 in Z², hence C=0. The commutator subgroup of rotations in U12 extended by a reflection lies in U6; order4 is impossible and the two endpoint rotations must be half-turns. If the bridge preserves and the relative rotation image is infinite abelian, the N abelianizations lie on one line and the bridge lies off it. The integral Heisenberg commutator gives det(C,T)=0, forcing C=0 and contradiction.

This is strictly weaker in prerequisites than a classification theorem for the entire glued surface. It retains the finite local disk and strip model and its orientation data.

### 2.3 A permutation proof of planar localization

With preserving returns, take sigma to be the two directed exterior successor cycles (T positive and S negative), and pi the matching involution. Endpoint classes are the cycles of sigma pi. Each transposition either joins two cycles or splits one. As some cross pair exists, there is at least one join. Hence c<=m and c≡m mod2.

When c=m, in every ordering of the transpositions exactly one join occurs. Start with a cross pair, then a same-T pair or another cross pair. If their T attachments are on distinct T sides, the next split separates the T tips into two cycles; these can never rejoin. But the T tips all belong to one tree boundary. Therefore all T-T pairs stay on one side individually, and all T-S pairs lie on one common T side. Similarly an S-S pair applied first creates two cycles; cross pairs cannot meet both, or there would be two joins. This replaces the sphere embedding/separation proof and yields the same localization and barrier statements using permutations only.

### 2.4 Two finite algebraic separations

For a matrix M over a subfield K of R, if a is outside K and Mx=b0+a b1 has a real solution with b0,b1 in K, then both right-hand sides separately lie in the image over K. Indeed any K left-null vector annihilates both by independence of 1,a. This is just Gaussian elimination, not an arbitrary linear projection on R.

First apply it to the finite vertex/translation/collinearity equations of the entire synchronized diagram. When the motion matrices have rational angles, they and the normalized outer directions generate a finite totally real field. The elementary recurrence P_n(z+z^-1)=z^n+z^-n shows that the roots of P_n−2 are real, and gives total reality of the cosine fields. Eisenstein for X^4−3 excludes a. The separated configuration leaves the T side totals unchanged and collapses the S tips; the endpoint determinant sum then cancels piecewise but has nonzero T outer sum, contradiction. The algebraic input of total reality remains essential to this particular argument.

Second, under identity endpoint holonomies and c=m−2, choose an orthogonal frame at each endpoint class and transport it consistently to each physical vertex. Define the maps

    d0 : R^(2c) -> R^(2m)   (potential differences)
    d1 : R^(2m) -> R^4      (two face closure sums).

Paired vectors have opposite directed sense after the linear transport, so d1 d0=0. A same-face nontrivial rotation and a cross edge force d0 injective and d1 onto. Hence

    dim ker d1 = 2m−4 = 2c = dim im d0.

The sequence is exact at the middle vector space. Now use only the integer side incidence matrix and irrationality of a. Its positive real length solution separates into signed rational solutions, one of which has all T totals2 and S totals0. With actual tangent directions it yields an element of ker d1, therefore potential differences. Endpoint determinants cancel in these potentials on every pair, but the sum of the face determinants is 2h. Contradiction.

This second argument replaces the full torus/universal-cover field projection proof. It needs no field generated by angle entries, and establishes an obstruction via real finite-dimensional linear algebra plus rational side equations. Note that it does not assert individual subinterval lengths are preserved or vanish, only their side totals.

## 3. A common local language for the terminal proof

For any perfect matching of exterior intervals preserving endpoint-class pairs, the number of occurrences of every unordered pair of endpoint classes is even. This remains true after removing any collection of entire matched pairs. A singleton exterior vertex is precisely the fixed common endpoint of a reversed adjacent pair; the other two endpoints lie in one class. A three-vertex class has a degree-two triangle of flag links. These facts combine lengths and angular charge constraints directly.

The proof still treats the two possible values m=6,7 separately because their flat-count inventories differ (five versus seven). This is not a finite diagram enumeration. The exact counts reduce m=6 to the maximum-degree-two case or one branching side on T/S; m=7 reduces to the number of full S sides. The former branching T all-full-cross case is now an immediate parity contradiction in Y. The last seven-pair case is excluded by a unique UU interval and a unique VV interval among the remaining four S intervals, rather than by contraction and permutation sign.

The full proof of all these cases is included in COMPRESSED-PROOF §§8–9. AUDIT §6 checks their exhaustiveness, including the pre-half-turn c=m regime.

## 4. Generalizable principles

These are conditional mathematical theorems for finite synchronized diagrams, not claims that the Dudeney rank/synchronization bounds hold for every polygon pair.

### 4.1 General polygon corner charge

Consider two polygonal disks P,Q, a common dissection with an actual finite synchronized whole-arc incidence, and a connected component C of its bipartite corner graph. At ordinary interior sites there are at least two owners, an exterior original junction has degree at least two, and an added exterior cut has degree one. Let F_X count all flat exterior vertices, K_X count added cuts, sigma_X count split tips, and b_X=sum(deg(v)−2 over degree>=3 vertices) in placement X. For each polygon tip v write theta_v for its full target wedge. Sum shifted corner angles pi−alpha over the two placements. Each interior site contributes its degree excess; each flat junction contributes one plus that excess, an added cut zero; each tip contributes 1−theta_v/pi and additionally 1 if split, plus any degree excess. Thus

    sum_P(1−theta_v/pi)+F_P−K_P+sigma_P+b_P
      = sum_Q(1−theta_v/pi)+F_Q−K_Q+sigma_Q+b_Q.

If l counts leaves then b_P+b_Q=l−2+2beta; and

    l = t_P+t_Q−sigma_P−sigma_Q+K_P+K_Q.

Eliminate b_Q and the tip counts:

    F_P−F_Q + 2(b_P−K_P+sigma_P)
      = sum_P(theta_v/pi)+sum_Q(2−theta_v/pi)−2+2beta.     (G)

Only tips in C enter the sums. In the Dudeney orientation all T tips are unsplit, so (G) is (C). This may be useful for other polygonal targets whose tip angle congruences force particular vertices into the same component. It tolerates reflex target angles provided the actual local incidence and sector hypotheses hold. It also works with higher owner degrees, counting their excess, not treating every branching site as degree three.

The summed graph identity gives sum_C(1−beta_C)=(L−B)/2 for the whole corner graph, where L counts leaves and B total degree excess. If ranks are at most one, this is the number of tree components. If every tree has an exterior leaf and the complementary middle strips have whole boundaries, the strip relation generalizes to c=(L−B)/2+2A+B_Mobius. No assertion that every polygon pair has rank at most one is made.

### 4.2 Finite vector exactness for more than two faces

Abstractly let f oriented polygon face cycles have a perfect pairing of their m interval pairs, with rotation transport A_e and opposite boundary order. Assume all endpoint-class holonomies identity. Form the face graph with one vertex per face and one edge per pair (loops allowed), labeled by its rotation transport. If this graph is connected and some cycle has nonidentity rotation product, the vector difference and face closure maps over R are

    d0 : R^(2c) -> R^(2m),
    d1 : R^(2m) -> R^(2f).

To see injectivity of d0, a zero difference makes every face's vertex values one constant vector in its frame. Pair relations propagate that vector by the edge rotations around the face graph. A nonidentity rotation in dimension2 fixes only0, so all constants vanish. For surjectivity of d1, a cokernel covector has the same propagation relation by the orthogonal edge rotations (transpose in the annihilator equation). The same nonidentity cycle forces zero. Thus d0 injective, d1 onto, d1 d0=0; in particular c<=m−f. If c=m−f, exactness follows and all closed compatible paired-vector assignments have total oriented determinant area zero. The conclusion uses only finite vector spaces, no curvature or surface classification.

For two polygons with side lengths proportional within each polygon over a coefficient field K, but with scale ratio a outside K, the integer side-pair incidence system permits separation of the two scales over K. A closed assignment retaining one polygon's side totals and killing the other's has nonzero determinant area if the retained polygon has nonzero area. Hence such a pairing cannot satisfy the above exactness hypotheses. Directions may be real and need not lie in K. This is a reusable obstruction for exterior matchings of similar-scale-incommensurable polygon pairs; the geometric task is to force the endpoint inventory and identity holonomies. It is not an unconditional lower-bound theorem for arbitrary P,Q.

### 4.3 Rigid gap saturation lemma

The gap argument isolates a useful geometric principle independent of T/S angles: for finitely many compact parametrized Jordan circles with two finite-mark piecewise-isometric ordinary matching systems, any proper closed invariant saturation closure with positive-length exterior gaps has finitely many complementary gaps, if every regular periodic orbit is disjoint from the seed saturation. A gap not meeting a mark preserves its diameter along ordinary matching. Positive diameter packing forces a repeat unless it meets an exceptional gap; the fourth-power arc-stabilizer bound rules out a repeated gap meeting the closure of the seed saturation. Hence all gap diameters come from finitely many marked gaps. This converts an arbitrary closed saturation into finitely many material arcs and points. The subsequent even-port argument forces active junctions if the saturation is infinite.

The hypotheses are important: local inverse invariance, proper closure, finite marks, and exclusion of regular periodic components from saturation. Other dissection problems might have many active triples or higher branch excess, so the Dudeney crossing contradiction need not generalize automatically.

## 5. Dependency delta and next boundary

| Mathematical interface | Round 02 | Round 03 |
|---|---|---|
| Wild Jordan geometry | R2 and R4/R5 references | Restated proof, standard boundary orientation |
| Synchronization | first return + full Connected/run inventory | parity of physical atoms + direct two-infinite-pass contradiction |
| Surface bound | Euler genus and complementary surface classification | strip-chain identity (R) |
| Planarity localization | embedded sphere separation | transposition join/split |
| Planar contradiction | many j_T,j_S,s,k subprofiles | charge (C) and endpoint counts |
| Rational-angle obstruction | real vector-space projection | finite coefficient-system separation |
| Identity holonomy | second field projection plus torus potential theorem | rational length separation and finite rank exactness |
| Exceptional holonomies | surface group presentation and exact rotation order | boundary-word sum, bridge conjugacy, U6 commutator bound |
| Final exclusion | many component-specific charge arguments | common (C), edge-type parity, separate 6/7 structural cases |

The new proof increases self-contained exposition in one file; it is not a claim that a simple word/line count against the old integrated summary measures mathematical compression. Specialized prerequisites and the kinds of required machinery are reduced. The remaining substantial obstacles to still further compression are the arbitrary-curve residual finiteness argument, the finite strip construction, and the first totally-real coefficient separation. Generalizing the graph rank bound beyond three owners is open here.

The mathematical chain for the lower bound is complete as presented, with the active source arguments checked and incorporated into one replacement proof. No formal validation or independent referee review was performed. The upper witness and unrestricted-finite-k area theorem remain existing results. All proofs use actual whole-arc matches, not a polygonal approximation of the pieces. The standard topology and field inputs are explicit; no finite cover/pairing search enters any proof.
