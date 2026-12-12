# Round 04 — Physical owner rigidity, anchored return words, and robust transport cuts

2026-12-12 JST. Independent paper research; same model as Theory R1–R3. Pieces are arbitrary closed Jordan disks, exact covers with disjoint ambient interiors in both placements, all individual Euclidean isometries (including reflections), possibly positive-area boundaries. No finite synchronized internal subdivision, finite general internal orbit, polygonalization, or boundary-measure assumption on pieces.

## 0. Results and status

The round obtains physical, rather than merely scalar-length, reductions of the two remaining triangle/nonagon profiles. It does not close the entire four-piece problem.

**New general results:**

- **AHR (actual owner-word angular rank).** After cross alignment, the actual finite exterior return words give signed integer linear equations in the angles of the individual owner motions. Full column rank pins every linear part to a real cyclotomic field. In particular, if the graph on owners supplied by *two-congruence same-cap returns* is connected, a single crossing word (of any odd length) supplies the missing rank. For a negative-conjugate pair with only disks, annuli and Möbius bands as complements, this physical configuration is impossible. Affine word peeling is an independent, stronger way to determine actual translations as well as angles.
- **LONG (long-carrier intersection).** Two straight boundary segments of sufficient length inside a circumdisk must intersect transversely if their directions differ sufficiently. This controls actual intermediate carrier occurrences in return words, not just exterior intervals. For square/octagon no owner can have two perpendicular length-square-side boundary segments anywhere in its square placement. For the triangle/nonagon residual, long segments of length L-1 have pairwise acute direction difference less than 40 degrees in the nonagon placement.
- **CORN (length-colored terminal sectors).** Unsplit exterior corners transport their exact angles and both regular-band lengths until a first physical multi-site or exterior stop. Same-level stops have complementary angles. A pure same-cap corner cannot terminate at an opposite simple exterior root, and a through-state branch cannot receive a reflex sector. Adjacent terminal sectors must have equal band lengths along their common ray. This gives a joint angle/length/physical-resource obstruction.
- **SEP (physical boundary separators).** Alternating boundary anchors of different owners are forbidden by Jordan crosscut separation. If every owner has a positive exterior arc, the interior physical seam graph is a forest and its number of components is exactly J-k+1, where J counts true boundary roots.
- **AH (area Hall transport cuts).** Exact area Hall inequalities for arbitrary measurable source sets, incorporating forbidden domains and tight-cut propagation. Strict deficits persist under sufficiently small perturbations of the actual isometries, without preservation of any word identity. A strict deficit implies a finite OHC orbit witness via Følner sets. An explicit open motion family is excluded, including a tuple whose relative translation subgroup is dense. This is a physical local-transition obstruction, not an argument against density itself.

**New concrete results for (3,9).** Use the exact R2/R3 residual, with triangle side L, nonagon unit side, W=4, C=3, two disks and one annulus. The two remaining long-order types are denoted A (doubly split side incident to zero-flat tip X) and B (inner cross on opposite side YZ).

- In type A all four pieces touch triangle tips; the split tip Z, the three true open-side roots, and exactly two internal trivalent branches give a connected two-branch seam tree. The doubly split side has exactly one true root and one added cut.
- In type B, if a triangle tip is split, it cannot be X. Up to interchanging Y,Z it is Y, its group must be the annulus, the inner-cross side has one true root and one added cut, and the same two-branch tree is forced. If no triangle tip is split, both inner-cross-side flats must be true roots and the fourth piece must own the central unit interval on that side.
- In both types, X is unsplit, so its two unit crossing intervals cannot both be direct congruences. At least one actual crossing itinerary uses at least three congruences.
- Whenever all four pieces touch triangle tips, all four must also own positive exterior arcs in the nonagon. Every owner has at most three complete nonagon sides; at most two owners can have three. Any such three-side owner has its triangle tip image at a nonagon vertex, and owns a consecutive three-edge path beginning at that image. The nonagon seam graph is a forest with 4 to 6 true roots (4 or 5 in split type B).
- In type B at least one nonagon internal branch is necessary, in a disk group with a pure triangle-tip corner; if X is the annulus and no triangle tip is split, each of the other two disk groups needs an internal nonagon branch. Merely placing the resource at a double exterior root cannot realize these groups. Thus the all-crosscut nonagon topology is excluded.
- Additional physical motion subclasses are excluded by AHR and LONG, including simultaneous split-tip images at nonagon vertices two steps apart in type A. No claim that those subclasses exhaust the two residual types.

**For square/octagon**, the connected W=2 infinite-reflection residual must have a disconnected direct same-cap owner graph; the full signed owner-word matrix must be rank-deficient. A connected graph would pin the actual invisible angle, not merely the exterior form. LONG also gives a physical directional restriction on all length-square-side carriers. We have not eliminated the remaining disconnected owner graphs or the other W regimes.

No new complete pair exclusion, new unrestricted lower number, or exact minimum is established in R4. C12 and its eleven unresolved non-Dudeney pairs remain unchanged. The (3,6),(4,6),(4,8) intervals remain [4,5]. The principal advance is the actual finite physical topology and owner/angle restrictions for (3,9), and general tests for the remaining affine motion families. All results are paper proofs relative to pinned paper inputs, not Lean validation or independent referee audit. No new literature-priority claim.

## 1. Fixed inputs and conventions

The five specified files were retrieved at their immutable commits; the theory branch head was exactly the R3 commit before this round.

- [Theory R3](https://github.com/tara-sooo/math/blob/b842b0bdaa27cb94078722c6b19b83355cefaae2/research/regular-polygon-dissection-theory/ROUND-03.md), blob f603f2b2d59b5495463007218baa54bbaddc7a52. LSD, IRR, RAD/LINE/DENSE, §6.2 exact (3,9) length vector.
- [Theory R2](https://github.com/tara-sooo/math/blob/8dd9e4c5b2d1f7df8cd78f20f152780a4eec6500/research/regular-polygon-dissection-theory/ROUND-02.md), blob 7dbb9ba026aa6f8541039bec8b32b44e246d373b. CF, ETB, PD10, §4.2 remaining (3,9) orders, BWT, WOH.
- [Theory R1](https://github.com/tara-sooo/math/blob/4e15ef0f306bcb8f51d4325d851b29495db29c1e/research/regular-polygon-dissection-theory/ROUND-01.md), blob 0a009124a338fd5713dfaeb65f543f3b8befc6ab. REL, OHC and fixed-linear-part period feasibility.
- [Bounds R9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md), blob 19b6ece6036eee42c310271e043b4d0d9eba17cb. CORE-AB, ODD-ROT, §7 (3,9), §10 disconnected W=2 octagon, §11 FPROP.
- [Construction R3](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-03.md), blob c6b9cc0f556d9f65f2c9ccf6469e4e773a35370e. MFPROP; fixed-motion tests and restricted cyclic cutting graph search.

Earlier [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds) at the R9 pin were consulted selectively: R1 §§1.1–1.4 finite physical graphs, finite exterior carriers, owner cylinder surface, Klocal and local ledger; R2 §2.2 DFA_ext; R4 §§1–2 REACH and complete-side owner geometry; R5 §3 actual corner tracing; R6 §5.2 four-right-angle tracing and circumdisk bound; R7 §1 TR-gap/HSTAR; R8 §7 exact connected octagon residual. These are fixed paper inputs, not a new comprehensive audit.

Use S,T for the parents, P_i for source pieces and f_i(P_i) for target pieces, f_i:S-frame -> T-frame the actual owner isometry. The inherited finite exterior interface supplies freely paired nondegenerate exterior intervals, each regular return being a finite path alternating congruence and ordinary two-owner seam switches. Each open interval follows its entire itinerary by isometries; its closed endpoint images are obtained by continuity. A direct cross means one congruence. A direct same-cap pair means two congruences with one ordinary switch, necessarily between two distinct owners. No assertion of a uniform bound on general path lengths is used.

A true root is a physical multi-site on the exterior. A refined flat is either a true open-side root or an added return cut. At a true root with r inward seam germs, resource is r; at an internal physical vertex of degree d it is d-2. The total at each level is 2(k-1), hence 6 at k=4. If the exterior is smooth there and no true root occurs, its unique owner contains an exact local half-disk. At an unsplit genuine tip it contains the exact local parent sector. Local topology at branches is the finite physical graph topology of Bounds R1, not a tangent hypothesis.

For one complement P with t,v tips on the two levels and w refined flats, the resources p,q satisfy ANGLE/EULER. In (3,9) all three tip groups are (t,v)=(1,3), so p=q=(4+w)/2-chi(P). All statements about a physical site or a transported point belonging to a complement use the actual owner-cylinder construction, not just an abstract endpoint partition.

## 2. AHR: actual owner-word rigidity

### 2.1 Signed angle equations

Assume the exterior neighborhood N is connected. Align the cap frames by one actual crossing return isometry, so all regular cap side directions have rational-angle arguments in the resulting frames. This is the alignment of Bounds R2; it does not imply any individual actual owner motion has rational angle. In complex notation write each actual owner linear part as

    A_i(z)=exp(i theta_i) z               if delta_i=+1,
    A_i(z)=exp(i theta_i) conjugate(z)    if delta_i=-1.

Take delta_i as fixed for a proposed actual dissection. The linear multiplication rule for (theta,delta) is

    (theta,delta)(phi,epsilon)=(theta+delta phi,delta epsilon),
    (theta,delta)^(-1)=(-delta theta,delta).

Every actual exterior return word in the f_i and their inverses therefore has a phase

    sum_i b_ei theta_i (mod 2pi),  b_ei in Z.

The coefficients are signed occurrences, computed by multiplying determinants of the preceding factors in composition order; each individual factor contributes +1 or -1 to the coefficient of its owner. This includes inverses and mixed owner orientations.

The paired exterior interval and endpoint bit determine the return linear part in the aligned reference frames. Its phase is a rational multiple of pi because the cap directions are. Thus for the finite actual word matrix B=(b_ei),

    B theta = pi r + 2pi j,  r in Q^e, j in Z^e.      (AHR-EQ)

For fixed determinant choices and a fixed word list, full column rank forces theta_i/pi rational, by solving any nonsingular integer square subsystem. More generally the solution set is locally a union of affine translates of ker_R B, and modulo 2pi is a finite union of subtori/translates of dimension k-rank B (integer matrix kernel on a torus). This is a finite linear-algebra constraint on actual owner motion angles, not on merely the exterior holonomies. It needs the actual words, which the finite exterior interface guarantees exist but does not identify from an abstract matching.

If rank B=k, all actual owner matrices and cap directions are contained in one totally real cyclotomic field K. If the equal-area side scale square has a negative real conjugate in the real cap direction field, the scale L cannot belong to any such K extending that field: an embedding with negative square extends to K and would send an element L to a real square root of a negative number. If every complement is a disk, annulus or Möbius band, Bounds R2 DFA_ext now gives an impossibility. More generally one may use its stated common-affine-fixed-point hypothesis for higher-rank complements. We do not apply DFA_ext merely because the exterior matrices are finite, or because the ambient Witt form is split.

### 2.2 Direct same-cap owner graph (AHR-G)

Construct a graph D on all k actual owners. For every direct same-cap exterior return, join the two owners used by its two congruence steps. The two owners are distinct since the ordinary switch is between two different physical interiors. Keep the level and sign labels on its edges.

At a source-start same-cap pair the return is f_j^(-1) f_i, so the homogeneous angle row is delta_j(theta_i-theta_j). At a target-start same-cap pair it is f_j f_i^(-1), so the row is theta_j-delta_j delta_i theta_i. Each edge therefore gives a homogeneous equation theta_i=+/-theta_j on the kernel of the corresponding rows. For a connected component of D, either inconsistent signs around a cycle force all its kernel coordinates to vanish, or the kernel there is spanned by a vector whose entries are all +1 or -1. This follows by propagating one coordinate along a spanning tree and testing the remaining edges.

**AHR-G theorem.** If N is connected and D is connected, rank B=k, even if NO crossing return is direct.

Proof. If a sign-inconsistent cycle already gives zero kernel, the conclusion is immediate. Otherwise the kernel of the direct same-cap rows is one-dimensional with vector of entries +/-1. Any actual crossing word has an odd number of congruence factors. Its row evaluated on that kernel vector is a sum of an odd number of terms each +/-1, hence a nonzero odd integer. It kills the remaining kernel. QED.

This argument is valid for reflecting owner maps and return maps. It does not confuse the actual physical adjacency graph with D. Physical adjacency may occur only along curved or unused seam portions and need not create a direct same-cap return.

For several components of D, let balanced components be those with a one-dimensional sign-consistent kernel. Project all word rows onto their signed kernel basis. Full rank on these remaining coordinates suffices. In particular, modulo two the projected coefficient of a word in a balanced component is the parity of the number of visits to owners in that component. Full column rank of these parity rows over F2 is a sufficient condition for full real rank. This gives a particularly inexpensive physical word test for k=4. There is no presumption that every actual word has length one or two.

### 2.3 Affine peeling and the REL/LSD interface

If an actual cross is direct, its owner map f_i is determined as a plane isometry by the two matched endpoints and the actual interior-side condition (the open exterior interval has its inward half-disk). Similarly each direct same-cap pair determines a plane isometry f_j^(-1) f_i or f_j f_i^(-1) from the endpoints and bit. Given one owner map in a component of D, such edges determine all remaining maps of that component by composition/inversion, and cycles are exact affine consistency tests.

More generally, if a known actual return word has exactly one occurrence of an as-yet-unknown owner map or its inverse, all other factors being known, the word equation solves for that map uniquely by multiplying on both sides and inverting if necessary. Iterate this affine peeling rule; the sign/rank test above can also pin angles in cases where literal peeling stops. This is an exact noncommutative word calculation, not an inference from the number of exterior matches.

For a fixed actual finite order pattern, LSD gives a length family of dimension at most W-C over Q(L); if all residual lengths are fixed, every visible return affine map is explicitly known from its endpoints in the aligned frames. Thus each peeled owner isometry has known translation as well as angle. If some angles are fixed by AHR but not their translations, the actual finite word endpoint equations are linear in the translations for those fixed matrices. This is the finite affine realization problem in R1 REL. The remaining owner angle variables are the genuine invisible parameters, not freely chosen exterior matrices. Any candidate tuple must also satisfy the physical tests below. No Galois substitution in unknown affine motions is made.

### 2.4 Immediate consequences in the two trial problems

For the connected square/octagon W=2 residual, Bounds R8/R9 supplies one disk, one annulus, reflecting exterior and infinite actual relative linear image. The negative scale-square conjugate is 2(1-sqrt(2)). Hence D MUST be disconnected, and B MUST have deficient column rank. In particular a direct-return spanning tree on the four owners is impossible, regardless of how long the two crossing itineraries are. This is stronger than requiring a direct-cross anchor and a spanning tree. Also any collection of longer actual words with full signed angular rank is excluded.

For the (3,9) residual, N is connected, with two disks and one annulus; the negative conjugate is inherited from Bounds R9. Exactly the same exclusions apply. In both cases the condition rules out continuous hidden-angle families with the specified actual direct-owner connectivity, not just one numerical angle tuple. It does not prove that the actual D must be connected; indeed the remaining problem is to constrain the physically possible disconnected cases.

## 3. Physical geometric tests

### 3.1 Boundary and containment tests (SEP)

A nondegenerate straight segment lying in a Jordan-disk boundary has, at each relative interior point, a neighborhood where the local boundary is exactly a line and the interior is one open half-disk. This follows by separating the complementary compact part of a Jordan-circle parameterization away from the point. In particular:

- Transverse relative-interior intersection of two straight boundary segments is impossible, whether they belong to distinct owners (their local half-disks overlap) or to the same owner (its local boundary cannot have two crossing line directions).
- Positive collinear overlap of segments of distinct owners with the same local interior side is impossible.
- No point of a closed piece lies in the ambient interior of another piece: regular closedness gives interior points of the first piece arbitrarily near that point.

These elementary facts extend the physical tests of Bounds R4 §1.2. They do not require that seams away from the stated segments are straight.

**Boundary-anchor separation.** Suppose four distinct points a,b,c,d occur in cyclic order on the boundary of a Jordan parent. It is impossible for one owner to contain a,c and a different owner to contain b,d. A closed Jordan-disk parameterization gives a simple arc joining a,c with open arc in its interior, and similarly for b,d. Both open arcs are in the parent's interior; the first is a crosscut and separates the two other endpoints into opposite boundary arcs. The other arc must meet it in their interiors, contradiction. Shared endpoints are not claimed to be forbidden by this argument. The theorem can be used with forced open collars or exact exterior anchor points and does not require knowing the rest of the pieces.

**Exterior-all-owner forest theorem.** If every one of k owners has a positive-length exterior arc, the physical seam graph inside the parent, with true boundary roots as its boundary vertices and without the exterior polygon sides, is a forest. A cycle of seam edges is an embedded Jordan curve; its bounded inside lies inside the parent and contains some owner interior (finite Jordan boundaries are nowhere dense). An owner with interior inside that cycle cannot reach a positive exterior arc: its connected interior cannot cross the seam, and the closure of the inside meets the exterior at most at finitely many boundary roots. This contradicts the exterior-all-owner hypothesis. The same argument excludes loops. Every component of the forest meets the exterior, since an interior-only finite tree would have a degree-one vertex, while internal physical branch degrees are >=3. Auxiliary degree-two vertices may be suppressed.

If J is the number of true exterior roots, I the number of internal branch vertices, c the forest component count, and E_int its edge count, Euler for the graph with the exterior circle restored gives E_int=I+k-1. Forest counting gives E_int=I+J-c. Hence

    c=J-k+1.                                         (FOREST)

In particular J>=k. The formula holds with higher-valence roots, not only with simple leaves. If k=4, J=4, all roots simple and both remaining units of resource internal, the seam graph is either a four-leaf star or a tree with two trivalent branches. If the two units belong to distinct complementary components, the latter is forced. No claim of straightness of whole edges is made.

For a proposed tuple of motions and exterior ownership labels, every owned exterior interval and its transported copy must be contained in the corresponding convex parent. Endpoints suffice for segment containment by convexity. Any forced pair of segments with the crossing or overlap configurations above rejects the tuple. These tests use actual isometry images, not the affine exterior pair map unless it is the actual single congruence. They may be imposed in both placements simultaneously on the REL/LSD motion space. With fixed algebraic exterior coordinates these containment and strict intersection tests are finite semialgebraic conditions on orthogonal matrix entries and translations, but this round does not carry out quantifier elimination for all surviving words.

### 3.2 LONG: intersection of long straight carriers in a disk

Let a disk of radius R contain two segments, each of length at least l>R, and let alpha in (0,pi/2] be the acute angle of their supporting unoriented lines. Put

    h=sqrt(R^2-l^2/4).

If l>2R no such segment exists. Otherwise the distance of either supporting line from the disk center is at most h: its chord length is at least l. On either line use signed coordinate from the perpendicular foot of the center. The segment contains the centered coordinate interval [-(l-R),l-R], since its endpoints lie between -R and R and differ by at least l.

Orient the lines so their direction dot product is cos(alpha)>=0. If their signed perpendicular distances to the center are d_1,d_2, solving for the intersection gives a coordinate on either line of absolute value at most

    h (1+cos(alpha))/sin(alpha)=h cot(alpha/2).

Consequently

    l-R > h cot(alpha/2)                             (LONG)

implies a transverse intersection in the relative interiors of both segments. Thus any collection of actual straight owner-boundary segments in a disk must obey the opposite weak inequality for every nonparallel pair. This includes segments along intermediate steps of actual finite regular return paths. It also applies when the two segments come from the same owner. The estimate uses no bound on the number of carriers or their order.

In particular perpendicular segments of length l cannot coexist if l>8R/5, by squaring l-R>h. This extends the earlier 8R/5 T containment argument to completely separate segments with no common endpoint. For square/octagon the square side a and octagon circumradius R satisfy a^2/R^2=2 sqrt(2)>64/25. Therefore no physical owner in the square can carry two perpendicular straight boundary segments of length at least a: their congruent images in the octagon would violate LONG. Likewise any two such segments already in the octagon cannot be perpendicular. In the connected W=2 residual, the same-cap full-square-side pair has length a; every intermediate occurrence of that pair must respect this condition, including occurrences not on the square exterior. We have not proved that a surviving itinerary necessarily creates such a perpendicular pair.

For triangle/nonagon normalize the nonagon side to 1 and set

    R0=1/(2 sin(pi/9)),
    L=sqrt(9 cot(pi/9)/sqrt(3)),
    l=L-1, s=(L-1)/2, b=(L+1)/2=s+1.

Exact rational bounds verified in §8 are

    3.7784<L<3.77841,   1.46190<R0<1.46191,
    l>1.9 R0,   tan(pi/9)^2>39/324.

Hence h/(l-R0)<sqrt(39)/18<tan(pi/9). LONG shows that two length-l owner boundary segments in the nonagon cannot have acute line angle >=40 degrees. In particular no owner can carry two length-l boundary segments at a 60-degree line angle anywhere in the triangle (their images would violate this). This strengthens the two-rays-at-one-tip bound by dropping the common-endpoint condition.

A further useful vertex version: if a segment of length l starts at a nonagon vertex P, the angle beta from the inward radius satisfies cos(beta)>=l/(2R0)>.95>cos(pi/9), since the other endpoint is in the circumdisk. Thus beta<20 degrees, and its direction makes an angle >50 degrees with either incident nonagon side. If the length is b instead, b/(2R0)>cos(2pi/9), giving beta<40 degrees and angle >30 degrees from either side. These statements use only the mandatory endpoint and disk containment.

If two length-l segments begin at nonagon vertices two steps apart, their inward radii differ by 80 degrees, and the segment directions deviate by <20 degrees each. Their angle modulo pi is therefore acutely >40 degrees (the directed difference lies between 40 and 120 degrees). This is forbidden by LONG. In type A of the (3,9) residual the two owners at the split triangle tip Z each have a length-l exterior ray. Their images of Z cannot both be nonagon vertices separated by two steps. In particular this eliminates the corresponding two-anchor subfamily if these vertices are the two pure short-circuit tips. We do not assume either image must be a vertex, nor that the pure circuit has step distance two.

### 3.3 Two-ray containment and opposite-side exclusion

For an equilateral triangle with side L, altitude h_T=sqrt(3)L/2, an owner containing a tip cannot touch the opposite side whenever h_T exceeds the other parent's diameter. For equal-area regular n-gon with n>=5 this always holds. Indeed with common area A, h_T^2=sqrt(3) A. For n>=6 the circumdiameter squared is 8A/[n sin(2pi/n)] <=8A/(3sqrt(3))<sqrt(3) A (monotonicity of sin x/x). For n=5 the diameter squared is 8A sin(2pi/5)/5<8A/5<sqrt(3) A. This is stronger than just the familiar no-two-triangle-tips-per-owner bound. We will use it to identify actual owners of all refined side segments when all four pieces touch triangle tips.

For the nonagon normalization above, an owner cannot contain a triangle tip together with points at distances l and b along its two adjacent 60-degree rays. The triangle on these three points is acute: the two other cosines have positive signs since l>b/2 and b>l/2. Its minimal enclosing disk is its circumdisk; the circumradius equals the opposite-side length divided by sqrt(3). The squared opposite-side length is

    l^2+b^2-l b = (3 L^2-6 L+7)/4 > 3 R0^2.         (LB-NO)

The strict inequality was checked in §8 using rational bounds. Thus no enclosing disk of radius R0 exists. This is a constraint on three owned points, regardless of whether the whole segment from the tip to either point belongs to that owner. It will exclude isolated third-owner touching at some true roots as well as long boundary reach.

For completeness the standard acute-triangle minimal disk fact follows because its circumcenter is a convex combination of its three vertices with positive weights: for any proposed center, the weighted average of squared distances to those vertices is the circumradius squared plus the squared displacement from the circumcenter, so at least one distance is no smaller.

## 4. CORN: actual corner terminal sectors and length colors

### 4.1 Corner transport with no general internal-orbit assumption

Start at an unsplit genuine exterior tip with angle theta in (0,pi), and its two adjacent regular exterior intervals. Its owner contains an exact local sector with two straight collars. Transport the endpoint and both closed intervals by its owner congruence. If the endpoint is at an ordinary two-real-owner seam, switch to the other owner; both collar germs coincide there with opposite interior sectors, so the angle becomes 2pi-theta. Continue until the first physical multi-site or exterior stop. The process terminates in finitely many steps: until the first such stop, both collars follow the same ordinary sequence, and either adjacent regular exterior interval has its actual finite return itinerary. An endpoint cannot be continued past the final exterior arrival without meeting a stop. This is the finite-corner-tracing mechanism of Bounds R5/R6/R7, now used for simultaneous length colors and terminal resource restrictions. It is not a claim about arbitrary internal corner orbits.

At the first stop the transported two nonzero straight collars bound a real owner sector of angle theta if the stop is at the opposite placement, or 2pi-theta if at the same placement. Count congruences and ordinary switches: there is one fewer switch, and each switch complements the angle. Distinct starting physical sectors with disjoint ordinary paths cannot arrive at the same terminal sector; reverse the ordinary path from that sector to recover its first other stop. In particular traces from distinct unsplit exterior tips to terminal non-exterior sectors are injective. The statement is also usable from a physical branch/root sector whose two collars have already been certified as actual regular-band endpoint rays: following either known finite band gives the same finiteness and reversibility.

A transported corner arriving at an exterior site must fit that parent's full local angle. A same-level reflex angle 2pi-theta>pi cannot fit any convex exterior site. A different unsplit opposite regular tip has a different exact angle; an unsplit added flat has angle pi; neither can absorb theta. If both original incident flags have SAME-CAP returns (call this a pure corner for this argument), then an opposite-level stop at a simple exterior root is impossible: each real owner sector at such a root touches an exterior ray, so one of the two adjacent regular intervals would terminate at the opposite exterior, a crossing. Thus pure corners require either a same-level internal branch, an opposite-level internal branch, or an opposite-level root with at least two inward seam rays and a sector between two internal rays.

At an internal branch with a straight-through owner (through state), that owner's exact sector is a half-disk. All other sectors occupy the remaining half-disk. No sector there can have angle >pi, hence no same-level reflex terminal can be absorbed there. In particular:

**Through-blocking consequence.** If a pure unsplit corner's complementary component has no source internal branch except one known through-state branch, and every opposite exterior root in the component is simple, then at least one opposite internal branch must occur. If there is not even a source internal branch, the same conclusion holds. Without the simple-root hypothesis, a middle sector at an opposite higher-valence root is the other alternative and needs separate analysis.

These assertions use actual sectors; they do not infer local Euclidean angles at other wild branch germs.

### 4.2 Length-color capacity

Retain the two full regular interval lengths as labels on the collar rays along a traced corner. They are carried unchanged until the terminal sector. If two traced terminal sectors at one physical branch are adjacent across a common seam ray, the labels on that shared ray must be equal, indeed they belong to the same actual paired exterior band. To see this, choose a point sufficiently close to the branch on the ray, inside both transported open regular intervals. The ordinary seam switch between the two local owners connects their two regular paths. Such regular paths are unique and freely pair their exterior starts; thus the two band IDs coincide, and their lengths agree. One must not confuse equal numerical lengths with equal bands; equality of length is only the weaker test used here.

For an internal trivalent branch all pairs of distinct sectors are adjacent. Two traced sectors whose sets of incident lengths are disjoint cannot terminate at that branch. At any internal branch of degree d, if some traced sectors of one length class and some of a disjoint length class are present, at least two other sectors must separate the two classes in the cyclic sector order. Hence if their numbers are u,v>0,

    u+v <= d-2.                                     (COLOR)

The separating sectors may be traced mixed-length sectors or as-yet-unknown sectors. This is an actual finite physical obstruction combining angles and regular interval lengths. It is not a bound on all branch angles in the dissection.

For example a triangle corner with pure incident lengths l,s (both >1 in (3,9)) cannot share a nonagon trivalent terminal branch with a traced nonagon unsplit tip whose two whole-side flags have length 1. This restriction survives an arbitrary invisible rotation because the lengths are exact and actual. A degree-four branch could put the two sectors opposite each other; it is not ruled out by COLOR alone.

## 5. Triangle/nonagon: exact physical reduction of the remaining two orders

### 5.1 Fixed scalar and complement data

Use the residual proved in Bounds R9 §7.3, sharpened in Theory R2 §4.2 and R3 §6.2. There are three complementary tip groups X,Y,Z, each with one triangle tip and three nonagon tips. The groups are named by their triangle tips. X has no flats; Y,Z each have two. There are two disks and one annulus. All flats are long, all nine nonagon sides are whole intervals. The two crossing intervals at X each have length1, one on each incident full side. Exactly one unit interval crosses on each triangle side. The two singly split sides have noncross residuals l=L-1, paired to each other. The doubly split side has two noncross residuals s=l/2 paired to each other. Total W=4,C=3, scalar length freedom zero. The annulus has a pure boundary circuit of two nonadjacent nonagon tips and another mixed circuit. The linear holonomy of the former has order9, so by R3 DENSE the actual relative translation subgroup is dense.

The two possible long orders:
- **A**: doubly split XY, ordered from X: unit cross, s, s; both flats belong Y. The two adjacent s intervals pair with the same directed endpoint order. On XZ and YZ the unit intervals start at X and Y, respectively, and both flats belong Z. The two l intervals end at Z. The prior physical bound forces Z split, hence Z is annulus (R2 §4.2).
- **B**: doubly split YZ, ordered from Y: s, unit cross, s; the near-Y flat belongs Z and the near-Z flat belongs Y. On XY and XZ the unit crosses start at X, the flat on XY belongs Z and on XZ belongs Y, respectively. The l intervals end at Y and Z.

Every full triangle side has a genuine open root (no one owner contains two triangle tips). All these assertions are inherited except for the subsequent physical restrictions. We do not reconstruct the remaining short-side pair matchings or assume direct returns. Each physical owner containing any triangle tip contains no other such tip, by the diameter bound.

### 5.2 Type A: exact triangle two-branch tree

Z is split by the inherited l,l two-ray containment (l>sqrt(3)R0). Since there are four owners and three tips, exactly two owners contain Z and one each contains X,Y. All four owners touch triangle tips; X,Y are unsplit; Z is a simple split tip with two owners.

The opposite-side exclusion (§3.3) says neither Z owner can touch the open side XY. Only X-owner and Y-owner can occupy it. There are exactly two refined flats on XY and at least one genuine open root. Any genuine root there is simple because no third owner can meet it. With exactly two available owners, adjacent physical exterior intervals have different labels. Since the labels at the ends are distinct, the number of true roots is odd. There is exactly one true root and one added cut. (No alternation assertion is made about added cuts.) The other two sides each have precisely one refined flat, necessarily a genuine root.

Local p=q values are p(X)=1 (disk, w=0), p(Y)=2 (disk, w=2), p(Z)=3 (annulus, w=2). At Z its split tip and two singly-side roots consume all 3 triangle resource units; both roots simple. Y has precisely one true root on XY, simple, and its tip unsplit, so its remaining resource unit is one internal trivalent branch. X has no split or root, so its sole resource is another internal trivalent branch. All four true boundary roots are simple. Thus the actual triangle physical seam graph is a connected tree with four boundary leaves and two trivalent internal branches, one in each disk group X,Y. This follows from FOREST; no assumption of straight internal edges.

The precise reaches on incident sides are now known:
- If the true XY root is the first flat (at distance1 from X), X's two reaches are 1,1, Y's are l,1. Both s intervals on XY are owned by Y.
- If the true root is the second flat (at distance b from X), X's reaches are b,1 and Y's are s,1. The s intervals belong to X and Y respectively.
- Each of the two Z owners has its length-l ray on one incident side, and no point other than Z on the other incident side. This follows because each singly split side has exactly the two simple-root-adjacent owners.

These are reaches to *true physical roots*, not just the refined return lengths. If both s intervals are owned by Y, their same-cap return cannot consist of two congruences: that would require two distinct owners. It uses at least four congruences. In the other root position the unit cross on XY ends at an added flat, so that crossing cannot be direct: the source owner has a local half-disk there, which cannot map inside a nonagon tip's 140-degree wedge. This gives an actual itinerary lower constraint beyond the scalar side graph.

### 5.3 Type B: opposite side, split/no-split dichotomy

First observe that if a side YZ has only one true root, one endpoint owner holds both the adjacent s interval and the inner unit cross, hence contains a point at distance b=s+1 along its incident YZ ray. Its corresponding tip also has a length-l noncross interval along the other incident side. If that tip is unsplit these belong to the same owner, contradicting LB-NO.

Case B1: a triangle tip is split. As in type A this uses all four owners, exactly one split tip, two owners there. The X-owner(s) cannot touch YZ by the altitude obstruction. If both refined flats on YZ were true roots, the inner unit interval would be owned by an owner different from each endpoint-interval owner. It cannot belong to any X-owner. If the split tip is Y (respectively Z), the only remaining candidate is its other owner, who contains the tip and the length-l ray on XY (respectively XZ). The farther endpoint of the inner interval is at distance b from that tip along YZ, again violating LB-NO, even if there is no intervening owned boundary arc. If the split tip is X, no candidate exists. Thus YZ has exactly one true root. Its owner of the inner unit must be at the split tip by the first observation. Consequently X cannot be split.

Interchange Y,Z if necessary so Y is split. Then the Y-owner on YZ owns the initial length-b interval; the true root on YZ is the near-Z flat, belonging to Y. The other flat (near Y, belonging Z) is an added cut. The other true root in Y is on XZ. The split tip Y plus those two roots require p(Y)>=3, so Y is the annulus and p(Y)=3 exactly. The two roots are simple; this also follows from their exhausted group resource. The remaining true root on XY is in Z group and is simple: the extra Y-owner with length-b ray along YZ cannot even touch the XY root, since its distance from Y is l on the other incident ray (LB-NO). No other owner can touch there; Z is opposite XY and its tip-owner cannot touch that side. Similarly the Y-owner on XY cannot touch the true YZ root by LB-NO. X is opposite YZ. Thus exactly the four true boundary roots are simple.

The group ledger now forces one internal triangle trivalent branch in X (p=1, w=0), one in Z (p=2, one simple root and unsplit tip), and none in Y (p=3 exhausted). Again FOREST gives a connected two-trivalent-branch tree. The exact reaches of the four owners are:
- X: 1,1;
- unsplit Z: l,s;
- split Y-owner on XY: length l there, absent other incident ray;
- split Y-owner on YZ: length b there, absent other incident ray.

The absence of the other ray beyond the tip follows from the simple-root ownership just proved. There are no additional physical boundary roots on those sides. The source added cut lies in Z group, and the only internal triangle branch in that group is its trivalent branch.

Case B2: no triangle tip is split. There are three distinct tip owners and the fourth contains no triangle tip. Both YZ flats must be true roots by LB-NO. The middle unit interval is owned by the fourth owner: neither endpoint owner can occupy it across a true root, and X cannot touch YZ. Thus all four owners have a positive exterior arc in the triangle. The tip reaches are X=(1,1), Y=(l,s), Z=(l,s). Even an isolated touch at the farther YZ root by Y or Z is impossible by LB-NO, so these are exact initial reach segments with no extra points on their incident full sides beyond them. On XY/XZ there is only one root on each side, and X,Y/Z own the adjacent open intervals. The fourth owner could in principle touch these roots as an extra owner; we do not assume they are simple except when the component resource forces simplicity.

The seam graph in B2 is a forest by SEP and is connected since J=4. If all four roots are simple, the two remaining resource units may give a degree-four internal branch or two trivalent internal branches; if some roots are higher-valent, their extra resource reduces the internal budget. We do not discard these alternatives.

### 5.4 Direct-cross impossibility at X

In both types A,B, X is unsplit. Its two unit crossing intervals lie on its two incident triangle rays and are owned by the same actual X-owner. If both crosses were direct, that owner's isometry would map the two intervals meeting at X to two whole nonagon sides meeting at the same vertex. Their angle would be 60 degrees, but adjacent nonagon sides make an interior angle of 140 degrees (and the two distinct images cannot be the very same side under an injective isometry). Contradiction.

Hence at least one of those two crossing itineraries is indirect and has at least three congruence steps. More generally this proves that at an unsplit convex tip of one regular parent, two incident cross intervals that map to two whole sides of a different regular parent cannot both be direct. A direct cross ending at a nonagon tip also cannot start at an added flat, as in §5.2. These are physical-word exclusions, independent of the signed group algebra.

### 5.5 Whole-side owner rigidity for both split patterns

We now use physical owner geometry at the opposite parent. A triangle-tip owner is contained globally in the image of the closed 60-degree triangle wedge at its tip. Its image apex P belongs to the nonagon. If P is not a nonagon vertex, it is strictly inside the circumdisk. Any two nonagon vertices separated by at least three cyclic steps (shorter distance) subtend an angle strictly greater than 60 degrees at such a P, by the inscribed-angle theorem (the minimum in the closed disk is on the major circle arc, with equality only on the circle). Among any four nonagon vertices two have separation at least three: otherwise, choosing one at index0, the other three must lie among 1,2,7,8 and some two would have cyclic distance >=3. Thus the owner has at most three nonagon tips, and at most two complete nonagon sides, if P is not a vertex.

If P is a nonagon vertex, the rays from P to the other eight vertices occur at angle increments of 20 degrees in its local 140-degree sector. Four other vertices in a 60-degree wedge require four consecutive rays, spanning its full angle. The two extreme rays must be the actual wedge boundary rays. Their chord lengths from P are among

    c_1=1, c_2 in (1.87,1.89),
    c_3 in (2.53,2.54), c_4 in (2.87,2.89).

All exact positive triangle reaches established in §§5.2–5.3 belong to {1,s,b,l}, with s in (1.38,1.40), b in (2.38,2.40), l in (2.77,2.79). Only 1 coincides with any chord length. If an owned nonagon vertex lies on a wedge boundary ray, its distance is exactly the corresponding physical reach: along the initial closed segment it cannot be strictly interior to the segment because a nonagon vertex is extreme; beyond that segment there is no additional point of the owner on the ray (the exact reach statements above). An absent ray has only the apex. Therefore four other vertices would require two distinct length-1 chords from P along directions separated by 60 degrees, impossible (the two length-1 chords subtend 140 degrees). The total number of nonagon vertices is at most four.

This reasoning also applies to the three unsplit tip owners in B2, using their exact reach statements. It proves:

    each triangle-tip owner has at most 3 whole nonagon sides;
    if it has 3, its apex is a nonagon vertex and the sides
    form a consecutive 3-edge path starting at that vertex. (THREE-SIDE)

Indeed three edges on the nonagon cycle with at most four vertices must be a connected three-edge path. The apex is among its vertices, and cannot be an interior vertex of the path since the two adjacent side directions subtend 140 degrees outside its wedge capacity.

For an UNSPLIT triangle-tip owner, its exact local wedge is wholly inside the local nonagon sector at P. Owning the incident whole nonagon side at P makes its direction one of the wedge's extreme rays. The corresponding triangle reach must equal1. Therefore an unsplit 3-side owner has a direct unit exterior cross at one of its triangle rays. In B1/B2 the unsplit non-X tips with reaches l,s cannot be 3-side owners.

For a SPLIT triangle-tip owner in A/B1, its only positive exterior reach is long (l or b). The first nonagon side of its owned 3-edge path cannot be the image of that long ray, since the full long segment from P cannot lie along an exterior unit side. Instead its inverse is the other straight collar of the owner's local sector at the split triangle tip. The sector angle is therefore the angle between that exterior nonagon side and the long ray. By §3.2 this exceeds 50 degrees if reach l, and exceeds 30 degrees if reach b. The two owner sectors at the split triangle tip together occupy its 60-degree sector. In type A (l,l) or B1 (l,b), both cannot be 3-side owners: the two sector angles would have sum >60. This uses exact local collars only; no tangent to the rest of the seam is assumed. Thus at most one of the two split-tip owners has three whole nonagon sides.

### 5.6 Two anchored 3-edge paths at X,Y cannot coexist in type A

In type A the only possible unit reach at unsplit Y is toward Z. X's unit reach could be toward Z or (if its XY reach is 1) toward Y. If both X and Y owned three consecutive nonagon sides, THREE-SIDE forces a three-edge path from each triangle tip, beginning along one of these unit rays and bending inward by 40 degrees at each nonagon vertex. Pull these mandatory paths back into the triangle. Their shape and position are fixed by the triangle tip and its unit side, irrespective of unknown interior curves and any owner reflections.

Use coordinates X=(0,0), Y=(L,0), Z=(L/2,sqrt(3)L/2). Write c=cos20 degrees, u=sin20 degrees. The last edge of the path from X toward Z runs from

    P2=(1/2+c,sqrt(3)/2+u)
    to P3=(1/2+2c,sqrt(3)/2).

The last edge of the path from Y toward Z is its mirror about x=L/2. Since

    1/2+c < L/2 < 1/2+2c,

these two last edges intersect transversely in their relative interiors on that mirror line.

If X instead starts toward Y, its last edge runs from

    P2'=(1+cos40,sin40)
    to P3'=(1+cos40+cos80,sin40+sin80).

Both x-coordinates lie strictly between L-(1/2+2c) and L-(1/2+c), the x-range of Y's last edge. At the first point its y is strictly below sqrt(3)/2; at the second it is strictly above sqrt(3)/2+u. Y's last edge stays between those heights. By continuity of the line equations they intersect transversely in their relative interiors. All comparisons are strict and the rational verification is in §8.

Such an intersection of actual required owner boundary segments is impossible by SEP. Therefore at most one of X,Y in type A has three whole nonagon sides. In type B1, unsplit Z cannot have three by its l,s reaches, so the corresponding at-most-one conclusion among the unsplit owners already follows without this crossing test.

### 5.7 Both placements have all four boundary owners in A and B1

All nine nonagon sides are whole exterior intervals, each in a single owner (up to shared endpoints). By THREE-SIDE each owner has at most three. By §5.5 at most one split-tip owner has three; by §5.6 or the reach constraint at most one unsplit owner has three. If at most three owners had positive nonagon exterior arcs, nine whole sides would require three owners each owning three, impossible. Thus all four owners touch the nonagon exterior in positive arcs as well as touching triangle tips in A/B1. Their whole-side counts, sorted, can only be

    (3,2,2,2) or (3,3,2,1).

There is at least one 3-side owner, hence at least one actual apex-to-nonagon-vertex anchor. If it is unsplit, its motion is fixed by a direct unit cross (known triangle tip and ray, nonagon vertex and side, including inward orientation). If it is split, the apex-to-tip fixes its translation in terms of its angle, and its local sector is bounded as above; we do not assert the angle is fully pinned. If there are no direct crosses from unsplit triangle-tip owners, the only 3-side owner must be one of the split pair, with the distribution (3,2,2,2).

The nonagon physical seam graph is a forest, with J_N in {4,5,6}, and J_N-3 components by FOREST. In A/B1, no piece can be wholly interior in EITHER placement. This excludes cyclic physical cutting graphs, not just the restricted polygonal cyclic graphs searched in Construction R3. We have not proved any remaining forest admits compatible actual return words.

### 5.8 A useful support-width bound for B2's fourth owner

In B2 the fourth piece, not anchored at a triangle tip, is not subject to the 60-degree wedge test. But it cannot contain seven nonagon vertices under any isometry into the triangle.

For any finite set K in the plane, a translate of an equilateral triangle of altitude H with outward unit normals n_1,n_2,n_3 separated by 120 degrees contains K if and only if

    sum_j max_(x in K) n_j dot x <= H.                (SUPPORT)

Necessity follows by summing the three support inequalities, since the normals sum to zero and the three supporting offsets of the triangle sum to H. Sufficiency follows because arbitrary three offsets with that sum differ from the reference offsets by n_j dot t for some translation t (the normal matrix has rank2 and its image is the zero-sum plane). We only need necessity here.

For seven nonagon vertices, at most two of the nine circle points are missing. For each normal the nearest, second-nearest, and third-nearest nonagon vertex directions are within 20,40,60 degrees respectively. The nearest-two sets for different normals are disjoint (normals 120 degrees apart). Thus either both missing vertices damage one normal, giving support sum at least R0(1/2+2cos20), or they damage two distinct normals, giving at least R0(2cos40+cos20); cases with fewer damaged normals only improve this bound. Each expression exceeds the triangle altitude sqrt(3)L/2, by the rational enclosures of §8. Consequently every owner has at most six nonagon tips and at most five whole nonagon sides. This is a physical containment bound, independent of its triangle-tip status.

In B2 X has at most three sides, Y and Z at most two each (no unit reach), so the fourth owner has between two and five whole nonagon sides. There are at least three positive exterior owners in the nonagon. If X owns none, then the other three must have counts 2,2,5, the latter five consecutive sides because they use at most six vertices. We do not assert that this residual can be realized, or that B2 has all four nonagon boundary owners.

## 6. Actual branch obstruction for type B (not just Euler capacity)

### 6.1 The disk groups in the no-split case B2

Consider any disk group among Y,Z. Its triangle tip is unsplit with two pure same-cap flags of lengths l,s. Its two triangle flats are true roots, one on a singly split side, one on the inner-cross side. Both have one cross flag of length1 and one noncross flag (l or s). Since p=2, they exhaust the triangle resource and are simple. There is no triangle internal branch in the group. The nonagon has three tips, no flats, q=2.

CORN says the unsplit triangle pure corner must terminate at a nonagon internal branch or a nonagon higher-valence root with an internal middle sector. We now exclude the latter alternative if there is no internal nonagon branch. With q=2 the only higher-valence possibility is a single root of inward valence2, with three real owner sectors, and the two other nonagon tips unsplit. All ordinary root alternatives would be simple and cannot absorb the pure corner.

Trace the two unsplit nonagon 140-degree corners. With no nonagon internal branch their same-level complementary 220-degree sectors cannot terminate; at the triangle their 140-degree sectors cannot fit the triangle tip angle60. They must terminate at the two simple triangle roots, necessarily in different roots since 2*140>180. Each gives two straight collars and a 140-degree sector using one exterior cross ray and one interior ray. The other owner sector at that root is exactly 40 degrees, bounded by the same straight internal ray and the other exterior ray. Both of these 40-degree sectors can now be traced back by the actual finite band mechanism (§4.1): their collars are known regular-band rays, one from the nonagon tip trace and the other from the noncross exterior interval. Their same-level complement 320 degrees cannot fit a triangle exterior root or tip, and there are no triangle internal branches. At the nonagon they cannot terminate at an unsplit 140-degree tip. The only stop is the proposed double root.

Hence the three real sectors of the double nonagon root must be precisely the transported pure triangle 60-degree sector and the two transported 40-degree sectors, all distinct by reversal. The pure sector must be the middle one (its two flags are same-cap), with its two internal rays carrying lengths l and s. Each outer sector has angle40 to its exterior ray. In particular the length-l ray starting at this nonagon vertex makes angle40 with one incident nonagon side. This contradicts §3.2, which requires angle >50. Thus the sole double-root alternative is impossible.

We have proved that **each such disk group has a genuine internal nonagon branch**, not merely one unit of excess exterior valence. This is an actual geometric consequence combining branch tracing, angle resources and long-ray containment. If X is the annulus, both Y and Z are disks, so there are at least two internal nonagon branch resource units in distinct groups. If Y or Z is annulus, at least the other one requires a branch. Consequently J_N<=4 in B2 with X annulus, and J_N<=5 in the other B2 cases. These bounds use q total6; they do not require all four nonagon owners to touch exterior.

### 6.2 The disk at the unsplit non-X tip in B1

In B1 with split Y annulus, the unsplit Z disk has p=q=2, one true simple triangle root, one added cut (the near-Y flat on YZ), and one triangle internal trivalent branch. Its unsplit triangle tip again has the pure two flags l,s. The complement has three nonagon tips and no nonagon flats.

Suppose there were no nonagon internal branch. By Klocal the added cut has its through state at the unique triangle internal branch in Z. By the straight-through property this branch has a half-disk owner sector, and no reflex sector. The pure triangle tip cannot terminate at this branch (would need 300 degrees), nor at a triangle exterior site, nor at an opposite simple root. It must terminate at an opposite higher-valence root. As q=2, this would again be a single double nonagon root, with two other unsplit nonagon tips.

Trace the two unsplit nonagon 140-degree corners. They cannot terminate at the same level (no nonagon internal branch); in the triangle they cannot fit its tip. Their only stops are the simple root and the triangle through-state trivalent branch. At the root at most one 140-degree sector fits. At the through branch the half-disk owner leaves only 180 degrees, so at most one fits there as well. Thus exactly one arrives at each. The other real sector at the root is 40 degrees. At the through branch the remaining sector has angle 360-180-140=40 degrees. It has two straight collars, one from the through state's straight line and the other from the traced short corner. Both of those 40-degree sectors have actual finite-band collars: the through state comes from the added cut's singular itinerary and the adjacent regular intervals reach it; on the open rays the regular intervals follow their corresponding finite paths. The half-disk at the added cut and its straight-line transport provide those two collars. This is the same through-state collar argument as Bounds R5 §3.

Trace the 40-degree sectors in reverse or forward along their ordinary owner paths to the next physical stop. At their same triangle level the complement angle320 cannot fit any exterior site, nor the known through-state branch. At opposite level no unsplit short tip can absorb40. The only available terminal site is the double nonagon root. Together with the 60-degree pure corner in its middle sector, this forces outer sectors of 40 degrees each. Exactly as in §6.1 the length-l internal ray at a nonagon tip would make angle40 with an exterior ray, contradicting LONG's vertex bound.

Thus B1 also requires a genuine internal nonagon branch in its Z disk. In particular J_N<=5; since all four owners have positive nonagon exterior arcs by §5.7, J_N is 4 or5 and its seam forest has one or two components. In either case a nonagon seam topology consisting solely of crosscuts with no internal branch is impossible.

For both B1 and B2 these are complete exclusions of physical branch subclasses, not of all order B. With an actual nonagon internal branch the pure 60-degree sector may be absorbed there; COLOR forbids sharing a trivalent terminal branch with a pure unit-unit short tip sector, but degree-four or other branch configurations remain. No further conclusion is drawn without tracking their actual rays/owner words.

## 7. Robust area Hall and local physical realization

### 7.1 Half-boundary weights and arbitrary measurable transport cuts (AH)

Let S,T be bounded polygon parents (more generally bounded Jordan parents with null parent boundaries). Let P_i be arbitrary closed Jordan pieces and f_i their actual congruences. The finite physical graph result of Bounds R1 shows that away from the finite multi-sites and the parent boundary each point is in exactly one real interior or on exactly two real boundaries. Thus the weights

    w_i=1_int(P_i)+(1/2)1_boundary(P_i)

satisfy sum_i w_i=1_S almost everywhere, and

    sum_i w_i(f_i^(-1)y)=1_T(y) almost everywhere.

This handles positive-area piece boundaries; it does not replace the pieces by null-boundary ones. All the following area calculations use these weights.

Suppose measurable allowed domains D_i are known, with w_i=0 a.e. outside D_i (for example D_i=S intersect f_i^(-1)T minus certified open forbidden regions). For every measurable A subset S put

    B_A = T intersect union_i f_i(A intersect D_i).

Then all weighted mass of A must land in B_A. Indeed change variables in each owner integral and use the two partition identities. The target total capacity of B_A is its ordinary area. Therefore

    area(A) <= area(B_A).                            (AH)

The symmetric assertion follows by reversing the motions. With no extra restrictions use D_i=S. This is a necessary transport cut independent of stabilizers and exact group word identities.

If equality holds in AH, all weighted capacity of B_A is filled by mass from A. Hence for each i

    w_i(x)=0 a.e. on (S minus A) intersect f_i^(-1)(B_A).

If an open region O is contained in this set and in the source interior, it is disjoint from the closed Jordan piece P_i: any point of P_i in O would give some interior point of P_i in O by regular closedness, yielding positive integral. Thus tight AH cuts propagate open forbidden collars, and an open region on which all but one owner have been forbidden is forced into the remaining owner. The reverse tight cuts give the target rule. This is an integrated extension of MFPROP/OHC tight-set propagation. For regions merely measurable and without open interior it only asserts zero weighted mass, not absence of all boundary points.

If two nonempty required open collars of one owner lie in different connected components of its allowed open interior after removing certified forbidden open sets, its connected Jordan interior cannot contain both. Boundary-anchor separation §3.1 is another terminal test even when the area capacity is sufficient. These are exact physical necessary conditions, not a sufficiency theorem for Jordan realizability.

### 7.2 Robustness for continuous motion families

For a fixed measurable bounded A (and fixed D_i if used), the area of the finite union T intersect union f_i(A intersect D_i) is continuous in the Euclidean motion parameters. One proof uses continuity in L1 of translations and rotations on an indicator of a bounded measurable set: approximate it in L1 by continuous compactly supported functions, for which the motion continuity is immediate; isometries preserve the error norm. The symmetric difference of finite unions is bounded by the sum of symmetric differences. Intersecting with T cannot increase it. Thus a strict AH deficit remains strict throughout a neighborhood of a tuple. For moving D_i the same statement holds if the relevant indicators vary continuously in measure, or if conservative fixed D_i valid over the family are used. No claim of robustness of an arbitrary moving forbidden-set certificate is made.

This addresses a limitation of finite word Hall tests: a word identity could disappear under a small change of angle or translation even if all strict parent-membership margins survive. AH does not use word identities. A compact family of motions all having strict area deficits admits a finite cover by witness neighborhoods, by compactness, with one fixed measurable witness per neighborhood. The same compact-cover principle applies to strict geometric segment intersections and containment violations. This is a conditional certificate mechanism; we have not shown that every remaining regular-polygon tuple has such a strict deficit.

For fixed finite endpoint data, feasible owner tuples lie in a compact motion-parameter range before the strict tests: A_i is orthogonal, and since each owner is nonempty and fits both parents, its translation belongs to T-A_i S, uniformly bounded and closed in the combined variables. Closed prescribed endpoint equalities and required containment preserve compactness. REL/LSD and affine peeling may reduce this range first. Absence of a finite witness at a sampled tuple is not a proof of feasibility or of infeasibility of the whole family.

### 7.3 A strict area cut produces a finite orbit Hall witness

Gauge a source-to-target motion as in Theory R1/R3 so the isometry generators act on the same plane. Let G be their countable generated group. It is amenable (translation kernel abelian; linear image virtually abelian), so it has finite Følner sets for the finitely many generators. This is the group-theoretic ingredient already used in R2 WOH.

For an AH deficit with no extra D_i, consider the finite word set F and generic x with trivial stabilizer. Left vertices g in F with g(x) in A have neighbors only among h in union_i f_i F with h(x) in B_A. If there were no finite OHC deficiency on these vertices for almost every generic x, we would have

    sum_(g in F) 1_A(gx) <=
       sum_(h in union_i f_i F) 1_(B_A)(hx).

Integration gives |F| area(A)<=|union_i f_i F| area(B_A). Choose F with expansion ratio smaller than area(A)/area(B_A), possible by Følner when area(B_A)>0; if area(B_A)=0 the contradiction is immediate. Thus a strict area deficit implies an actual finite orbit Hall deficiency on a positive-measure set of generic x. The same argument works with certified allowed-domain restrictions in the Hall graph (then B_A is the restricted union). The geometric robustness is from AH, not from retention of this particular finite F's word relations on perturbation.

There is no uniform bound here on the necessary size of F as the motion tuple varies. This observation links AH and OHC without falsely identifying dense group orbits with permitted local owner transitions.

### 7.4 Exact open-family negative control, including dense translations

Take the equal rectangular parents S=T=[0,5] x [0,1] of the R1 Hall negative control, and four translations with x displacements -3,-1,1,3. Let

    A=([0,1] union [2,3] union [4,5]) x [0,1].

Then area(A)=3. The union of its four images within T has area2, in the strips [1,2] and [3,4] (up to boundaries). Thus AH fails strictly. At the original tuple all generic points have at least two available choices as in R1, so initial singleton MFPROP cannot supply this obstruction.

Now allow each motion to be ANY isometry differing from its original translation by less than epsilon uniformly on S (this includes rotations and reflections whenever that proximity is possible). Every moved A is contained in the epsilon-neighborhood of its original image. Intersecting their union with T gives x-width at most 2+6epsilon: the two interior unit strips expand by at most 2epsilon each, and the outside strips touching x=0,5 contribute at most epsilon each. The height is at most 1. Thus for every epsilon<1/6, area(B_A)<3 throughout this continuous open motion family. No word equality need persist.

An explicit dense relative-translation example inside it is given by translations

    v1=(-3,0),
    v2=(-1,e),
    v3=(1,0),
    v4=(3+e sqrt(3), e sqrt(2)),  e=1/100.

Each displacement differs from its baseline by at most e sqrt(5)<1/6. After gauging v1, the translation subgroup contains the independent vectors u=(2,e), v=(4,0), and w=(6+e sqrt(3),e sqrt(2))=a u+b v, with

    a=sqrt(2),
    b=(6+e sqrt(3)-2sqrt(2))/4.

The numbers 1,a,b are rationally independent (1,sqrt(2),sqrt(3) are independent, and e is nonzero rational). The closure of the subgroup generated by u,v,w is all R^2. To verify: a proper closed additive subgroup containing two independent vectors admits a nonzero linear functional integer-valued on it (closed-subgroup classification; for a lattice take a dual vector, for parallel discrete lines take a scaled perpendicular functional). Its integer values on u,v,w would violate the displayed rational independence unless both values on u,v are zero, which forces the functional zero. Thus the subgroup is dense.

Nevertheless no dissection with those four relative motions realizes the specified rectangles, and a whole open family is rejected by the same area cut. The parents themselves of course admit the one-piece identity dissection; this is a fixed-motion-family negative control, not a lower bound on their minimum. It illustrates a genuine local transport obstruction even with dense relative translations, exactly where scalar invariant measurable weights are constant almost everywhere by R3 DENSE.

For the actual regular-polygon residuals we have not obtained a strict AH witness uniform over all surviving owner words/angle parameters. The physical reach, anchor, forest and signed-word restrictions above provide concrete new constraints on the parameter families to which this method would apply.

## 8. Exact arithmetic verification

All numerical inequalities used in the new nonagon containment and anchored-arc arguments were checked with rational interval arithmetic, not floating-point fitting or sampling of isometry angles. This appendix gives a compact reproducible pure-Python check; decimal strings denote exact rationals. The two runs used the equivalent displayed alternating-series bounds. Machin's identity pi=16 atan(1/5)-4 atan(1/239) and alternating Taylor series give the enclosures. The code is supplementary to the paper proofs.

```python
from fractions import Fraction as Q
from math import factorial

def atan_bounds(x,N):
    a=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(N))
    b=a+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(a,b),max(a,b)

def trig_bounds(x,N=8,cos=False):
    def term(j):
        t=2*j+(0 if cos else 1)
        return (-1)**j*x**t/factorial(t)
    a=sum(term(j) for j in range(N))
    b=a+term(N)
    return min(a,b),max(a,b)

a,b=atan_bounds(Q(1,5),16)
c,d=atan_bounds(Q(1,239),5)
pi0,pi1=16*a-4*d,16*b-4*c
assert Q('3.14159265358979')<pi0<pi1<Q('3.14159265358980')
x0,x1=pi0/9,pi1/9
def sinlo(j): return trig_bounds(j*x0)[0]
def sinhi(j): return trig_bounds(j*x1)[1]
def coslo(j): return trig_bounds(j*x1,cos=True)[0]
def coshi(j): return trig_bounds(j*x0,cos=True)[1]

s0,s1=sinlo(1),sinhi(1)
c0,c1=coslo(1),coshi(1)
g0,g1=Q('1.7320508'),Q('1.7320509')
assert g0*g0<3<g1*g1
R0,R1=Q('1.46190'),Q('1.46191')
L0,L1=Q('3.7784'),Q('3.77841')
assert R0<1/(2*s1)<1/(2*s0)<R1
assert L0**2<9*c0/(g1*s1)<9*c1/(g0*s0)<L1**2

# Long carrier and three-point bounds.
assert L0-1>Q('1.9')*R1
assert (3*L0**2-6*L0+7)/4>3*R1**2
assert 3*L0**2/4>4*R1**2
assert c1<Q('.95')
assert (s0/c1)**2>Q(39,324)
assert (L0+1)/(4*R1)>coshi(2)

for j,lo,hi in [(2,'1.87','1.89'),
                (3,'2.53','2.54'),(4,'2.87','2.89')]:
    assert Q(lo)<sinlo(j)/s1<sinhi(j)/s0<Q(hi)

# Three-edge anchor path intersections.
for j,fnlo,fnhi,lo,hi in [
    (1,coslo,coshi,'.939','.941'),
    (1,sinlo,sinhi,'.342','.343'),
    (2,coslo,coshi,'.766','.767'),
    (2,sinlo,sinhi,'.642','.643'),
    (4,coslo,coshi,'.173','.174'),
    (4,sinlo,sinhi,'.984','.985')]:
    assert Q(lo)<fnlo(j)<fnhi(j)<Q(hi)

p0,p1=Q('.5')+Q('.939'),Q('.5')+Q('.941')
r0,r1=Q('.5')+2*Q('.939'),Q('.5')+2*Q('.941')
assert p1<L0/2<L1/2<r0
assert L1-r0<Q('1.766')<Q('1.767')<L0-p1
assert L1-r0<Q('1.939')<Q('1.941')<L0-p1
assert Q('.643')<g0/2
assert Q('.642')+Q('.984')>g1/2+Q('.343')

# Seven-vertex support lower estimates (§5.8).
assert R0*(Q('.5')+2*Q('.939'))>g1*L1/2
assert R0*(2*Q('.766')+Q('.939'))>g1*L1/2
print('strict rational inequalities passed')
```

The support comparison in §5.8 also follows directly by substituting the above rational enclosures. There is no large matching enumeration in this round. The exact two long-order input types are inherited; our new case splits use only true versus added roots, actual owner tip counts and physical graph resource. No computation of all invisible affine motions was claimed.

## 9. Current ledger and continuation boundary

The complete candidate set remains the C12 bound of Theory R2, with Dudeney the known member:

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

New physical restrictions do not change any of the eleven unresolved numerical intervals. In particular:

| Pair | Inherited interval | R4 actual progress |
|---|---|---|
| (3,9) | [4,8] | exact triangle forests/reaches, physical split/no-split dichotomy, direct-cross exclusions, apex anchors, all-boundary nonagon forests in split cases, internal nonagon branch necessity in B, angular rank and carrier tests |
| (4,8) | [4,5] | connected W=2 infinite residual excludes connected direct-owner graph and full signed angle rank; long perpendicular-carrier exclusion |
| (3,6) | [4,5] | altitude owner restriction, AHR as an angular/affine reduction (negative-conjugate terminal test not applicable), SEP/AH valid; no new complete profile census |
| (4,6) | [4,5] | SEP/AHR/AH applicable to fixed physical word/anchor profiles; no new complete exclusion |
| other seven | unchanged | general necessary theorems, no new pair-level claim |

The previous complete four-piece exclusion of (5,10), the general bounds and the new five-piece exclusions of R3 remain unchanged. No new upper bound or exact witness is constructed here.

What is now missing for (3,9): in A and B1, both physical seam graphs are forests with at most four owners and very small branch budgets. The two long intervals (or the specified long reaches) supply mandatory carriers, and at least one owner is apex-anchored. Actual return words must include an indirect cross at X, must evade AHR full rank, and must meet the length-colored terminal constraints. In B2 the fourth owner is precisely the middle unit-interval owner and cannot own more than five nonagon sides. These facts are stronger than the abstract endpoint/period inventory, but do not give a finite bound on the lengths of the actual regular itineraries. Curved seam edges of finite physical graphs can still have many straight carriers, and one must not identify a physical adjacency edge with a one-switch exterior return. Further work should use the finite forest adjacency and forced side ownership to constrain possible word traces or obtain robust AH/SEP certificates on the remaining anchored motion families. No claim of an all-family witness has been made.

For the octagon, the actual infinite group is not ruled out by density or the exterior Witt class. AHR identifies a concrete missing physical constraint (direct owner connectivity or signed occurrence rank); LONG constrains actual long carrier directions. AH shows how dense-group local transport can still fail in an open family. Applying that to every surviving octagon motion requires a new argument; it is not a consequence of the negative control.

Verification status: exact rational checks for the trigonometric/containment comparisons, paper proofs using the pinned geometric interface. No Lean run, independent referee review, or comprehensive audit of earlier rounds. All other branches and Context remain read-only. Only ROUND-04.md is added to the existing theory branch.
