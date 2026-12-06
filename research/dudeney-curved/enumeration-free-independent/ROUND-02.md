# Round 02 — Complete exterior endpoint exclusion without pairing enumeration
2026-12-06 JST. Base d4f97d2f21b3fea579ac28b3c80bb006104c811a (Round 01).
Status: the seven-pair endgame is proved below by structural cases; the six-pair endgame also admits a replacement for its sole use of the mixed-area equation. The integrated proof uses the previously established geometric/topological lemmas at the pinned audit. No new Lean implementation or kernel verification. This is a paper proof with explicit inherited dependencies, not a claim of a complete independent replay of every earlier lemma.

## 1. Inputs and normalization

Retain arbitrary closed Jordan pieces (including positive-area Jordan boundaries), both exact covers and disjoint interiors, and arbitrary plane isometries. The pre-existing area-rigidity and two-crosscut reductions give the triangle T of side 2 and square S of side a=3^(1/4). In addition to 1<a<3/2, use 3a<4 (3<(4/3)^4). Every original T tip has its own sole owner and every T side has a true exterior junction. No owner contains opposite S tips. These are geometric facts from the earlier reduction, not assumptions on the pieces.

Take the synchronized corner/exterior diagram of audit followups 04–07. In the terminal all-preserving genus-one regime:
- Paired intervals have equal positive lengths. Same-polygon pairings reverse positive boundary order; cross-polygon pairings preserve it. At least one cross pair is necessary.
- Each exterior endpoint has two flags; matching flags generates a connected cycle on the physical vertices of its endpoint class, including possible one-vertex loops and two-vertex parallel-edge cycles. In particular, a singleton flat's two adjacent intervals pair to each other. The other endpoints of those two intervals belong to the same class.
- The count m of interval pairs is 6 or 7, and c=m-2 counts endpoint classes. The T-tip class Y is the sole exterior class of a tree component of the synchronized corner graph. The two exceptional half-turn classes H1,H2 belong to the same unicyclic component H, and are exactly its two exterior classes. The other exterior classes belong to distinct tree components. All graph degrees are 1,2,3. Degree-one sites are unsplit tips and added exterior cuts. Every added cut belongs to a component with a degree-three site.
- j_X counts true exterior junctions (including split tips), k_X added exterior cuts, s split S tips, D total degree-three sites. Then D_X=4-j_X, D=D_T+D_S<=3, j_T>=3, j_S>=2, k<=2, k<=D. If j_S=2, its junctions are on opposite open S sides and s=0. If k=2, then D=3,j_T=3,j_S=2,s=0. L_T=3+j_T+k_T, L_S=4+j_S-s+k_S, L_T<=8.
- In a tree component with l leaves, its number d of degree-three vertices is l-2; in a unicyclic component it is l. Component charge equality is as in FOLLOWUP-06-PLANAR: 2/3 per T tip, 1/2 per S tip, plus one per true exterior junction and one per degree-three site. An added exterior cut contributes zero. A split tip has its additional junction/port contribution; its tip count is not lost.
- Every endpoint class contains even many S tips. A component cannot contain all four S tips together with Y and H (more precisely the union of Y and H cannot contain all four). There are at most two singleton flat classes, both exceptional. Two original singleton flats on the same polygon are impossible: if both exceptional classes are those singletons, H has no leaves and no degree-three sites, so its charges would be 2 versus 0. Both singleton classes cannot be added cuts (FOLLOWUP-07-ENDPOINTS §4).
- For m=7, Round 01 §14 gives s=0, k=D-1, three tip classes Y,U,V with respectively 3 T tips, 2 S tips, 2 S tips, and the two tip-free exceptional classes H1,H2. The flat counts are one 3 and four 1. Thus at least one of U,V is a single-flat class, and every tip class has a flat. We call the one three-flat class the triple class; this does not mean a physical triple junction.

Only the tree count and saturation of exterior classes (FOLLOWUP-08 §§1–2) are used. These show there are m-4 tree components, each with precisely one exterior class, and H supplies the remaining two classes. The later actual polygonality and unique non-grid-angle cycle are unnecessary for the following proof. Every interval used is already a straight exterior interval, regardless of the internal shape of the pieces.

## 2. Combine degree and angle charge

For a corner component C let F_T,F_S be its numbers of physical exterior flat vertices, K_T,K_S its added cuts and b_T,b_S its degree-three counts on the respective placements. In this section s=0. Write z(C)=b_T-K_T. Since b_T+b_S equals one plus K_T+K_S for Y, and equals K_T+K_S for each of U,V,H, charge equality gives
```
Y:     F_S-F_T = 1+2z(Y)
U,V:   F_T-F_S = 1-2z(C)
H:     F_T-F_S = -2z(H)
```
Here H counts both H1,H2 together. These equations eliminate both the S-branch count and the S-added-cut count. The total T-branch budget is b_T(all)=4-j_T<=1.

Consequences:
1. A single-flat S-tip class with its flat on S has z=1. It has no T flat, so b_T=1 there. Its branch count equals its added-cut count, hence its sole S flat is added. There can be at most one such class. Call this a single-S class, as opposed to a single-T class.
2. A single-flat Y class with its flat on T requires z=-1, so its flat is an added T cut. In particular when all T sides have two intervals it is impossible.
3. A single-T tip class has one T flat and exactly two S tips. The endpoint flag cycle on these three physical vertices is a triangle: both flags of the T flat match to different S tips, and the remaining flags of those tips match one another. Thus both intervals incident to the T flat cross. A singleton exceptional flat, by contrast, has both incident intervals paired to one another.
4. A side of T with just one flat in a single-T tip class cannot have length 2 if both cross partners meet the same S flat: their sum is at most a. This also holds whenever the two partners are the outer intervals of the same S side.

## 3. Full sides of the square

A full S side means one refined interval of length a. Since s=0, no two full S sides can be adjacent: the original owner would be the same on both through their unsplit common tip and would contain opposite S tips. Hence the full-side count f_S is 0,1,2, and if two they are opposite. A full S interval cannot pair to any proper S subinterval, by length. A cross partner for a full S side cannot touch a T tip, since no S tip belongs to Y. Thus it must be an interval between two T flats, called an inner T interval.

Put p=L_T-3, the number of T flats; then p=3,4,5, the square has 7-p flats, and the number of inner T intervals is p-3. Every T side has at least one flat. With f_S=0, all four S sides must contain a flat, hence p=3 and all S and T sides have two intervals. With f_S=1, the one full side must cross, so p>=4; the other three S sides have a flat, so p<=4. Thus p=4, the T degrees are (3,2,2), and S degrees (1,2,2,2). With f_S=2, there are two possibilities: the full sides pair to one another, or both cross.

### Both full S sides cross

This requires p=5. The two inner T intervals cannot be on the same T side, because their total length 2a>2. Hence two different three-interval T sides supply them, with four distinct physical T flat endpoints. The two opposite full S sides have all four S tips as their endpoints, each exactly once. Both S-tip classes U,V therefore contain at least two distinct T flats. But only one class can have more than one flat. Contradiction.

This leaves f_S=2 with the two full S sides paired to each other, f_S=1, and f_S=0.

## 4. Two opposite full S sides paired to each other

Reversal of the positive side orders identifies the two tips of each of the remaining S sides. Since U,V are distinct classes of two tips, denote the remaining sides S_U and S_V, with tips U,U and V,V respectively. The full-side match consumes one flag of every S tip.

For a single-T tip class U, both outer intervals of S_U are the two cross partners incident to its unique T flat. Indeed its triangle of endpoint flags has one S-S link, already supplied by the full-side pair. In particular its T flat cannot lie on a two-interval T side (length 2>a). If two such singleton T flats in different tip classes are adjacent on a T side, their shared interval would have to pair to an outer interval of both distinct S_U and S_V, impossible.

### 4.1 A single-S class is impossible

Let U be single-S and z its added S flat. Its two incident intervals must pair with the two outer intervals of S_U (the third link of the three-vertex class has already been supplied by the full-side pair). No z can be adjacent to a U tip: the interval joining that tip to z would have to match the interval joining z to the other U tip to realize the two outstanding flag links. If such an interval exists, the two are successive on S_U, and reversal fixes z as a singleton instead of linking it to the tips. If it does not exist the first interval has no partner. Equivalently, with the full pair fixed, a connected three-vertex class requires the two outer intervals of S_U to be disjoint from the two intervals at z. 

If p=5, there are only two S flats, both original (j_S>=2), whereas z must be added. If p=4, the two nonfull sides have respectively two and three intervals. Since z cannot be adjacent to a U tip, it must lie on S_V. The sum of the two outer intervals of S_U is a if it has degree 2, and strictly less than a if it has degree 3. The sum of the two intervals at z on S_V is strictly less than a in degree 3, and a in degree 2. Equality is impossible in either order.

If p=3, all T flats are original (K_T=0), and the T branch budget is one, already used in U. If V is single-T, its whole T side would cross to the outer intervals of S_V, length at most a, impossible. V cannot be single-S either. Thus V is the triple class, Y is single-flat on S, H has one flat on each polygon, and V has two T flats and one S flat, by the equations in §2. The T flats are the two V flats and the H singleton. All T cross intervals touch a T tip; they must touch the unique S flat in Y. There are exactly two cross intervals (positive cross and parity, or the two flags at this flat).

The nonfull S sides have total degree six, so their degrees are 2 and 4 or 3 and 3. If z is on S_U it cannot touch either U tip, so S_U has degree 4 and z is its central flat. The outer two intervals must pair with the inner two. In the positive side word U-X-z-X'-U, outer-to-inner reversal cannot match the two intervals both starting at U-class vertices or both ending at U-class vertices, since neither X nor X' belongs to U. Thus the two adjacent pairs are forced, making both X and X' distinct singleton S flats. H has only one S flat, contradiction.

If z is on S_V and the degrees are 2 and 4, the same length comparison as above gives a strict inequality between the outer-pair sum and the sum around z. If both degrees are 3, the two outer intervals of S_U pair to the two at z on S_V. Exactly one interval on each side is left, and both must cross since there are exactly two cross pairs. But both must touch the single physical S flat in Y, which lies in the interior of just one side. Contradiction. This proves §4.1.

### 4.2 Both S-tip classes are single-T

Both T flats are on sides with at least three intervals, and cannot be adjacent on the same T side. If p=3 or p=4 this is impossible, since there are zero or only two adjacent branching-side flats. If p=5 and the T degrees are (4,2,2), both must be the two nonadjacent flats on the four-interval side. All four intervals on that side then cross and their partners cover S_U and S_V (each has degree 2), total 2a>2.

If p=5 and the degrees are (3,3,2), the two marked flats are on distinct degree-three sides. Each touches a T tip in Y. Both partners of each are the outer intervals of a degree-two S side, meeting at its only flat. That S flat must belong to Y, and the other T flat neighboring the marked flat must also belong to Y. This gives four distinct flat vertices in Y (two T and two S), contrary to the maximum three.

### 4.3 One S-tip class is the triple class

By §4.1 the other, say U, is single-T. Thus p>=4. Y and H1,H2 are single-flat classes, and V is the triple class.

If p=4, the U flat lies on the unique degree-three T side A. It touches a T tip. If S_U had degree 2, its single middle would be in Y, and the other flat on A would also be in Y. That would give two distinct Y flats. Therefore S_U has degree 3 and S_V degree 2. One of the two S_U flats is in Y; the other is the class of the other A flat. It cannot be a singleton exceptional class, because it is incident to a cross interval, and cannot be U or Y by uniqueness. Thus it is V, as is the other A flat. The single middle of S_V cannot be an exceptional singleton: a self-pair would close the V tip class on its two tips, already joined by the full-side pair, excluding its three flats. Nor can it be U or Y, whose flats are accounted for. Hence it is V. All three S flats and both A flats are accounted for; the two remaining T flats are H1,H2 on two degree-two T sides. Both are original, impossible.

If p=5, both S_U,S_V have degree 2. If the U flat touches a T tip, exactly the same Y duplication occurs unless both neighboring T vertices are tips; the latter would put it on a degree-two T side, already excluded. Thus U is the central flat of a four-interval T side. Its two T neighbors and the S_U middle are all in the same class; these are three distinct flats and so constitute the whole triple class V. The remaining three flat positions are two original T middles and the S_V middle. They must be Y,H1,H2. If S_V middle is Y, both H flats are original T singletons, impossible. Otherwise S_V middle is exceptional singleton, again closing the V class on its two tips alone, impossible. This completes the two-full-side case.

## 5. Exactly one full S side

Here p=4, the T sides A,B,C have degrees (3,2,2), respectively, and the S sides degrees (1,2,2,2). The full S side F crosses to the inner interval of A, whose two endpoints belong to U or V. All other possible T cross intervals touch Y and must have a corresponding S flat in Y. There are no S intervals with both endpoints flat in this profile, in particular no S interval with both endpoints in Y.

### 5.1 Both S-tip classes are single-flat

The two distinct A flats matched to F's tips force both U,V to be single-T, one each. Their two other incident intervals cross as well, so A crosses in its entirety. Both outer partners touch S flats in Y. If Y has no S flat this is impossible; if Y has exactly one S flat, the two partners are the two intervals of that degree-two S side, total a, so A has length 2a>2. If Y has at least two S flats, Y is the triple class, and H1,H2 are singletons. At least one H flat is on S, for otherwise both would be the original B,C middles. There are only three S flats, so Y has exactly two S flats and one T flat; H has one flat on each polygon. The short T sides have middles Y and H_T. H_T self-pairs its own intervals. The remaining short side has two Y-Y intervals; they cannot pair to any S interval or to A, already fully paired. Pairing each other would make its middle a singleton, contrary to the Y class. Contradiction.

### 5.2 A tip class, say V, is the triple class

Y is single-flat, hence there can be at most two cross intervals other than the F pair. The cross count is odd (L_T=7), so it is either 1 or 3.

**Only F crosses.** The two endpoints of the unique cross pair must belong to the same class: summing the oriented boundary of T in the quotient endpoint graph, reversed T-T pairs cancel and the remaining single directed edge must be a loop. This is the elementary boundary balance in the free abelian group on endpoint classes. Thus both A flats and both F tips are in V; U cannot be single-T (it would require two crosses), so U is single-S. It uses the unique T branch and requires an added S flat. Since p=4 and j_T=3, there is also one added T flat, necessarily on A. Therefore k=2,D=3,j_S=2, and the added T flat is in V. By §2, V has z=-1, hence all three of its flats are on T. In particular the three S flats are in the three distinct classes U,Y and one H singleton (Y cannot be on T: its sole T flat would have to be added, already in V). Neither V tip on F can have a further cross flag, and there is no V flat on S. Their remaining flags must pair to each other to form the endpoint class. These intervals run from the two tips of F to flats on two different adjacent S sides. Those flats would have to have the same class, contradicting the three distinct S flat classes.

**Three crosses.** Both tip-incident T crosses meet the unique S flat of Y, so they are the two intervals of a single degree-two S side E. All cross length is exactly 2a (F and E). If both tips of F are in V, both A flats are V. U cannot be single-T, because its flat would be on a degree-two T side, whose two cross intervals would have to match the two E intervals of total a. Thus U is single-S; neither F nor E can touch a U tip, because there is no T occurrence of U. Both F and E would have the same two V tips, impossible for distinct square sides.

Otherwise F has one tip of each of U,V, and A has one U flat and one V flat. U is single-T, so the outer interval of A incident to U crosses. Both outer intervals of A cannot cross, since then A alone would have length 2a>2. The other tip-incident cross is consequently on a short T side, say B, whose flat must belong to V. The remaining C flat is either V or an exceptional singleton; Y's sole flat is already on S and U's is on A.

If C is V, V has all three flats on T; the S flats are Y,H1,H2, with H1,H2 singleton. Both exceptional S singleton middles self-pair their two incident intervals, identifying the two tips of each of their sides. By §2 H with F_T=0,F_S=2 has z=1, so uses the unique T branch and has an added S cut. Since p=4,j_T=3, k_T=1, hence k=2,j_S=2,k_S=1. Precisely one H flat is added, and the Y flat and other H flat are original. If the two H sides are adjacent, their tip identifications merge three S tips in one class, impossible. If they are opposite, Y lies on a side adjacent to either H side. The two true S junctions (Y and original H) are then on adjacent sides, contrary to j_S=2.

If C is an exceptional singleton, its own intervals pair. The two remaining unpaired T intervals, the V-end outer interval of A and the noncross interval of B, pair to each other, with common positive length t. Let x>0 be the E-partner length at the U end of A, and y>0 the other E interval length paired to B. Then A and B lengths give
```
a+x+t=2=y+t
```
so y=a+x>a, impossible for a proper S interval. This completes the one-full-side case.

## 6. No full S side

Here p=3, all seven sides have two intervals, all three T flats are original, and the T branch budget is one. The following elementary argument replaces the degree-two mixed-area proof for this last case.

If Y is the triple class, the equations in §2 with K_T=0 imply its number of T flats is at most one. If it has one, that T side has two Y-Y intervals. No other T interval has two Y endpoints, nor does any S interval (all S tips belong to U,V). Their pairing would make this Y flat a singleton. Thus Y has all three flats on S and uses the one T branch. U,V are then both single-T and H has one T and one S flat, by §2. The U and V T sides cross in full, total length 4. The H singleton on S is the middle of one entire S side and its two intervals self-pair. The total S length available for cross is therefore at most 3a<4. Contradiction.

If Y is single-flat it must be on S (no T added cuts). At most two intervals cross, both touching the single S flat of Y; since cross is required and L_T=6 is even, there are exactly two. If a single-T tip class exists, its whole T side crosses to the two intervals at this flat, total at most a<2. Otherwise U,V cannot both be single-S (only one T branch). One is single-S, say U, and the other, V, is the triple class. The equations in §2 force V to have two T flats and one S flat, and H to have one T and one S singleton. The T side centered at H_T self-pairs. The remaining two T sides have V middles. Exactly one interval from each crosses (both from one would have total length 2>a), and the two remaining T intervals pair to each other. This joins the V middles in the endpoint equivalence relation.

On S the two crosses are the entire two-interval side centered at the sole Y flat. Delete its two intervals, identifying their outside endpoints. The resulting cyclic list has six interval occurrences, paired in three reversed S-S pairs. Its endpoint classes are exactly U,V,H_S: the deletion removes the only S vertex in Y; the two outside endpoints of the deleted intervals are in V and are identified through the path across the paired T middles. All remaining endpoint identifications come from the S-S pairs and this identification. No other T endpoint has a connection to a surviving S vertex. Thus there are three endpoint classes.

This is impossible by the parity lemma: a cyclic word of 2r intervals paired by reversing endpoint order has c' endpoint classes with c' congruent to r+1 modulo 2. Indeed let sigma be the cyclic permutation of the 2r starting vertices, pi the fixed-point-free involution of interval occurrences. The equivalence of starting vertex i with the end of pi(i) is exactly the permutation sigma pi; its cycles are the endpoint classes (the second endpoint relation is the inverse of this one). Its sign is (-1)^(2r-1+r)=(-1)^(r+1), also (-1)^(2r-c')=(-1)^c'. With r=3, c' must be even, not three. This is a permutation identity, not a surface-classification or matching enumeration step.

## 7. Seven-pair theorem

Sections 3–6 exhaust the conceptual alternatives according to the number of full S sides and whether their actual pairs cross. Every contradiction used positive actual lengths, endpoint flag cycles and angle/leaf charge. No generated matching list, mixed-area equation, algebraic projection of lengths, or polygonality theorem is used. Therefore no seven-pair diagram satisfying the inherited residual contract exists.

## 8. Six-pair compression

Retain Round 01 §§5,10,12, which exclude m=6. The only dependence of these arguments on Q-ref or the norm inequality was the triangle-cycle alternative in §5 (pure S path; T loop; mixed triangle cycle with two T and one S; S loop). Replace it as follows.

The two full S sides in the isolated path pair oppositely. Their endpoint matches identify both tips of each nonfull S side. The S loop is a self-paired two-interval side, so its two tips have both their flags paired to one another (one through the full-side pair, one through the loop). They form an endpoint class consisting of exactly those two S tips. The two exceptional classes are already the T singleton and S singleton. The tip-only class is therefore the sole exterior class of a tree component. It has at most two leaves (the unsplit tips among these two), no added cut, and no T exterior vertex. A tree with at most two leaves has no degree-three vertex. Thus its T charge is zero but S charge positive, contradiction. If fewer than two leaves, the tree leaf identity itself is already impossible. This proves the former triangle-cycle alternative without Q-ref. The remaining six-pair arguments of Round 01 do not use Q-ref.

This is the same tip-only component obstruction used in the seven-pair proof (self-pair of a nonfull side after opposite full sides pair). More generally a tip-only S class in a tree with at most two unsplit tips is impossible by charge and leaf capacity. It unifies a number of local arguments without requiring an independent side-graph mixed determinant computation.

## 9. Research and verification scope

For discovery only, a bounded C++ experiment generated abstract 14-interval pairings with dihedrally reduced side profiles and filtered their physical endpoint classes, flat allocation, charge and original junction counts. The 52 surviving abstract patterns in that exploratory implementation gave no strictly positive length solution in a floating-point LP probe. The program was not a verified checker and was not used to prove coverage, feasibility or any mathematical conclusion. The proof above is independent of those counts and numerical tolerances; it relies on full-side length and endpoint-cycle structure. No computational certificate is a premise. The experiment is not needed to reproduce the paper proof.

The proof preserves the arbitrary Jordan-domain statement; the finite diagram supplied by earlier work is the only internal geometric input to these endgame lemmas. The full integration and remaining formalization tasks are recorded separately in the accompanying manuscript. In particular, the inherited finite-residual theorem, synchronization and surface/holonomy extraction still require their existing paper proofs; they are not replaced by this round. There is no new literature-priority claim or kernel verification.
