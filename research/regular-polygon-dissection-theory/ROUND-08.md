# Round 08 — Sharp-corner localization, finite owner closure, and crossed-profile exclusions

2026-12-12 JST. Independent paper research in the original arbitrary closed Jordan-disk model: exact closed covers, pairwise disjoint ambient interiors in both placements, arbitrary individual isometries including reflections. Positive-area piece boundaries remain allowed. Whenever polygonal boundary vectors or sectors are used below, complete exterior-record coverage has first been established by the pinned theory. No Jordan property of a degenerate limit is assumed.

## 0. Results and scope

The following are the completed results of this round.

1. **ONE-OWNER-FIN.** In the fixed-length, complete-record, unique-annulus irrational-core setting, a uniform bound on the number of core corners of ONE owner with a nonzero Laurent closure polynomial suffices to bound the entire dissection complexity. In particular the existence of an owner with exactly two core corners gives uniform effective finiteization, with no a priori separation of the invisible angle from the rational grid and no bound on the other owners' core counts. This follows by finite enumeration of the bounded owner's bridge arcs, not by enumerating the whole core. An unbounded sequence must eventually avoid every two-core owner; at least two nonzero-closure owners have diverging core counts. A bounded four-core owner in such a sequence must have alternating heights and opposite arc displacements (a possibly degenerate parallelogram of its four core endpoints).
2. **SHORT-END.** A convex corner approaching zero with unequal fixed-length arms cannot have a nondegenerate convex grid corner at the far endpoint of its shorter arm: the next segment would cross the longer arm. For equal arms an acute convex far-end corner is similarly forbidden. This supplies a physical, effective positive angle margin for specified corner-incidence subclasses, without taking a limit of Jordan pieces.
3. **Triangle/nonagon type A:** completely exclude both true triangle flats of the annulus lying on its core. The entire remaining type A has exactly one of those roots off core, on a tree path to the mixed nonagon tip. The core's five special sites and all their sectors are forced, with a single parameter 0<alpha<10 degrees. At least one of the two pure nonagon events is a split tip; the only potentially sharp macro chain is identified. The owner of the long exterior interval whose flat is on the core has at least FOUR core corners. Hence the six-step core is completely excluded in type A. In split type B1 with both annular flats on core, the pure event on the half-long arc cannot be a nonagon split tip; it is an actual internal branch.
4. **HALF-PARITY.** In the connected W=2 square/octagon residual, if the lifted core support has only one half-height vertex at each level, it cannot use all four owners. If it uses three, the remaining core-free owner's coefficientwise closure gives a mod-two restriction on the actual return words. In particular the two same-square pairs must have the same determinant sign. This excludes every such mixed-sign family, including all its six-step cores, regardless of expanded attached-tree words.
5. **Hexagon/octagon:** a simple endpoint-circuit obstruction closes BOTH of the remaining extra-O inventories from R6, and hence the entire extra-O subfamilies at W=4 and W=6. All extra-H allocations reduce to one W=4 and three W=6 long-side inventories. The W=4 mixed-tip class reduces to two further fixed-length inventories. In every extra-H survivor the six H tips have cyclic group order A A B A B B, the isolated B is split into exactly two 60-degree sectors, and both refined split full sides contain true roots. Every surviving W=4 length vector is fixed. In ALL remaining four-piece (6,8) profiles, the annulus has nonidentity half-turn holonomy. Thus every hypothetical four-piece Jordan solution of (6,8) is itself originally polygonal with complete record coverage, not just replaceable by polygons. The proof does not complete nonexistence of those remaining inventories.

There is no new unrestricted pair-level numerical exclusion; C12 and eleven unresolved non-Dudeney pairs remain. We have not shown that a two-core owner must exist, that all sharp limits are impossible, or that every surviving fixed regular profile is finitely decidable. No new sharp-limit realization for fixed regular parents or general realization-preserving shortening is constructed. R6's varying-angle LONGWORD counterexample remains the relevant negative control. This is a paper proof relative to the pinned geometric interface; no Lean, independent referee audit, or complete large QE calculation is claimed.

## 1. Fixed input and conventions

Inputs were fetched at the specified immutable commits:
- [Theory R7](https://github.com/tara-sooo/math/blob/6497ddf7580cb8b6ac80e35da40ed2ebfa3470cc/research/regular-polygon-dissection-theory/ROUND-07.md), blob 3d368a8e2aa353824279dfa9a747d237304686fe, especially BLOCK-PACK, BRIDGE-RUN, HEIGHT-LIFT, LAURENT-CLOSE, TWO-ARC.
- [Theory R6](https://github.com/tara-sooo/math/blob/4284d1baaeccf61e52ca2c048b3146464cd2f39a/research/regular-polygon-dissection-theory/ROUND-06.md), blob df6fcf32e10397b0ae13ade29774910dddd075a3, ANG-FLOW, IRR-CORE, exact residuals in §§5–7.
- [Independent classification PROOF.md](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md), blob 144ec1f0f543d4ab7405c570b653b85304e31779, Theorems 1 and 2.
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds), especially B1 §§1.3–1.4, B6 §5.4, B7 §§1,8,10.2, B8 §§7.1–7.5 (blob 42e7fa0282838e5821f9b06d05dc01c6d46dcade), B9 §§3,7 (blob 19b6ece6036eee42c310271e043b4d0d9eba17cb).
- Earlier theory rounds at the R7 branch pin, especially [R4](https://github.com/tara-sooo/math/blob/7c98e144a843d9eccc3dbd31ac65919fdf4adb1d/research/regular-polygon-dissection-theory/ROUND-04.md), blob 7f5476a336e1d81351d8cd420c193b3df814373e, §§3–6, and [R5](https://github.com/tara-sooo/math/blob/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory/ROUND-05.md), blob 52a5e9247a04805a5f437c5ba93147d2304701f6, GAP, MACRO, §7.3 ledger. R2 §4.2 and CF are used at their inherited pins.

These are paper premises, not a new comprehensive audit. The theory branch head before this round was exactly 6497ddf7580cb8b6ac80e35da40ed2ebfa3470cc.

Let D be the actual physical endpoint graph of independent Theorem 2, with one edge per distinct intrinsic recorded corner joining its positions at S and T. Complete coverage makes D_P a spine of its complementary surface P. In a unique-annulus-plus-disks configuration denote the annular simple cycle by C and its expanded length by c. Orient every D edge S to T for ANG-FLOW, and orient C once. Its signed cycle coefficient on an edge is epsilon_e=+1 or -1, and zero on bridges. For regular parents the signed turn of an owner sector is beta_e=pi-theta_e and satisfies

    beta_e = j_e*pi/g + epsilon_e*x,
    g = lcm(m/gcd(m,2), n/gcd(n,2)).

IRR-CORE in the connected negative-conjugate regime makes x/pi irrational. At each actual corner theta_e is strictly between 0 and 2pi. We use actual record-band identities, not merely their length colors, when tracing their endpoints. A regular band path has the same signed owner sequence on its two endpoint paths, directed consistently from the same exterior occurrence; every band side is counted only once on the appropriate boundary walk of the exterior neighborhood. In full coverage the annular boundary walks each traverse the core once and bridge excursions twice on one side. Ordinary endpoint vertices have degree two; special vertices are actual exterior refined vertices or physical internal multi-sites.

## 2. Finiteization from a single bounded owner

### 2.1 ONE-OWNER-FIN

Assume fixed regular parent shapes, fixed k, complete record coverage, a unique annulus, and a finite fixed alphabet of positive algebraic record lengths. It is enough to have finitely many possible length vectors rather than one vector. Suppose IRR-CORE holds. Put z=exp(i*x) and use the reference angular group of R7.

By R7 BRIDGE-RUN, each individual owner boundary arc between consecutive core corners has at most F0 records for a uniform effective constant F0: its interior turns belong to the rational grid and its lengths to the finite alphabet. For a core-free owner its whole boundary has the same type of bound, after one cut. This is a bound on contiguous arcs of the intrinsic polygon, not on vertical macro chains.

Fix a positive integer M. Consider witnesses having some owner i with

    0 < c_i <= M,    F_i(Z) not identically zero,

where c_i is its actual number of core corners and F_i is its relative-direction Laurent closure polynomial from R7. That owner's total record count is at most M F0. Its lengths are chosen from the fixed finite algebraic alphabet. Its turns are chosen from a fixed finite set of expressions j*pi/g or j*pi/g +/- x: the integer constants can be bounded uniformly by ANG-FLOW as in R6. Thus there are finitely many possible closure Laurent polynomials for that owner, after factoring out the initial unit direction. This finite list is effectively enumerable from record words in the length/turn alphabet of length at most M F0. It requires no bound on any other owner.

Discard identically zero polynomials. Each remaining polynomial, after removing a Laurent monomial, has finitely many roots on the unit circle. The union of all those roots is finite. Discard the grid roots exp(i*j*pi/g), which cannot give actual x by IRR-CORE. The remaining finite set, if nonempty, has a strictly positive angular distance from the grid. An algebraic cosine threshold giving a safe uniform positive margin is effective by root isolation and comparisons of algebraic numbers. One need not decide transcendental radian values or explicitly classify all other roots of unity to use this margin.

Now R7 CORE-FIN/BLOCK-PACK bounds the total record count of ALL owners, uniformly over this entire subclass. The exact word-to-geometry semialgebraic system of R5 then gives a terminating finite decision procedure (including certification of the stated owner-incidence condition). If the finite candidate root set is empty the subclass is impossible already. QED.

The important distinction from R7's bounded-core theorem is that M bounds only one owner, not c=sum_i c_i. The unknown x is eliminated to a finite set before bounding the other owners.

### 2.2 The two-core corollary and low-incidence sharp limits

If c_i=2, the two bridge arcs join distinct intrinsic vertices of a simple owner polygon. Each arc displacement is nonzero. Thus F_i(Z)=P+Z^s Q with P,Q nonzero, s=+1 or -1, is never identically zero. ONE-OWNER-FIN applies with M=2, and the candidate z values are explicitly -P/Q or its inverse for a finite list of arc displacement pairs. In the negative-conjugate affine-length setting, TWO-FIELD additionally gives

    K0(tan(x/2))=K0(L).

This is a uniform finite decision for *every* witness of the fixed-length profile having a two-core owner, regardless of the total core count. No a priori angular margin or total perimeter bound is imposed. The finite list may be very large because F0 is very large; we have not executed that enumeration or QE.

There is a useful four-corner refinement. For c_i=4 the height sequence of its four bridge arcs changes by +/-1 at each cut and returns to its starting height. There are just two possibilities up to shifting, reversal and overall height sign:
- height range two, with the maximum and minimum each attained on a single arc;
- height range one, with the two heights alternating.
In the first case an extreme-height coefficient of F_i is a single nonzero arc displacement, so the polynomial cannot vanish identically. In the second case identically zero closure requires the two net vectors at each of the two heights to be opposite. Therefore, in their actual cyclic order, the four arc displacements are P,Q,-P,-Q (where P,Q now include their actual unit directions). The four core endpoints of that owner form a parallelogram, possibly degenerate. This is a statement about endpoint displacements; it neither says the owner itself is a parallelogram nor assumes the intervening arcs are straight.

Consequently, in an unbounded-complexity sequence in a fixed-length negative-conjugate affine profile:
- after discarding a bounded-complexity part, no owner has c_i=2;
- every owner whose c_i is bounded along a subsequence has identically zero closure on that subsequence, apart from bounded-complexity exceptions;
- by the R7 nonzero-closure theorem at least two owners have nonzero polynomials. On a subsequence fixing their labels, their c_i both tend to infinity;
- a bounded c_i=4 owner, if present in the unbounded part, has the alternating-height opposite-displacement organization just proved.

HEIGHT-LIFT requires at least three core owners and each nonzero c_i even, so the unresolved unbounded part has all core owners c_i>=4. In particular c>=12 there. This is NOT a global lower bound c>=12 on individual witnesses; finite two-core subclasses can have smaller c.

The theorem does not apply with a continuously varying record length vector merely because its alphabet has bounded cardinality. In that case the arc shapes may vary continuously and the finite root-set step fails unless one can independently fix the necessary coefficients. Nor is existence of a bounded nonzero owner proved in all the priority profiles.

## 3. SHORT-END: a physical angle-gap criterion

Consider two adjacent straight records of a simple polygonal owner with lengths b>=a>0, at a convex sector angle alpha in (0,pi). Normalize their shared vertex to the origin and their far endpoints to

    P=(b,0), Q=(a cos alpha,a sin alpha).

The narrow sector is between the rays, with the piece locally above the first and below the second. Let the actual owner sector at Q, the far endpoint of the short ray, be theta in (0,pi), and let the next record from Q have length d>=delta>0. Its direction away from Q is alpha+pi+theta (mod 2pi), because the positive owner traversal runs from that record into Q and thence to the shared vertex. The alternative reflected placement yields the same calculation after reflection.

If 0<alpha+theta<pi, this next ray meets the x-axis at forward distance

    t = a sin(alpha)/sin(alpha+theta),
    X = a sin(theta)/sin(alpha+theta).

These identities follow by solving the y-coordinate equation and then the x-coordinate equation. For a transverse intersection of the two actual segments it suffices that 0<t<d and 0<X<b. This is forbidden by simplicity of a polygon boundary (and also by R4 SEP for actual owner boundaries).

**Unequal arms.** If b>a, and theta stays in a compact subinterval of (0,pi), then as alpha tends to zero we have t->0 and X->a uniformly. Thus for sufficiently small alpha the next actual segment intersects the relative interior of the long arm transversely. There is a positive effective margin on alpha. For fixed a,b,delta and a finite grid alphabet of theta, it can be chosen by taking the minimum of finitely many elementary trigonometric inequality margins. This is a proof for every actual sufficiently small alpha, not for a hypothesized limit polygon.

**Equal arms.** If b=a, the same conclusion holds when theta stays in a compact subinterval of (0,pi/2): for sufficiently small alpha, alpha+theta<pi/2 and sin(alpha+theta)>sin(theta), so X<a; also t->0. A right or obtuse far-end convex sector is NOT excluded by this equal-arm argument.

For a fixed regular profile, if Q is a bridge corner then its angle lies on the rational grid. Therefore in the unequal-arm case, the far-end sector of the narrow owner must be straight or reflex in a sufficiently sharp family; in the equal-arm case it cannot be a convex angle below pi/2. These are exact finite color/angle constraints on possible sharp chains. A reflex core sector approaching 2pi gives the corresponding small complementary sector at an ordinary two-owner seam vertex; apply the lemma to that actual narrow owner, not to the reflex owner's nonexistent small interior sector. At a higher-valence site one must identify a real convex narrow sector to apply the lemma.

There is another useful exterior version. If a ray of length b starts at a fixed convex parent vertex along directions approaching one of its sides of length a<b, it cannot stay in the parent: the limit endpoint lies beyond the adjacent extreme vertex on its supporting line. Compactness gives a positive direction margin. This also works at a fixed side point when the proposed ray is longer than the remaining side distance in the limiting direction. For the regular nonagon, a ray of length s=(L-1)/2 starting at a vertex must make angle greater than 10 degrees with either incident unit side. Indeed set that side from (0,0) to (1,0) with the polygon above it. The next side turns by 40 degrees, so a ray at angle theta from the first side must obey

    s sin(40 degrees-theta) <= sin(40 degrees).

For theta<=10 degrees the left side is at least s/2>sin(40 degrees) by the pinned rational enclosures; contradiction. No circumdisk approximation is needed for this particular bound.

SHORT-END only rules out sharp limits with the stated far-end or exterior incidence. It does not by itself bound all sharp core chains. In particular the next sector could be reflex, or the far endpoint could itself be sharp; dropping these hypotheses would fail to justify the intersection argument.

## 4. Triangle/nonagon: forced annular core topology in the split cases

Use the exact R2/R4/R6 residual: W=4, all flats on the long triangle, three (1,3) tip groups with flat counts (0,2,2), two disks and one annulus with an order-nine pure two-nonagon-tip circuit. The nonagon side is1, triangle side L, l=L-1, s=l/2. The original polygons have complete coverage by independent Theorem 2. The fixed grid is 20 degrees; IRR-CORE applies. We use R6 L1-NO, namely

    l^2+1 > D9^2,   D9=1/sin(pi/9).

Hence the smaller angle between actual rays of lengths l and1 in either owner must be strictly less than90 degrees (their three points fit the nonagon).

### 4.1 Common pure-side tree lemma for A and B1

In type A the annulus is Z; in split type B1 it is the split tip Y (rename it Z just for this subsection if desired). The triangle resource p=3 of that annulus is exhausted by one simple split tip Z and two simple true exterior flats F,G, all of D-degree2. No internal physical triangle branch belongs to it. The pure boundary circuit has two distinct nonadjacent nonagon tips A,B. Its other, mixed, circuit has order Z,F,T,G, with one nonagon tip T, two triangle flats, and the triangle tip. The order follows from the two same-cap residual links at the triangle tip and the two crossing flags, as in R2 §4.2; the two pure tips are on the other circuit. In type A both Z--F and Z--G links are length l; in B1 one is length l and one is length s. The two remaining links to T are unit crosses.

The split triangle tip is on the core by R6 §5.1. Every off-core tree attached on the pure side has no source exterior vertex or source internal multi-site: all three source special sites in this complement belong to the mixed boundary circuit, and there are no source branches. For the single bridge attaching such a tree to the core, ANG-FLOW gives its flow as a signed cut sum of the demands in that tree. The nonzero demands there are ALL of the same sign (nonagon level). A physical resource site contributes at least pi in absolute value, which is impossible because a single bridge flow has magnitude strictly less than pi. Consequently a pure-side attached tree contains no resource site. Its leaves can only be unsplit pure nonagon tips; without branching it is a path, with just one such tip.

It follows that each of A,B is either a split tip on the core, or an unsplit leaf joined to the core by an ordinary chain ending at a nonagon internal branch. In the latter case the terminal sector has angle220 degrees (same-level complement of the nonagon's 140 degrees), bounded by the two actual unit-band rays. The attachment cannot be a source site, since all source special sites have degree2 and a core vertex of degree2 has no extra bridge. The two pure events (split tip or leaf attachment) are distinct: two 220 sectors cannot share a branch, and such a sector cannot occur at a convex nonagon tip. A pure event with no additional mixed-side tree therefore has two core sectors whose sum is 140 degrees, with the two pure unit rays as its extreme rays. This holds whether it is a simple split tip or a trivalent branch with its 220-degree pure sector.

On the mixed side, any off-core tree must contain T as a leaf: F,G are degree2, Z is on core, and there are no other possible mixed-side leaves. Thus there is at most one such tree, and it is a path (no other leaves exist). If T is off-core it is unsplit. At most one of F,G can lie on this path. Indeed tracing the 140-degree T sector to the first such triangle root gives a 140 sector there, leaving 40 at that root. The next root would be at the same triangle level and would receive 320, impossible at a convex exterior site. If T lies on the core then both F,G do as well.

These arguments concern the actual spine and its oriented boundary sides. Projecting a boundary walk onto the core by deleting its attached-tree excursions preserves the cyclic order of the core vertices and of the attachment sites of exterior vertices. We will use this simple fact to locate the pure events on the mixed arcs; it is not a new assumption about how the physical seam graph is embedded.

### 4.2 Type A: both triangle roots on core impossible

For type A both mixed links at Z have length l. Suppose F,G are both on the core. Their mixed boundary arc between them that avoids Z contains the projection of T. If T is a leaf, its attachment lies on that arc, not in the interiors of the Z--F or Z--G arcs. A triangle degree-two root cannot have the extra leaf attachment. Thus the only possible special sites strictly between Z and F, or between Z and G, are the two pure nonagon events.

Each of these two arcs MUST contain a pure event: otherwise it is a single ordinary macro chain between two triangle exterior roots, whose terminal sectors are complementary to 360 degrees, impossible for two convex exterior sectors. At the first pure event on either arc the two core sectors have length pair (l,1), since the mixed-side long band is unchanged along the arc. Their sum is 140 degrees, and by L1-NO each is strictly below90 degrees (they are convex sectors). Hence each exceeds50 degrees. The corresponding sector at Z equals the first sector at that event, because the macro chain joins opposite placements. Both sectors at Z would therefore exceed50 degrees, contradicting their sum60. QED.

This exclusion is uniform in all the actual owner words and in the unknown angle. It is not merely an impossibility of a rational limit.

### 4.3 Remaining type A: one exact five-site core

Exactly one triangle root is off-core; call it F, with G on core. By §4.1 the mixed off-core path goes from a nonagon core attachment V through F to leaf T. At F the sector toward T is 140 degrees and the sector toward V is 40 degrees. The latter arrives at V as 40 degrees. Its length pair is (l,1): the two cross flags at T are unit, one of those unit bands is incident to F on its exterior cross interval, and the other supplies the inward ray at F. The remaining sector there uses the exterior long interval and that unit ray. This is an actual band-ID statement by corner tracing, not just equality of lengths.

The Z--G core arc must contain a pure event as before. Its first event requires the Z sector on this arc to exceed50 degrees. Write that sector as 60-alpha; the other is alpha, with

    0 < alpha < 10 degrees.

There cannot be a second pure event on the Z--G arc: two successive nonagon pure events with no intervening special site have complementary sectors along their connecting chain, but their available sectors are each at most140 degrees. Nor can the Z--V arc have an intervening pure event: it would force alpha>50.

V cannot itself be a pure event. If it were, the two pure-side unit rays would bound an available 140-degree wedge (either the exterior wedge of the pure split tip or the complement of the 220-degree leaf sector). The 40-degree mixed tree sector and the two core sectors would lie in that wedge. The long ray of the mixed tree sector is adjacent to the alpha core sector. Its angle to the other pure unit ray is then 140-alpha>130 degrees, contradicting L1-NO. This excludes both a pure split tip with an attached mixed leaf and a branch with both pure and mixed attachments.

Thus V is a separate internal trivalent nonagon branch. The two pure events lie, one W between G and Z, and the other U between V and G. The complete core order, up to reversal, is

    Z(S), V(T), U(T), G(S), W(T), Z(S).

Here S,T in parentheses mean placements (the letter T used for the off-core mixed tip is separate). At each of V,U,W one nonagon resource unit is consumed, so there is no additional nonagon resource in this annular complement. The exact angles at the special sites are:

| Site | Sectors on the core, in traversal order where appropriate | Extra sector |
|---|---|---|
| Z | alpha, 60-alpha | none (split tip) |
| V | alpha, 320-alpha | 40 (mixed tree) |
| U | 40+alpha, 100-alpha | pure exterior gap or 220 pure leaf |
| G | 100-alpha, 80+alpha | none (simple flat) |
| W | 80+alpha, 60-alpha | pure exterior gap or 220 pure leaf |

All angles in the table are degrees. For example V's remaining core sector is 360-40-alpha; along the V--U same-placement chain it complements to 40+alpha; U's available 140 degrees then leaves 100-alpha; the U--G chain joins opposite placements so this is the unit-side sector at G. The long-side sector at G is 180-(100-alpha)=80+alpha, which propagates unchanged to W. W leaves 60-alpha, as required at Z. These identities include the actual angles of all ordinary sectors on those chains up to the same/opposite-placement complement rule.

At least one of U,W must be an actual split nonagon tip. Otherwise V,U,W are three internal trivalent nonagon branches; their resource leaves at most three true nonagon roots overall. But by R4 §5.7 all four owners in type A have positive exterior arcs in the nonagon, and FOREST requires at least four true roots. Contradiction.

All core chains other than Z--V have a uniform positive nonreversal margin, e.g. 40 degrees, from the table. Bridge sectors have the 20-degree grid margin. Hence any sequence of type A with unbounded total record count MUST have alpha->0 and the expanded Z--V chain length tending to infinity. To see the second assertion, SHARP-COUNT with a fixed smaller margin bounds total complexity in terms of the number of sharp corners; these occur only on that one chain. This identifies the sole remaining sharp chain in type A. It is not an assertion that the other chains have individually bounded expanded length.

There is an additional exact coupling of word lengths and ownership. Let n_{PQ} denote the number of vertical D edges along the indicated macro chain. The two long exterior intervals [Z,F] and [Z,G] are paired so that Z on the latter maps to F on the former, and G maps to Z. Thus the endpoint paths Z--F and G--Z, in that direction, are the two paths of the SAME actual return word. By the core/bridge order just proved,

    n_{ZV}+n_{VF} = n_{GW}+n_{WZ}.                 (A-LONG)

The equality is in fact a literal signed-owner word equality with the appropriate directed concatenations. In particular divergent Z--V forces divergence on the other long-band path, even though its turns are not sharp.

Both endpoint paths start at source points of the actual interval [Z,G], on its one physical owner. Both start along core edges, one on Z--V and one on G--W. In the oriented mixed boundary circuit Z,F,T,G these edges have the same direction along the oriented core, and both go S to T. Thus that owner appears with positive signed count at least twice on C. By HEIGHT-LIFT (already its ordinary per-owner count suffices), it must appear at least twice in the other direction as well. It has at least FOUR core corners. Since at least three owners use the core, each an even positive number of times, c>=8 in type A. In particular the entire six-step core is impossible. This argument does not mistakenly identify the owner at Z starting the Z--F path with the owner of [Z,F]: it is the owner of [Z,G], because the long endpoint pairing swaps the two Z occurrences with the opposite roots.

Finally, every unit band on the pure circuit has its other endpoint path in one of the two disk complements. The pure tips are nonadjacent and neither can be adjacent to the mixed tip T, whose two flags both cross. Hence the far endpoints of those whole unit sides are outside this annulus, and ETB identifies the other path in a disk. At Z and V the alpha sector has length pair (l,1) and its unit arm is from such a pure-side band. SHORT-END now excludes a sharp family if either corresponding far-end sector of the narrow owner is a convex bridge sector. For sufficiently small alpha both must be straight or reflex. This is a precise additional angle-color restriction on the synchronized endpoint walks for the remaining Z--V chain; we have not shown that at least one of those far-end sectors must be convex.

### 4.4 Split B1: additional branch restriction

Now the two mixed arcs at the split triangle tip have lengths l and s respectively. If both true triangle flats lie on the annular core, each of the two arcs must contain a pure event by the same-level complement argument. There are exactly two pure events, hence one per arc. The l-side event forces its sector at the split triangle tip to exceed50 degrees. The other sector is therefore alpha<10 degrees. At the s-side pure event its corresponding angle is unchanged, because the chain goes from triangle to nonagon. If that pure event were a split nonagon tip, its s ray would make angle alpha<10 degrees with an incident unit side. The regular-vertex inequality of §3 forbids it. Thus the s-side pure event is necessarily an actual internal branch with a pure leaf attachment.

If the mixed nonagon tip is also a leaf, its attachment is on the mixed arc between the two triangle flats. The attachment cannot coincide with a pure event: the mixed leaf's same-level 220 sector cannot fit with a pure 220 sector or at a convex pure split tip. There is then a second genuine nonagon internal branch. If the l-side pure event were likewise internal, three internal branch units would leave at most three exterior roots, contradicting R4's all-four-boundary-owner result. In this subclass the l-side event is an actual split nonagon tip.

No general exclusion of B1 with an off-core triangle flat, or of nonsplit B2, is derived here. The R7 finite-owner theorem applies to them with the same fixed alphabet whenever its owner-incidence hypothesis holds.

## 5. HALF-PARITY and the octagon

Continue the exact connected square/octagon W=2 residual from B6 §5.4, B8 §§7.1–7.5, B9 §3: one annulus and one disk, nonidentity core rotation, reflecting exterior system with infinite actual relative linear image. Independent Theorem 2 gives full coverage. Short side1, long square side a, residual r=a-1, a^2=2(1+sqrt(2)). There is one full-square-side pair of length a, one residual pair of length r, two unit crosses and three unit same-octagon pairs.

### 5.1 Common-half-height support

Use the half-integer height cover G_half of R7. An owner height map is h -> delta_i h+lambda_i, delta_i=det A_i, lambda_i integral. Suppose the actual lifted core support has exactly two vertices, one half-height H_S in the source and one H_T in the target. They are nonzero half-integers. Every core owner satisfies

    lambda_i = H_T-delta_i H_S.

Center the height coordinate at these half-heights in the two levels. Every core owner then acts by its sign alone. If all four owners are core owners, every actual return from one cap to itself preserves the centered half-height; its linear action also sends exterior ray height0 to height0 in the original coordinates. A same-cap reversing return would send the centered coordinate -H to +H, which is impossible since H!=0. Every cross must satisfy delta H_S=H_T, so all crosses have the same determinant sign. Thus the connected exterior loop group has no reversing word (equivalently reverse one cap frame if necessary to make all returns preserving). This contradicts the reflecting-loop residual of B8/B9. No assumption that all visible reflecting pairs are on one cap is needed.

If only three owners use the core, let j be the fourth (core-free). Its centered height action has translation

    Delta = lambda_j+delta_j H_S-H_T in Z.

For a word joining levels A and B, all centered translation terms are signed occurrences of Delta, with inverse terms also of magnitude |Delta|. Since exterior height0 maps to0, the resulting centered translation is

    delta_word H_A-H_B.

The residual has a reversing exterior loop; hence either some same-cap return reverses, or the two crosses have opposite signs. In the first case the right-hand side of a same-cap word is an odd integer -2H_A. In the second case the difference of the two cross values is an odd integer 2H_S. In either case Delta divides an odd integer, so Delta is nonzero and odd.

Modulo two each occurrence of the noncore label contributes 1 to the centered translation; signs and inversion do not matter. Thus for every same-cap return, the parity of its j-occurrence count is exactly its reflection bit (0 preserving,1 reversing). For the two crosses the sum of their parities is 0 if their determinant signs agree and1 if they differ. These conclusions hold no matter how long the actual words are.

### 5.2 Coefficientwise closure modulo two

Because j is core-free, all its intrinsic turns are on the 45-degree grid. Factor out its initial unit direction; its relative edge phases are powers of zeta_8=exp(i*pi/4). Its closure is coefficientwise zero in the basis 1,a over the reference field, since a is outside that field. Explicitly, if U,R,A are the sums of its directed root-of-unity phases over lengths 1,r,a respectively, then

    U-R=0,   R+A=0.

All three sums are in Z[zeta_8]. The elementary ring map to F_2 sending zeta_8 to1 is well-defined: its cyclotomic polynomial is X^4+1, which vanishes at1 modulo2. Therefore the counts of records of all three length types on this owner have the SAME parity.

There is just one band of each of the types a and r. Their record counts on j are exactly the occurrences of owner j in their actual words, so the two same-square returns MUST have the same determinant sign. In addition, writing b for their common reflection bit, one has

    (# reversing same-octagon pairs)
      + 1_(the two crosses have different signs) = b mod 2.    (HALF-PARITY)

This excludes all violating return-bit families within the common-half-height support class, without a bound on their raw core or attached-tree word lengths. In particular every six-step core has a two-vertex, three-edge lifted support by R7 §4.3, so mixed determinant signs of the two square pairs exclude the whole six-step case.

The proof uses actual coefficientwise vector closure, not a reduction modulo two of an arbitrary unknown algebraic value of z. Such a reduction would require additional integrality hypotheses and is not used. If the core has more half-height vertices, the common-centering argument need not apply. We have not shown that the support always has two vertices, nor excluded the remaining equal-sign cases. The general ONE-OWNER-FIN theorem gives finiteization for any two-core owner in this fixed-length residual; no full W=2 decision has yet been executed.

## 6. Hexagon/octagon: complete extra-O exclusions and new inventory reductions

Let H be the long hexagon, O the short octagon, O side1, H side L. The exact scale satisfies

    1 < L < 2,  L^2=4(1+sqrt(2))/(3sqrt(3)),
    R_O/L=sqrt(3sqrt(6)/8)<1.

Use R5 §7.3 and R6 §7.5: W=0,2 are closed; all remaining profiles are crossed, with exactly one annulus and all other complements disks (R6 §7). The three inventory classes are:
- W=4, mixed H3/O4 disk, H3 disk, O4 disk, and a two-flat tip-free annulus A;
- W=4, four pure half-tip groups, one annulus and three disks, two extra flats in one tip group beyond the O parity minima;
- W=6, four pure half-tip disks, a two-flat tip-free annulus A, two extra flats in one tip group.

When present, A has two distinct singleton flat boundary circuits by R6 §7.1. Each of its flats is noncrossing and the two adjacent intervals self-pair; the two neighboring vertices must be in the same actual boundary circuit. Two such distinct singleton flats cannot be adjacent: the intervening interval would need a distinct partner with the same two fixed endpoints in the simple cap cycle.

All refined intervals are positive and lie within their full sides. In particular a whole H side cannot cross (it is longer than any O interval), and an interval of a split H side cannot pair to a whole H side. On each cap, the number of crossing intervals has the same parity as the number of refined flats, since both parent side counts are even and the remaining intervals pair internally. Use ETB on actual component/circuit endpoint types, and SCV: a disk with other vertices on the opposite cap and only one vertex on a given cap has both flags at that vertex crossing.

### 6.1 Singleton-flat-in-disk exclusion

**SFD.** If the two intervals adjacent to a refined flat f pair to each other, and both their other endpoints belong to groups different from f's group, then f is a singleton actual boundary circuit. Proof: ETB forces the endpoint f of either interval to map to f rather than to the other endpoint; both flags are linked to each other. If f belongs to a disk complement with any other refined exterior vertex, this is impossible because a disk has just one boundary circuit.

Apply this immediately to the two last extra-O survivors of R6:
- W=4 extra-O, R6 §§7.2–7.3: O1 is a disk containing four O tips and three long flats. Two flats are on the inner-unit-cross side; the third is the only flat on a separate H side. The two intervals of that singly split side self-pair by the residual-sum argument of R6. Both its tips belong to H-tip groups, not O1. SFD contradicts the disk O1.
- W=6 extra-O, R6 §7.4: again O1 is a disk with four O tips, two long flats on the inner-unit-cross side and one sole flat on another H side, whose halves self-pair. The two H tips are outside O1. SFD gives the same contradiction.

Together with the pinned earlier exclusions this closes the ENTIRE extra-O family in each of W=4 and W=6. It is independent of all angle or word variables and requires no matching enumeration. It exploits an actual circuit constraint that was not used at the terminal inventory step of R6.

### 6.2 Extra-H family: all long-side allocations

Now the four pure tip groups are H1,H2,O1,O2, with H1 having two flats, H2 none, and O1,O2 one each. In W=4 one of these is the annulus; in W=6 all are disks and A supplies the sole annulus. Define
- h = number of H1's flats on H (0,1,2);
- o = number of O-group flats on H (0,1,2);
- u = number of A's flats on H (0,1,2) in W=6, and u=0 in W=4.

Call an O-group long flat active if it has crossings. Its group has no other H vertex. It has either both flags crossing or neither. In the latter case it is a singleton circuit, so its group must be the unique annulus. Therefore in W=6 every O-group long flat is active. In W=4 at most one is inactive. Similarly when h=1 the sole short H1 flat either has both flags crossing or is a singleton circuit in the H1 annulus.

All crosses on H must touch an active O-group long flat or a long H1 flat whose group has short vertices. H2 tips cannot cross. The A flats and any inactive O flat cannot be crossing endpoints.

**h=2.** H1 has no short vertex. The only possible crossing intervals join two O-group long flats; at most one such interval exists. An active O flat needs two crosses. Impossible.

**o=0.** If h=0, no eligible H flat exists and whole H sides cannot cross. If h=1 the only eligible short vertex is H1's one short flat, so no short crossing interval can have two eligible distinct endpoints. The case h=2 was closed. Thus o>=1.

**h=1.** Let F_H,F_S be the unique H1 flats on the two caps. If F_S has no crosses, H1 contributes no possible short crossing endpoint; any active O flats would again have only each other as possible long crossing neighbors, which is insufficient. Thus F_S has both flags crossing. It is the only short H1 vertex, and no inactive flat or A flat can be its crossing neighbor. Its two crossing intervals together fill its full O side (it has no other refined flat on that side). Their lengths sum to1. Each corresponds on H to an active O flat joined to a H1 vertex (tip or F_H).

If two O flats are active, their four crossing flags need two further endpoints besides these two H1--O incidences. They must be joined by their common O--O interval. Its short partner is a whole unit side, since the only eligible short flat is F_S and has already supplied its two intervals. Both O flats then lie on the same H side in order H1 vertex--O1 flat--O2 flat--H1 vertex. The three crossing lengths sum to2>L, impossible.

Thus exactly one O flat is active. There are exactly two crosses, both at it, totaling1. If W=4 and o=2, the other O flat is inactive, but W_H=h+o=3 has wrong parity. If W=4 and o=1, the long side of the active O flat must also contain F_H (otherwise both crosses fill L, not1). Their order is H1 tip--O flat--F_H, followed by the residual segment to the other H tip (or reversal). The sole proper noncross H segment of length L-1 has no partner. Impossible.

For W=6, o=1 (both O flats active if o=2). The same residual length L-1 must be paired. All other proper H intervals are incident to the noncrossing singleton A flats, which self-pair. Thus at least one A flat must subdivide that residual itself. Since W_H=2+u is even and u>=1, u=2. One A flat subdivides the residual into two equal halves; the other lies on a different H side, since two singleton flats cannot be adjacent and there is no other exceptional vertex left on the first side. ETB at the inserted A flat makes the far H tip belong to H1. The other A side has both tips in one group and must touch H2: otherwise H2 has all whole flags, impossible by HSTAR for its pure H3 disk. Thus the second A side has both tips H2. We obtain the first W=6 inventory (E61):

    h=1,o=1,u=2,C=2;
    crossed H side: H1 tip -- active O flat -- F_H -- A flat -- H1 tip;
    the first two intervals cross with total length1;
    the last two have length (L-1)/2 each;
    other H split side: H2 tip -- A flat -- H2 tip, halves L/2.
    F_S is sole flat on its O side, both intervals cross.

No equality of the two crossing lengths is assumed.

**h=0.** H1 has two short flats F,G, no long flats. Every active O long flat must have two crossing flags. At least one is active. If exactly one is active, its two crossing intervals fill one whole H side between H1 tips (no other eligible long flat can neighbor it). They sum L. Both must be H1--O crosses. If only one of F,G supplies both short crossing flags then those intervals fill its O side and sum1, not L. Hence F,G each have one cross. If W=4 and o=1, W_H=1 has wrong parity. If W=4 and o=2, the second O flat must be inactive (the unique annulus); it is a singleton on a different H side, and HSTAR forces that side to have both tips H2. This is the sole W=4 extra-H allocation (E4):

    h=0,o=2,C=2, one active O disk and one inactive O annulus;
    one fully crossed H side between H1 tips, its sole flat active O;
    other H split side between H2 tips, its sole flat inactive O;
    F,G each have one cross.

For W=6 with exactly one active O flat, o=1 and parity forces u=1. A's long singleton flat is on a separate H side, again both tips H2 by HSTAR. This gives (E62):

    h=0,o=1,u=1,C=2;
    one fully crossed H side between H1 tips, sole active O flat;
    crosses sum L, F,G each have one cross;
    other H split side between H2 tips, A flat with halves L/2.

The F,G crosses cannot lie on the same O full side because their sum is L>1. Short residual pairings are not fully fixed in E62.

Finally suppose two O flats are active with h=0. If they have no common O--O cross, each is sole flat of a separate H side fully crossed, so the crossing sum is 2L. The four crosses must all be H1--O, so F,G each have both flags crossing and each is sole flat on a short side; their sum is2, impossible. If they have a common O--O cross, it is paired to a whole unit O side (a short flat that could be an endpoint belongs to H1 or is noncrossing, not either active O group). The two O flats then lie on one H side between H1 tips, all three intervals crossing with total L. The two H1--O crosses sum L-1. Again they cannot both be incident to the same short flat, which would give sum1; F,G each have one cross. W=4 has W_H=2, inconsistent with C=3. W=6 forces u=1. A's long singleton is separate and its tips are H2. This gives (E63):

    h=0,o=2,u=1,C=3;
    one fully crossed H side between H1 tips with two active O flats;
    inner cross length1, outer crosses sum L-1;
    other H split side between H2 tips, A flat with halves L/2;
    F,G each have one cross.

F and G may be on different short sides or, subject to the remaining actual circuit constraints, separated by A's short singleton on one side; we do not assert that they must be on distinct full sides in this last case. This exhausts the allocations (h,o,u) without enumerating the return matching or reflection bits.

### 6.3 Six-tip order and actual split in E4, E61–E63

In every retained extra-H inventory there are precisely two split full H sides, one with both tips H1 and one with both tips H2. H2 is a disk with three H tips and w=0; it has H resource p=0 by ANGLE/EULER and all its tips are unsplit. H1 is a disk with three H tips and w=2, p=1, q=2.

There can be no whole H2--H2 side. A cyclic six-tip order with three H2 tips has at most two H2--H2 adjacencies, one already split. If there is another, it is the sole remaining whole H2--H2 side and cannot be paired with a distinct whole side of the same endpoint types. It cannot pair with a proper segment of smaller length either. Thus H2 has exactly one adjacency. With two colors of three tips each, the number of same-color adjacencies is equal in the two colors (both have equal numbers of transitions across their cuts). H1 likewise has exactly one adjacency. Up to cyclic shift and reversal the tip order is

    A A B A B B,   A=H2, B=H1.

The split sides are AA and BB. The open long arc between the two split sides contains the four successive tips A,B,A,B, whose first and last are opposite H vertices. One physical owner cannot contain them all, because the opposite parent lies in a disk of radius strictly less than L. A split tip is therefore required in the interior of that arc. The A tips are unsplit; splitting either endpoint of the arc would still leave an owner containing all four consecutive tips. Hence the isolated interior B tip is the unique split H tip. It is simple and consumes H1's entire p=1.

Both split full sides must contain true roots. If all true open roots were on just one of them, the two exterior arcs from the isolated split tip to the outermost such roots on that side would contain the six H tips with the split tip counted twice, at least seven tip occurrences in total. One arc would contain at least four consecutive tips; the other roots on that one side would not split any of those tip arcs. This is impossible by the diameter bound. There must be a genuine root on each of the two split sides. In particular the H2-side singleton is genuine.

All these inventories have complete original coverage: in E61–E63 use the two singleton half-turns of A, as in R6; in E4 use the inactive O annulus's singleton long flat, which likewise has half-turn boundary holonomy. Independent Theorem 2 applies. At the split B tip in H1's disk the two sectors are each 60 degrees. Indeed cut any incident bridge away from this source tip. Modulo pi its flow is congruent to minus 60 degrees times the number of other H tips on the far side (0,1,2); no O tips lie in the group. The only possible value strictly between60 and180 degrees is120, since the sector is strictly less than the full 120-degree tip angle. Thus each owner angle there is60, consistent with the two-sector resource. This proof does not use IRR-CORE at a disk vertex.

In E61, F_H is necessarily an added cut because H1's resource has been exhausted by its split tip. The A flat on H2's split side is genuine and exhausts p(A)=1, so the A flat on the crossed H1 side is also an added cut. The active O flat on the crossed side must then be a true root. These facts must be retained in any physical realization attempt; treating all refined flats as true roots would be incorrect.

E4 has a completely fixed length vector. F,G are the only short flats; each has one cross and they cannot be on the same side (sum L>1). Their two remaining proper short intervals pair to each other and sum 2-L, so the crosses each have length L/2 and residuals each 1-L/2. Both H split sides have halves L/2. All other intervals whole. E61–E63 retain possible scalar freedoms; the specified sums and half-lengths are exact, but we have not derived a finite set of all their full length vectors.

### 6.4 W=4 mixed-tip class

Let M be the mixed H3/O4 disk with one flat, H2 the pure H3 disk with w=0, O1 the pure O4 disk with one flat, A the two-flat annulus with singleton flats. H2 has no crossings at its tips. A is noncrossing.

If both M and O1 flats are on O, no H flat can be a crossing endpoint, impossible. If both are on H, the sole H flat of O1 needs two crosses; all eligible short crossing endpoints are genuine tips (only A flats are short and noncrossing), so both crosses have length1 on the same full H side, impossible since L<2.

**M flat on H, O1 flat on O.** The only eligible H flat is M's. Each crossing has length1 (no eligible short flat); two adjacent crosses exceed L, so there is exactly one cross. Its split side has remaining length L-1. The sole residual proper H interval must be paired; all others come from A singleton pairs, so one A flat must subdivide that residual. Parity W_H=1+u odd requires u even, and u>=1 gives u=2. The other A flat is on a separate side, with both tips H2 by HSTAR (if not, H2 would have all whole flags). ETB at the inserted A flat forces both tips of the crossed side to belong to M. The two residuals are equal (L-1)/2. The O1 flat is the only short flat, its halves pair, hence are each 1/2. This gives (M41):

    one H cross side: M tip -- M flat -- A flat -- M tip (or reverse),
    lengths 1, (L-1)/2, (L-1)/2;
    other H split side: H2 tip -- A flat -- H2 tip, halves L/2;
    O1 short flat halves 1/2.

**M flat on O, O1 flat on H.** O1's sole long flat needs both crosses. It is the only eligible H flat, so lies alone on a full H side between M tips. The two cross lengths sum L. At least one cross is proper on O (since L!=2). The only eligible short flat is M's. If both crosses touch it, they fill its full side (its two neighbors must be eligible short tips, no A flat can be a crossing endpoint), sum1!=L. Hence exactly one proper cross of length L-1 and one whole unit cross. The remaining short segment of length 2-L must pair. Other proper short intervals are A singleton pairs, so an A flat must subdivide that residual itself, with equal halves. Parity W_H=1+u even gives u=1. The other A flat is long, sole split of another H side, whose tips are H2 by HSTAR. The short residual endpoint beyond A must be a M tip by ETB. We obtain (M42):

    one fully crossed H side between M tips, sole O1 flat;
    cross lengths 1 and L-1;
    other H split side H2 tip -- A flat -- H2 tip, halves L/2;
    short side O1 tip -- M flat -- A flat -- M tip (or reverse),
    lengths L-1, (2-L)/2, (2-L)/2.

These reductions are necessary inventories, not assertions that their endpoint pairings or physical configurations are realizable. M41 and M42 both have fixed length vectors. A's two half-turn circuits give original coverage in both.

### 6.5 Remaining (6,8) ledger and improved polygonality theorem

The remaining families are contained in the following SIX inventories (all inherited exclusions still apply):

| W | Inventory | Scalar status |
|---|---|---|
| 4 | E4: extra-H, one active O disk, one inactive O annulus | fixed |
| 4 | M41: mixed M flat long, both A flats long, one cross | fixed |
| 4 | M42: mixed M flat short, A one flat per cap, two crosses | fixed |
| 6 | E61: extra-H, h=1,o=1,u=2, two crosses | fixed sums and halves, possible variable crosses |
| 6 | E62: extra-H, h=0,o=1,u=1, two crosses | fixed sums and halves, short residuals remain |
| 6 | E63: extra-H, h=0,o=2,u=1, three crosses | fixed inner cross and sums, possible variable outer crosses |

No extra-O inventory survives. All six classes have a nonidentity half-turn annulus: for E4 it comes from the inactive O group's singleton long flat, and for the other five from the two-flat tip-free annulus. All other complements are disks. By independent Theorem 2 every hypothetical 4-piece Jordan solution of (6,8) therefore has **complete exterior-record coverage of its original owner boundaries**. This strengthens R5's fixed-motion polygonalization and threshold equivalence: no replacement is needed. This conclusion concerns actual four-piece solutions, not arbitrary greater piece counts.

For W=4 the three fixed length alphabets permit ONE-OWNER-FIN if a two-core owner or another bounded nonzero-closure owner is present. For W=6 a uniform fixed length alphabet or an appropriate positive lower bound plus further closure control has not been established in all the remaining cases. No whole W value or entire pair is claimed excluded by these reductions. In particular none of the six inventories is asserted to have an actual witness.

## 7. Verification

New strict numeric comparisons use rational intervals already verified in R4–R6. The following small exact check was executed. The last check is just the binary cyclic order of three A and three B tips with one same-color adjacency each, not any matching census.

```python
from fractions import Fraction as F
from itertools import combinations

l,D=F('2.7784'),F('2.92382')
assert l*l+1>D*D
# s/2 > sin40, using the pinned sin40 upper bound
assert (l/2)/2>F('.643')

r0,r1=F('1.4142135'),F('1.4142136')
g0,g1=F('1.7320508'),F('1.7320509')
assert r0*r0<2<r1*r1 and g0*g0<3<g1*g1
assert 1<4*(1+r0)/(3*g1)<4*(1+r1)/(3*g0)<4
q0,q1=F('2.4494897'),F('2.4494898')
assert q0*q0<6<q1*q1 and 3*q1/8<1

P='AABABB'
orbit={z[j:]+z[:j] for z in (P,P[::-1]) for j in range(6)}
for ids in combinations(range(6),3):
    w=''.join('A' if j in ids else 'B' for j in range(6))
    if (sum(w[j]==w[(j+1)%6]=='A' for j in range(6))==1
        and sum(w[j]==w[(j+1)%6]=='B' for j in range(6))==1):
        assert w in orbit
print('Exact containment/scale checks and six-tip cyclic-order check passed.')
```

The proof of the main finiteization theorem uses the effective but potentially enormous BLOCK-PACK bound as a premise. Its finite root enumeration and subsequent QE are termination arguments, not computations claimed to have been performed. The nonagon core analysis is an actual endpoint-spine proof using strict angles and the two boundary walks; it never assumes a limiting zero-sector decomposition is Jordan. The hexagon reductions are length, circuit and resource deductions. No numerical optimizer or matching search is used as a nonexistence certificate. No Lean or external referee verification was done.

## 8. Current classification and precise missing steps

The four-piece candidate set remains

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

The inherited Dudeney minimum is4; the other eleven remain unresolved. The prior PD10 exclusion of (5,10) and other numerical lower bounds remain unchanged.

| Priority | Existing range | R8 actual result |
|---|---|---|
| (3,9) | [4,8] | Type A both-roots-on-core excluded, exact remaining core/angles and sole sharp chain, c>=8; split B1 branch exclusion; bounded nonzero owner gives global finiteization |
| (4,8) | [4,5] | connected W=2 common-half-height support mixed-sign exclusion and parity test; two-core-owner subclasses uniformly finite |
| (6,8) | [4,7] | all extra-O classes excluded, six reduced inventories remain, all original full coverage, W4 lengths fixed |
| other eight unresolved | unchanged | ONE-OWNER-FIN and SHORT-END under their hypotheses |

For type A the sharp-limit target is now concrete: alpha->0 on the Z--V chain with lengths (l,1), paired long-word equality (A-LONG), at least one pure split event, and straight/reflex far unit-end sectors on the narrow owner. The rest of the core has a uniform angular margin. A proof that these actual chains cannot diverge, or a proof that some owner has a bounded nonzero closure, would complete finiteization for this type. Neither is established here. The other nonagon types and octagon supports with more half-height vertices need further work.

For hexagon/octagon the remaining scalar and physical tasks are precisely the six inventories, rather than the prior extra-O and extra-H allocation families. For all W4 cases and any fixed-length subcase of W6, the new finite-owner result could avoid sharp limits if the required owner incidence can be forced. For variable length vectors, the finite root argument is not automatic.

No general sharp-limit exclusion, uniform bound for every remaining regular-pair witness, new exact minimum, or complete classification is claimed. No new counterexample with fixed regular parents is asserted. Only ROUND-08.md is added on the existing theory branch. All other research branches, earlier rounds and Context remain read-only.
