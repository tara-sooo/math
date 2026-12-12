# Round 06 — Angular flows, limits of word-length bounds, and finite reductions

2026-12-12 JST. Independent paper research on the existing theory branch. Same exact-cover model: finite closed Jordan disks with pairwise disjoint ambient interiors in both placements, arbitrary individual Euclidean isometries including reflections. No null-boundary-area, finite perimeter, rectifiability, general internal synchronization or unproved polygonalization hypothesis.

## 0. Outcome

There are three principal results.

**(I) LONGWORD counterexample.** Complete exterior-record coverage, even with two pieces, all complementary surfaces disks, fixed parent side-length lists, a fixed finite record-length alphabet, a positive uniform minimum record length, uniformly bounded diameters, and a fixed macro-skeleton size do NOT imply a uniform bound on expanded return-word length, perimeter, or number of reflex vertices for general convex polygons. There is an explicit family of noncongruent convex hexagon pairs, indexed by N>=2, with

    total record count Q_rec = 4N+4,
    two return words of length 2N each,
    eight macro chains,
    minimum record length 1.

The two actual motions are translations. With these motions and these parents the dissection is unique among arbitrary Jordan partitions, so no fixed-motion shortening to uniformly bounded complexity is possible even if one changes the contact graph or the individual piece areas. The parent angles, and hence the parent shapes, vary with N. This is NOT a counterexample for a fixed pair of distinct regular polygons, or to a replacement that changes the motions. It identifies precisely a limitation of the R5 MACRO and length-alphabet approach.

**(II) ANG-FLOW (angular network flow).** In the complete-record setting, the physical endpoint graph is a network carrying the intrinsic signed turns of all recorded corners. Its vertex demands are exactly the physical sector sums. The dimension of the space of turn assignments is the total free rank of the complementary surfaces, not the number of ordinary vertices. For regular parents all bridge turns lie on an explicit rational angular grid; in a unique-annulus residual the entire angular freedom is one parameter, with coefficients 0,+1,-1 at each intrinsic corner. If the scale square has a negative real conjugate and all complements are low-topology, no actual solution with a unique annulus may have even ONE rational-angle corner on its endpoint core. Moreover the tangent-half-angle parameter of that core is algebraic, and its field must contain the actual scale. This is a finite test of entire word families, not a bound on their expanded lengths.

**(III) Concrete new profile exclusions and positive finite subcases.**
- Triangle/nonagon: any split triangle tip in the residual must be a simple root on the endpoint core, with first inward record of length 1. Every corner between two length-(L-1) records has smaller angle exactly 20 degrees. In nonsplit order B2, each disk among Y,Z cannot contain a degree-four nonagon branch. Its remaining physical branch configurations are reduced to explicit sectors of 60,40,260 degrees at the long/half-long tripod, with the length-(L-1) ray on the 40-degree side.
- Square/octagon connected W=2: every noncore corner lies on the 45-degree grid, every core corner is irrational, and any noncore corner between two length-square-side records has smaller angle 45 degrees. A core with a straight-through corner, or any other certified rational-angle sector, is excluded regardless of all word lengths.
- Hexagon/octagon: in the remaining W=4, four pure tip groups, extra flats in an O-tip group, all cases with both H groups disks are excluded. If one H group is the unique annulus, the case with both split sides in the H disk is newly excluded by a joint two-branch angle-flow obstruction. Only one split side in each H group remains for this extra-O family, with prescribed tip order, one split singleton tip, and fixed scalar lengths. For W=6, one two-flat tip-free component and extra flats in an O group, all cases except a single four-split-side inventory are excluded. The two-flat exceptional component is necessarily an annulus of singleton half-turn circuits in BOTH W=4 and W=6 connected regimes; hence original polygonality (not just replacement) holds there.
- A uniform positive finite-decision theorem for fixed noncongruent algebraic convex parents and two pieces whose motions have the same linear part. More generally complete-record profiles with relative translations in bounded integer multiples of one vector admit an explicit uniform word-length bound. These are limited positive subclasses, not the dense-motion residuals of the regular-polygon classification.

No unrestricted new pair-level numerical exclusion or exact minimum is claimed. C12 is unchanged, with eleven non-Dudeney candidates. In particular the full (3,9), (4,8), and (6,8) four-piece nonexistence problems remain open. No general uniform bound or realization-preserving shortening theorem for the fixed regular pairs is proved. The counterexample, angular flow, finite subclasses and physical exclusions are rigorous paper results relative to the pinned interface; no Lean or independent referee certification.

## 1. Fixed inputs

- [Theory R5](https://github.com/tara-sooo/math/blob/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory/ROUND-05.md), blob 52a5e9247a04805a5f437c5ba93147d2304701f6. §§2 (GAP and spine),3 (LOW-POLY),5 (MACRO),6 and7 (exact trial residuals).
- [Independent classification proof](https://github.com/tara-sooo/math/blob/dd41af06f2272c5a594d47b7d56f4ff2092e84be/research/regular-polygon-four-piece-classification/PROOF.md), blob 144ec1f0f543d4ab7405c570b653b85304e31779. Theorem 1 and Theorem 2, not a complete classification.
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds). B1 §§1.2–1.4 (blob 85bd240ee4f5c56719d464688692c0a9168596c6); B2 §2.2 DFA_ext; B3 §1 CB; B7 §§1,8 (blob ad680a35bdc5583e046f34f97131885b039707bf); B8 §7; B9 §§3,5,7,9,12 (blob 19b6ece6036eee42c310271e043b4d0d9eba17cb).
- [Theory R1–R4 at the R5 pin](https://github.com/tara-sooo/math/tree/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory). R2 §4.2 (blob 7dbb9ba026aa6f8541039bec8b32b44e246d373b), R3 LSD/IRR, R4 §§3–6 (blob 7f5476a336e1d81351d8cd420c193b3df814373e), in particular the exact A/B1/B2 physical reductions and corner tracing.

The relevant portions were fetched at immutable pins. The branch head at the start of this round was exactly 1a7f53792378c8e7d7e5e19cc852b230c1cb6570. The earlier paper interface is a premise; no comprehensive prior-proof audit is claimed.

Write S,T for the parents and f_i for the actual individual isometries. In the B1 finite exterior construction, each pair of exterior intervals has a finite regular itinerary alternating congruence steps and ordinary seam switches. Record one intrinsic interval for each congruence step, taking an itinerary only once, not also its reversal. Write n_b for the number of steps of band b, ell_b for its positive length, e for the number of bands, and Q_rec=sum_b n_b. Complete-record coverage means the union of the closed records on every intrinsic owner boundary is the whole boundary. In that case the original pieces are polygonal and their total perimeter equals sum_b ell_b n_b (R5).

D is the physical endpoint graph of independent Theorem 2 and R5 GAP: vertices are actual endpoint positions, tagged by placement; each distinct intrinsic owner endpoint gives one vertical edge joining its two positions. It immerses into the owner graph Gamma. D decomposes into subgraphs D_P for the complementary surfaces P. In the full-coverage case R5 §2.1 makes D_P a spine of P. This can be seen by cutting each owner cylinder at its chosen middle strips: each residual rectangle spans one actual recorded endpoint, so it collapses horizontally onto that vertical edge. The level seam and cap-gap collars collapse onto the corresponding physical vertices; the collapses agree on shared recorded rays. This includes all ordinary bends, added exterior cuts and true multi-sites. No entire unrecorded cylinder remains in full coverage.

Consequently D_P is connected and has cycle rank 1-chi(P). If P is a disk it is a tree. If P is an annulus it is unicyclic. Its cycle edges have one incidence on each boundary walk of P, while each bridge is used twice on the same boundary walk. These statements follow also by removing attached trees in its regular neighborhood. They concern actual lifted walks, not just words in Gamma.

## 2. LONGWORD: exact counterexample to uniform expansion bounds

### 2.1 Two noncongruent convex hexagons of fixed side-length lists

For an integer N>=2 put

    d=1/N, b=d/2, h=sqrt(1-b^2).

Use coordinates (x,y), and let the middle portion have 0<=y<=h. Write t=y/h. The source S has horizontal slices

    [p(t),p(t)+1],   p(t)=-bt,

in the middle. Attach a lower triangular cap with base [(0,0),(1,0)] and apex (1/3,-1), and an upper triangular cap with base [(-b,h),(1-b,h)] and apex (1/2-b,h+1).

The target T has middle slices

    [q(t),q(t)+1],   q(t)=-b+bt.

Its lower cap is the source lower cap translated by (-b,0), and its upper cap the source upper cap translated by (+b,0). These formulas define the closed convex hexagons, including their common-y boundary slices.

Strict convexity follows from monotonicity of the left/right side slopes: the left boundary slopes as y increases are -1/3, then +/-b/h, then 1/2, and the right boundary slopes are 2/3, then +/-b/h, then -1/2. For N>=2, b/h<1/3 (equivalently 9b^2<1-b^2). Thus the left boundary is convex and the right concave, with strict turns at their joints; the triangular apexes are convex as well.

Both hexagons have the same fixed cyclic side-length list (in the corresponding order):

    sqrt(10)/3, sqrt(13)/3, 1, sqrt(5)/2, sqrt(5)/2, 1,

up to a cyclic shift or reversal. The two middle edges have length sqrt(b^2+h^2)=1; the caps are unchanged under translation. Their area is h+1, equal by the slice formula. Their diameters are less than 4: all x coordinates lie in [-b,1] and the height is h+2<=3, so squared diameter <=(1+b)^2+9<16.

They are noncongruent. The lower and upper apexes are distinguished individually by their incident unordered length pairs: the lower is the only vertex incident to both distinct lower-cap lengths, the upper the only one incident to two sqrt(5)/2 edges. Their squared distance differs between S and T by

    (1/6+b)^2 - (1/6-b)^2 = d/3 >0,

the vertical separation h+2 being identical. Thus no plane isometry, including reflection, maps S to T.

These are convex hexagons, not regular hexagons. Although the side lengths are fixed, the parent angles vary. We keep that distinction throughout.

### 2.2 Two pieces and their exact covers

Choose actual motions

    f_A(x,y)=(x+b,y),  f_B(x,y)=(x-b,y).

In the middle strip of S define, for j=0,...,N-1,

    A_j(t)=[p(t)+jd, p(t)+jd+dt],
    B_j(t)=[p(t)+jd+dt, p(t)+(j+1)d].

The closed owner A is the union of all these middle A portions with the upper cap; B is the union of all B portions with the lower cap. At t=0 the A triangles taper to their distinct bottom tips and B fills the slice; at t=1 B triangles taper to their distinct top tips and A fills the slice. Each owner is one nondegenerate closed polygonal Jordan disk.

Here is an explicit Jordan proof rather than just a slice-measure argument. Their shared seam is the simple polygonal crosscut of S beginning at (0,0). It follows, in alternation,

    (jd,0) -> ((j+1)d-b,h)
       -> ((j+1)d,0)  (if j+1<N),

for j=0,...,N-1, ending at (1-b,h). For 0<t<1, the left-to-right order of all its segment positions is strict; their only contacts at t=0,1 are the intended consecutive joints. This proves simplicity. The crosscut theorem and the explicit slices identify its two sides as the displayed A and B. Thus the closed cover and interior disjointness hold at every point, not only almost everywhere. The seam has 2N-1 actual noncollinear segments, all of length 1. Each owner has three exterior edges and these seam edges, hence 2N+2 polygon sides.

At target height t the images have the exact order, cell by cell,

    f_B B_j = [q(t)+jd, p(t)+jd+b],
    f_A A_j = [p(t)+jd+b, q(t)+(j+1)d].

The first equality of left endpoints uses q=p-b+dt, and the next uses d=2b. They fill [q,q+1] with disjoint slice interiors, with correct closed boundary overlaps at endpoints. The lower and upper caps are mapped to exactly their target caps. Thus the two transformed Jordan disks give an exact target cover with disjoint ambient interiors. Their common seam is the analogous alternating simple crosscut in T, with source owner order interchanged. This also follows directly from the isometries and the exact slice identities.

### 2.3 Actual regular returns: full coverage and unbounded expansion

There are exactly six exterior band pairs. Four are direct congruences of the cap sides. The two source middle sides pair to each other by a long same-source return of length 2N congruence steps; the two target middle sides pair to each other by another of length 2N.

To check the actual words, fix 0<t<1. The source positions of the first family of middle segments are

    p(t)+jd,       j=0,...,N.

The endpoints j=0,N are the two source exterior sides; the rest are ordinary seam segments. The target intermediate positions are

    p(t)+jd+b,     j=0,...,N-1.

Starting on the source left side in A, translate by +b, switch from A to B at the ordinary target seam, and apply f_B^(-1), obtaining the next source position at +d. Switch back to A if it is internal. Repeat N times to reach the source right side in B. All open segment points follow this same finite path, no branch is encountered, and there are 2N congruence steps.

The other family starts on the target left side in B. Its target positions are q(t)+jd, j=0,...,N, and the intervening source seam positions are p(t)+jd+dt, j=0,...,N-1. Applying f_B^(-1) then switching to A and applying f_A increases the target coordinate by d. Again exactly 2N steps reach the other exterior side. These words are actual regular itineraries, not arbitrary formal isometry products. Their interior positions are distinct, and they cannot be shortened as actual itineraries of this partition.

The two families together use every middle-seam occurrence on every owner, plus the exterior middle sides. The four direct cap pairs cover all remaining owner segments. Hence complete exterior-record coverage holds. The exact values are

    Q_rec=2N+2N+4=4N+4,
    min ell_b=1,
    alphabet={1,sqrt(10)/3,sqrt(13)/3,sqrt(5)/2}.

The two parent perimeters, alphabet and side-length lists are fixed. All 4N+4 records are maximal straight boundary segments on the individual owners (no consecutive collinear records); their number of reflex vertices also tends to infinity, since at each of the 2N-2 ordinary seam bends one owner has a reflex sector.

There are no added exterior cuts or internal physical multi-sites. The four true roots are original parent vertices, two per placement. Thus M=12, R_tot=4, I=0, and MACRO-COUNT is exact, giving eight macro chains. For clarity the four boundary circuits of N are the two corresponding apex pairs and the two four-vertex circuits at heights y=0,h. This follows by the direct cap endpoint pairings and the two same-cap middle-side returns just calculated. There are six bands and chi(X)=0, so sum chi(P)=4. Since every complement has a boundary and there are only four circuits, all four complements are disks. No residual topology has been hidden in the construction.

The small convex sectors of the zigzag have angle 2 arcsin(b), tending to zero. This is compatible with ANG-FLOW below: the parent demand angles vary with N even though the parents' side-length lists do not.

### 2.4 Fixed-motion uniqueness: no shortening of the partition with these motions

Here is a general uniqueness argument for two pieces with nonzero relative translation. It applies to arbitrary Jordan boundaries, not only polygonal replacements.

Gauge by f_B^(-1) on the target. Now B is stationary, A moves by the nonzero vector v=(d,0), and T' is the gauged target. For any two proposed Jordan solutions (A,B) and (A',B') with these motions, remove from the plane the boundaries of their pieces, the parents, and all their translates by integer multiples of v. This is a countable union of closed nowhere dense sets; its complement is dense and invariant under translations by v. At every point of this complement the ordinary indicator identities are legitimate, because boundary membership has been excluded, not assumed measure zero.

For the first solution,

    1_S(x)-1_T'(x)=1_A(x)-1_A(x-v).

The same equation holds with A'. Subtract and iterate in the -v direction. Since A,A' lie in the bounded parent S, the difference of their indicators eventually vanishes; hence it is zero at the starting point. Thus A and A' agree on the dense generic set. Closed Jordan disks are regular closed (closure of their interiors), so agreement there implies A=A': any difference would give a nonempty open subset of one interior disjoint from the other closed set. The complementary piece is then uniquely determined, or the same indicator argument gives B=B'.

Applied to the displayed hexagons, this proves uniqueness among all Jordan dissections with the specified motions, even if one abandons the original areas and contact graph. The number of actual necessary polygon segments in a fixed-motion replacement is exactly that of the displayed pieces, growing with N. There is no way to replace its long words by short formal words while keeping the same physical cover.

**Scope of the counterexample.** It refutes an upper bound depending only on fixed k, the numbers of parent sides, their side-length lists, a uniform diameter upper bound, a record-length alphabet (even the fixed alphabet above), a uniform positive minimum record length, nonnegative complementary topology, or the bounded macro-skeleton size, in the general convex-parent setting. It does NOT show unbounded complexity for a SINGLE fixed parent pair; S,T change with N. It also does not refute an unrestricted shortest-dissection bound if motions can change. The side-count and fixed-angle restrictions of distinct regular polygons remain potentially decisive. No claim that unbounded complexity always forces small angles is made; only this explicit mechanism is exhibited.

## 3. ANG-FLOW: exact angular network equations

### 3.1 Flow at actual physical endpoints

Assume complete exterior-record coverage. At an intrinsic recorded endpoint e on a particular owner, let theta_e be the real interior sector angle of that polygonal owner, in (0,2pi), including theta_e=pi for a collinear record subdivision. The same angle occurs in both placements by actual congruence, even when f_i reflects. Define its signed turn

    beta_e = pi-theta_e,  -pi<beta_e<pi.

Orient each edge of the actual physical endpoint graph D from S to T and put flow beta_e on it. At a physical vertex v of D let d_v be the number of real owners there, and theta_parent(v) the full available physical angle: 2pi for an interior vertex, the parent corner angle at an exterior tip, and pi at an exterior flat. The exact sector sum gives

    sum_(e incident to v) beta_e = d_v pi - theta_parent(v).

Thus the oriented divergence is

    div beta(v) = b_v,
    b_v = +[d_v pi-theta_parent(v)] at S,
          -[d_v pi-theta_parent(v)] at T.           (ANG-FLOW)

At every ordinary interior endpoint d_v=2 and b_v=0. At a true exterior root the positive demand includes its inward valence times pi plus the genuine exterior defect if a tip; at an unsplit exterior vertex it is just that defect. The equations are exact, not angle sums at hypothetical smooth tangents. The full record coverage supplies two actual straight collars for every real owner sector. All branch and root incidences are present: a regular record interior cannot contain a physical multi-site or an exterior original mark on its actual itinerary.

The sum of b_v on D_P is zero, also by the inherited ANGLE ledger. Each degree-two ordinary endpoint just transmits a turn with the opposite sign when changing owner. For a chain whose endpoints are at the same placement, their sector angles add to 2pi; for opposite placements they are equal. This is the finite macro-chain turn transport, now embedded in a global linear system.

### 3.2 Exact dimension and integral coefficients

For each connected D_P choose a spanning tree. Set the cotree edge flows initially zero, and solve the tree equations by summing b_v over cuts. This gives a particular solution beta^0. Every homogeneous solution is a linear combination of the oriented fundamental cycle flows, with coefficients on edges 0,+1,-1. Thus

    beta_e = beta_e^0 + sum_j epsilon_ej x_j,
    epsilon_ej in {0,1,-1},
    number of x_j = |E(D_P)|-|V(D_P)|+1 = 1-chi(P).

This is the exact dimension of the linear angle-sum solution space before strict sector inequalities and geometric realization; those further conditions may remove solutions or lower its dimension. It is independent of Q_rec. It also holds on the compressed D_bar with the sign conventions of each oriented chain. In particular for disks all turns are fixed by demands; for annuli a single cycle variable remains. A Möbius-band spine has the same cycle count in the graph equations; no orientation of X is needed for this flow.

For regular parents m,n let

    d_ang=lcm(m/gcd(m,2), n/gcd(n,2)).

All b_v are in (pi/d_ang) Z. The particular solution therefore has that grid, with a useful uniform coefficient bound: the total positive demands over the source are 2k pi and the total absolute negative demands over the target are 2k pi. This is the physical branch resource plus the parent exterior turn sum 2pi, or the sum of the k owner polygon turns. A cut sum has absolute value <=2k pi. Therefore

    beta_e^0 = (pi/d_ang) z_e,  |z_e|<=2k d_ang.

Choose the x_j as actual flows on the cotree edges, so x_j in (-pi,pi). This proves a uniform FINITE ALPHABET OF AFFINE ANGLE EXPRESSIONS at all ordinary and special recorded corners, even with unbounded expanded words. The coefficients on a given corner do not grow with its chain length. The number of variables is the total complement rank, smaller than simply assigning an independent angle to each branch sector as in R5.

For a bridge e of D_P the flow is exactly the signed demand on one side of its cut. This supplies simple modular tests: ignore all integer-pi resource terms and keep only the genuine tip defects. At a split tip every owner's theta is strictly smaller than the parent tip angle, so beta is strictly larger than its exterior defect. Such a bridge can sometimes be excluded using only the tip counts on the possible far-side subtree. No interval matching enumeration is involved.

A necessary feasibility test for any bounded MACRO skeleton is now: solve these flow equations and sector capacity inequalities, add the length-colored corner containment conditions (e.g. two required rays and their endpoint distance must fit the opposite parent), and reject all words of that skeleton if the test is inconsistent. With prescribed algebraic ray lengths one can express cosine-based containment tests using sin/cos variables for the bounded number of cycle parameters and the rational grid constants. The finite list of possible principal sector branches is bounded because the parameters and coefficients above are bounded. This is a finite angle/corner test, not yet the full geometric feasibility decision: directions along an expanded owner boundary can accumulate many of these turns.

### 3.3 Field consequence and irrational-core theorem

After fixing the cap frames, every directed straight record ray in either placement has direction obtained by adding sector angles and half-turns to a reference parent side direction. Indeed the finite physical embedded graph including the outer boundary is connected. Walk along its edges and around its vertices; at a vertex the directions of its incident rays differ by sums of the actual consecutive owner sectors. Thus all directions are integer combinations of the angular grid and the cycle parameters, plus a reference direction.

Each actual owner maps at least one such directed record ray to its corresponding ray in the other placement. Its linear part, including the reflection case, is thereby determined by the two direction angles and its determinant sign. In the connected N setting align a cross as in DFA_ext, so both cap reference directions are rational angles. Let K0 be a real cyclotomic field containing the cap directions, all sin/cos of the angular grid, and the regular unit-side area coefficients. All actual owner matrices belong to

    K=K0(cos x_1,sin x_1,...,cos x_r,sin x_r).

The integer coefficients in direction combinations can be large; only the number of variables and the single-corner coefficients have been bounded.

Suppose all complements have nonnegative Euler characteristic and the equal-area scale square L^2 has a negative real conjugate in the reference field. If all x_j are rational multiples of pi, K is contained in a totally real cyclotomic field containing K0. The negative real conjugate of L^2 extends to that field, so L cannot belong to it. DFA_ext (B2 §2.2) contradicts the actual solution. This is an angle-flow route to the rational-owner-field obstruction; it uses actual polygonality and does not assume that the finite visible holonomies alone pin the actual owner matrices.

**IRR-CORE.** In the connected, full-coverage, unique-annulus-plus-disks case with negative conjugate, all bridge turns lie on the rational grid, and EVERY edge of the unique endpoint cycle has an irrational multiple of pi as its turn. In fact there is only one variable x, and every cycle flow is +/-x plus a grid constant. If any of them is rational-angle, x is rational-angle, which is impossible by the preceding field argument. In particular a single certified straight-through corner or any other certified rational-angle sector on the cycle eliminates the whole profile, for arbitrary expanded words.

There is also an arithmetic restriction stronger than merely irrational angle. Choose x as the cotree flow, -pi<x<pi, and u=tan(x/2). Then

    K0(cos x,sin x)=K0(u).

By DFA_ext in this actual field a solution requires L in K0(u). But L is algebraic over K0 and L notin K0, because L^2 has a negative real conjugate and K0 is totally real. If u were transcendental, the rational function field K0(u) would contain no new elements algebraic over K0: if a nonconstant rational function of u were algebraic over K0, its defining equation would make u algebraic over that algebraic extension. Contradiction. Therefore u is algebraic, and K0(L) is a subfield of K0(u). In particular [K0(u):K0] is even, since L^2 in K0 and L notin K0.

For every real embedding sigma of K0 with sigma(L^2)<0, the extension K0(u) has no real embedding extending sigma. Equivalently the minimal polynomial of u over K0, after applying sigma to its coefficients, has no real root. Otherwise the embedding would send L to a real square root of a negative number. This gives a direct test of any proposed exact value of the single invisible turn. No uniform bound on the algebraic degree of u follows: the expanded closure equations may have unbounded exponents. We do not claim to have solved those equations by the field observation alone.

## 4. Positive quantitative finite subcases

### 4.1 Repetition and separated-orbit bounds

On an actual regular return choose its interval midpoint. Its ordinary point path cannot repeat a tagged state (placement, owner, intrinsic point): by deterministic reversible regular transitions, a repeat would make a cycle and could not lie on a path between two exterior starts. This is the same nonrepetition used in B1 and independent Theorem 2.

If a consecutive subword v^r of an actual itinerary consists of r repetitions of a nonempty closed-level word v (an even number of congruence steps), evaluate v as the actual isometry h in that level. Repetition starts have the same owner tag, at points h^j(x). In a parent of diameter D:
- if h has finite order s, r<=s, since a longer repeat gives a repeated tagged state;
- if h is translation by a nonzero vector a, r<=floor(D/|a|), since the start and the final physical endpoint of all r repetitions lie in the parent;
- if h is a nontrivial glide reflection and h^2 is translation by a, then floor(r/2)<=floor(D/|a|);
- if h fixes the chosen midpoint, r<=1, regardless of its linear order.

These are tests of actual repeat blocks; they do NOT license deleting a subword with the same formal isometry. They leave arbitrary aperiodic words and small translation drifts uncontrolled.

More generally, if at each placement the distinct midpoint positions of every exterior regular path are eta-separated for a uniform eta>0, and the two parents fit disks of radii R_S,R_T, disjoint disks of radius eta/2 give

    n_b <= k[(1+2R_S/eta)^2+(1+2R_T/eta)^2].

There are at most k tags per position. This bounds Q_rec uniformly when the number of exterior bands is bounded. For a fixed discrete motion tuple an orbit bound is easy, but a uniform eta across a motion family is an extra condition. LONGWORD has no such eta. No discreteness is asserted for the actual dense residuals in R3.

### 4.2 Fixed parents and bounded cyclic translations

Here is a genuine finite positive result in which the separation is deduced from the parents rather than assumed.

Let S,T be fixed noncongruent compact polygon parents. Define the congruence Hausdorff gap

    H0 = inf_(g plane isometry) d_H(gS,T) > 0.

Positivity: if the infimum were zero, take an approximating sequence of isometries. Their orthogonal parts lie in a compact group and their translations are bounded by fixing one point of S and using bounded T. A convergent subsequence gives a limiting isometry g with gS=T, contradiction. For algebraic polygon data, a positive rational h0<=H0 is effectively obtainable by real quantifier elimination: test whether there is an isometry with both Hausdorff containments at rational epsilon>0 (squared distance and quantified polygon membership are first-order real algebraic). Decreasing epsilon to zero must eventually give a false existence statement.

Suppose the actual motions belong to the family

    f_i = g composed with translation(n_i v),
    n_i in Z, |n_i|<=B,

for some common isometry g, nonzero vector v, and fixed positive integer B. One label may be taken zero if the bounded family is prescribed in this gauge. For every point of S, its actual image differs from g(x) by at most B|v|, and every point of T has an actual preimage. Hence

    H0<=B|v|.

In a fixed-level frame all regular midpoint positions lie in one coset of Z v, or its target isometric image; each level has at most 1+floor(D/|v|) such distinct positions in its parent, where D=max(diam S,diam T). With owner tags and both levels,

    n_b <= 2k(1+floor(DB/h0)).                    (CYCLIC-BOUND)

This is uniform over all such actual motion parameters and all Jordan pieces in the finite exterior model. If complete-record coverage holds, Q_rec is at most e times this bound. For convex fixed parents with side counts m,n, B1 gives W<=4(k-1), so e<=(m+n+4(k-1))/2. Consequently the complete-record existence problem in this family reduces to finitely many real-algebraic feasibility tests for algebraic parents. Enumerate bounded record words and endpoint data, or bounded polygonal boundaries with certificates of actual complete coverage, and impose simplicity, exact covers, all actual isometries and the prescribed integer labels. The finite list of integer labels n_i and the continuous variables g,v make the motion-family conditions semialgebraic. The certificates can use the finite endpoint and regular-interval tests of R5 §5.4.

Without full coverage the bound controls the exterior words but does not bound unrecorded residual polygonal replacement complexity; no unrestricted finite decision in that larger class is asserted.

**Two-piece same-linear-part theorem.** For two pieces and noncongruent fixed convex algebraic parents, if the two actual motions have the same linear part, a uniform finite decision is possible with no extra full-coverage hypothesis. Indeed their relative motion is a nonzero translation (otherwise the parents are congruent). Gauge one motion to identity. There is only one possible ordinary switch at each internal seam, so every two congruence steps along a regular path translate its point by v or -v consistently. Thus floor(n_b/2)|v|<=D, and the bound improves to

    n_b<=2 floor(D/h0)+1.

Complete coverage follows independently: there are no strictly internal true multi-sites with just two real owners. The saturated original marks under the single nonzero translation meet the bounded parents in only finitely many points. Away from these marks, any ordinary boundary-point path that kept switching internally would eventually leave the bounded parent, since it translates by v every two steps. Hence it meets exterior regular intervals in both directions and is recorded. The finite closed record union contains a dense subset of each Jordan boundary, so it covers the whole boundary. B1 gives at most four extra refined flats over both caps; the total record count is therefore at most

    floor((m+n+4)/2) [2 floor(D/h0)+1].

This is a terminating finite semialgebraic decision for the specified two-piece motion class, including a nonpolygonal original witness. It is not a result for two unrelated rotation/reflection linear parts, nor for the unrestricted four-piece regular problem. LONGWORD evades this fixed-pair theorem because the parents vary and their congruence gap tends to zero (their corresponding slices differ by at most b).

## 5. Triangle/nonagon: constraints independent of expanded words

Use R2 §4.2, R3 §6.2, R4 §§5–6 and R5 §6.1: the only four-piece residual has three mixed tip groups X,Y,Z, each with one triangle tip and three nonagon tips, flat allocations 0,2,2, W=4. All four flats are long. Two disk complements and one annulus; its pure two-nonagon-tip circuit has order-nine nonidentity rotation. Independent Theorem 2 gives complete record coverage. Normalize nonagon side to 1 and put

    L^2=9 cot(pi/9)/sqrt(3), l=L-1, s=l/2,
    R0=1/(2 sin(pi/9)), D0=2 R0.

The pinned exact enclosures give 2.7784<l<2.77841, 2.92380<D0<2.92382, 1.46190<R0<1.46191. The side-square has the negative real conjugate of B9/R7. ANG-FLOW has angular grid pi/9 (20 degrees), and IRR-CORE applies.

### 5.1 Split-tip core forcing

General lemma in this exact tip inventory: at a physically split triangle tip of a complementary group containing this one triangle tip and at most three nonagon tips, NO incident D edge can be a bridge.

Indeed the owner sector angle is strictly between 0 and 60 degrees, so its beta lies strictly between 120 and 180 degrees. If an incident edge were a bridge, cut it and take the component not containing the triangle tip. Its total divergence is congruent modulo pi to -2 pi v/9, where v in {0,1,2,3} counts its nonagon tips. All branch resources and flat terms are integral multiples of pi, and there is no other triangle tip. Because the bridge points outward from the source tip into the far component, its flow is minus that component's demand. Thus beta modulo pi is one of 0,40,80,120 degrees, impossible for beta strictly between 120 and180. This sign uses the source-to-target orientation; the same statement in the opposite gauge follows by reversing all flow signs.

Consequences:
- No split triangle tip can occur in a disk with that inventory.
- In a unicyclic annulus, every incident edge of a split triangle tip must be on the core, so exactly two real owners meet there. Higher-valence split tips are impossible. Both sectors are irrational by IRR-CORE.
- Every core edge of this particular annulus has at least one adjacent record of length 1: one of its two band-side incidences comes from the pure nonagon circuit, whose two genuine nonagon tips have whole unit flags. This uses the actual two boundary walks of the annular spine.

In type A the split Z has exterior l,l records. In type B1 the split Y has exterior l,s first records (the latter may continue through the added cut along a total reach (L+1)/2). Neither exterior record is unit. Therefore the common inward seam ray at either split tip has its FIRST recorded segment of length exactly 1. Its later continuation or total carrier length is not asserted fixed. This removes every possible split-tip profile with first seam record of length l or s, irrespective of the unknown owner motions or the word lengths.

### 5.2 All long-long turns are fixed

At an intrinsic corner with two adjacent l-records, its D edge cannot lie on the annular core, because both labels are nonunit. Thus its angle is a multiple of 20 degrees.

Let alpha in (0,pi] be the smaller geometric angle between its two rays. The two length-l ray endpoints and their common vertex fit the nonagon circumdisk. The endpoint-distance bound first gives alpha<90 degrees since 2l^2>D0^2. For the resulting acute isosceles triangle the minimal enclosing radius equals its circumradius l/(2 cos(alpha/2)). (The circumcenter lies inside, or use the positive convex combination proof from R4.) The pinned bounds give l>2R0 cos20 degrees. Consequently alpha<40 degrees. As alpha is a positive multiple of20, it is exactly20. The owner sector is 20 or340 degrees; a collinear long-long join is impossible. This gives an exact physical angular alphabet for the longest repeated corner, without bounding its count.

A second simple length-color inequality needed below is

    l^2+1 > D0^2.                                  (L1-NO)

Thus an l ray and a unit ray at the same point cannot form a smaller angle >=90 degrees. This applies also to reflex owner sectors whose complementary smaller angle is >=90. The exact rational enclosures above suffice for the strict inequality.

### 5.3 New complete branch-subclass exclusion in B2

Use R4 §6.1. No triangle tip is split in B2. For a disk group among Y,Z, its triangle tip has pure noncross flags l,s, and its two flats are true simple roots with flags (l,1) and (s,1). Its triangle resource p=2 is exhausted by these roots, no internal triangle branch. Its nonagon resource q=2; R4 already proved it needs an internal nonagon branch. We now exhaust the actual branch possibilities in that group, not the owner words.

**Degree-four internal branch is impossible.** If q=2 is a single degree-four internal branch V, all three nonagon tips are unsplit. The pure triangle 60-degree corner must reach V (R4 CORN), since no other opposite branch/root is present. Each unsplit nonagon 140-degree corner reaches either a triangle simple root as a 140-degree sector or V as a 220-degree sector. Finiteness and distinct terminal sectors follow by following the two regular collars until a first physical stop; same-level ordinary switches complement the angle, and reversal is unique. At most one 220-degree sector fits at V, and at most one 140-degree sector at each triangle root. Consequently exactly two reach the two roots and one V.

The remaining sector at each root is 40 degrees, with length pair (l,1) or (s,1). Its two actual finite record collars give a trace to the next special site. Same-level reflex320 cannot fit the triangle, nor can the opposite 40 sector terminate at an unsplit nonagon 140-degree tip. The sole remaining possible stop is V. Thus the four sectors at V are 60,40,220,40 degrees in cyclic order, up to reversal. The 60 sector is between l and s, the 220 sector between two unit rays; the two 40 sectors separate these disjoint length pairs (R4 COLOR, or direct adjacency of common ray labels).

Take the l ray as angle0 and s ray as angle60, reversing the cyclic orientation if necessary. The unit rays then have directions100 and320. In particular the l ray and one unit ray have angle100, violating L1-NO. Hence there is no such branch. This excludes a whole physical topology previously allowed in B2.

**Remaining one-trivalent-plus-one-split-tip case.** Here V is the one internal trivalent branch and one of the three nonagon tips is a simple split root; the other two are unsplit. The pure triangle corner again reaches V (a simple opposite root cannot receive both pure flags). No 220-degree unit-unit terminal from an unsplit nonagon tip can be at V: at a trivalent branch it would be adjacent to the l,s sector, forbidden by length-color equality. Thus both unsplit nonagon tips reach the two triangle roots as before. The remaining 40-degree sectors are one (l,1) and one (s,1).

At least one of these 40 sectors must next reach the split nonagon tip: otherwise V would have angles 60,40,40. At most one can reach that tip, since its two sectors must sum to140. Exactly one does, leaving angle100 at the split tip. Its other sector continues to V and arrives there as 260 degrees. To justify the last stop: all triangle-root sectors are already occupied by the two traced pairs; by reversal a new distinct trace cannot end there. It cannot reach an unsplit triangle tip or a same-level convex exterior nonagon tip. V is the only remaining stop. Alternatively D_P is a tree with three leaves, one trivalent branch and the three true degree-two roots; there is no additional circuit along which to continue.

Thus V has sectors 60,40,260. The 260 sector, with smaller angle100, cannot have length pair (l,1) by L1-NO. It has pair (s,1); the 40 sector at V has (l,1). The split nonagon tip consequently receives the s-side 40 sector, not the l-side one. At V the three actual rays may be placed as l at direction0, s at60 and the unit at -40, up to an overall motion and reflection.

**Remaining two-trivalent case.** All nonagon tips are unsplit and there are exactly two trivalent branches V,U. V receives the pure triangle 60 sector. As above no unit-unit reflex220 sector can share V, and at most one can occur at U; exactly two short tips must therefore reach the two triangle roots and the third U. The endpoint spine is a tree with four leaves and two trivalent branches, the other special vertices being the two degree-two triangle roots. Each branch has two leaf arms and the chain to the other branch. Thus one remaining root 40 sector arrives at V, the other at U. The third sector at V is260, and the third at U is100 (its other sectors 220,40); this is also the same-placement chain complement identity of ANG-FLOW. The 260 sector must again use (s,1), not (l,1). Therefore the l-side 40 trace reaches V, and the s-side 40 trace reaches U.

This exhausts the q=2 possibilities with a genuine internal branch. At each disk Y/Z of B2 the actual long/half-long tripod is now prescribed: sectors 60,40,260, ray lengths l,s,1, with the unit ray 40 degrees from the long ray on the other side from s. There may be a second trivalent branch or a simple split short tip on the s side. It does not assert a simultaneous embedding of these required tripods, or rule out every such embedding.

If X is the annulus, both Y and Z have this restriction; if Y or Z is annulus, the other disk does. The split A and B1 cases receive the independent core forcing above; we do not silently apply the B2 degree-four argument to their different source root/through-site inventories.

All these exclusions use the original actual record collars, not a hypothetical synchronized replacement. They do not bound the length of a regular chain between the terminal sites. C12 still contains (3,9).

## 6. Square/octagon, connected W=2

The precise residual is B8 §7.5, B9 §3, R5 §6.2: one disk, one annulus of nonidentity rotation, all records cover the original polygons, reflecting exterior and infinite actual relative linear image. With octagon side 1,

    a^2=2(1+sqrt(2)), r=a-1,
    D8=1/sin(pi/8).

R5 gives the fixed record alphabet {1,r,a}. The angular grid here is pi/4 (45 degrees), and a^2 has the negative real conjugate. ANG-FLOW/IRR-CORE now imply:
- Every intrinsic corner off the unique annular endpoint cycle has angle a multiple of45 degrees.
- Every corner on the cycle is irrational-angle; no straight-through sector or other certified rational-angle sector can occur there.
- All those core turns share one parameter x modulo the 45-degree grid, with signs +/-1. The actual tangent-half-angle parameter is algebraic, and its field over K0 contains a as in §3.3.
- For two adjacent length-a records at a noncore corner, their smaller angle is strictly less than90 degrees: two such ray endpoints at an angle >=90 are at distance at least sqrt(2)a, and 2a^2>D8^2. Thus that smaller angle is exactly45 degrees, with owner angle45 or315. This also excludes collinear continuation by the diameter bound.

In particular every macro profile forcing one rational core sector is rejected for all its expanded words. We have not established that the cycle necessarily contains such a sector. The prior long-carrier direction restrictions, actual owner angular rank test and exact finite alphabet remain available, but do not yield a uniform number of core visits. No conclusion is drawn for the other square/octagon W regimes, and no new d(4,8) minimum is claimed.

## 7. Hexagon/octagon: further exact exclusions of the crossed inventory classes

The input here is the three inventory classes retained by R5 §7.3. Write H for the long hexagon, O for the short octagon; normalize O side to1. Let L be H side, so

    1<L<2, L^2=4(1+sqrt(2))/(3sqrt(3)).
    R_O/L = sqrt(3sqrt(6)/8) <1.

The actual scale square has a negative real conjugate (sqrt(2)->-sqrt(2), fixing sqrt(3), in the reference field, extending to the aligned real cyclotomic field). All surviving cases are crossed, N connected. In all three classes exactly one complement has chi=0 and the others are disks. B9 §5(a), expressly extended in §9 without a parity assumption, excludes a Möbius complement in this connected unique-rank-one negative-conjugate situation. The exceptional complement is an annulus.

We use B7 §1's HPAIR, HSTAR, SCV, TFL and diameter-root facts, R2 ETB, and the fixed R5 no-cross exclusions. When both H pure three-tip groups with w=0 are disks, all six H tips are unsplit (local H resource zero). If exactly two full H sides contain flats, the actual true roots must occupy both and those sides are opposite by the diameter argument of B7 §1.3. In particular an arc containing four consecutive H tips cannot be owned by one piece: its endpoints include opposite tips, distance 2L>2R_O. These statements concern physical roots; they are valid necessary constraints even if some refined flats are only added cuts.

### 7.1 Two-flat tip-free annuli: original polygonality

The W=4 class with g0=3,h=1 and the W=6 class with g0=4,h=1 each have one tip-free chi-zero component A with exactly two refined flats. By the previous paragraph it is an annulus. Each of its two boundary circuits contains at least one refined exterior vertex, hence each is a singleton flat. There is no crossing flag there: a mixed circuit would require vertices on both caps. Each singleton forces its two neighboring intervals to pair to each other with the common flat fixed and the directed order reversed. Its boundary rotation is a half-turn, nonidentity. Therefore independent Theorem 2 gives full original record coverage for EVERY surviving solution in either of these classes, not just LOW-POLY replacement. In particular ANG-FLOW with d_ang=12 (15 degrees) applies. Every core angle is irrational, all bridges quantized.

This does not use the invalid inference that half-turn cores are forbidden for octagons; the order-divisibility hypothesis of B9 LOW2-HT fails here.

### 7.2 W=4, four pure tip groups, extra flats in an O group

Let the two H groups H1,H2 each have three tips and w=0, and the O groups O1,O2 each have four tips and w=3,1 respectively. There are three disks and one annulus. There is no tip-free component. This is one of the two placements of the extra two tip flats in R5's second class. If the extra two flats are instead in an H group, this subsection makes no complete exclusion.

Let x be the number of O1's flats on H, and y in {0,1} the number of O2's flats on H. All H tips have no opposite-cap vertices in their groups, hence all crosses lie strictly between two H flats on a full H side. A crossing interval endpoint cannot be a H tip by ETB. The single H flat of O2, if y=1, either has both flags crossing (its mixed circuit has just one H vertex), or has no crossing flags and is a singleton circuit. In the latter case O2 must be the annulus, since it also contains four O tips. A singleton cannot lie next to a H tip and an O1 flat: its adjacent intervals self-pair, so their other endpoints must be in the same actual circuit.

First reduce all allocations, allowing the annulus in any group.

1. If y=1 and O2's two flags cross, its two neighbors on that full H side must be O1 flats. Thus x>=2. For x=3 all flats are long, so both crossing lengths are 1, exceeding L in sum. For x=2 the three H flats are on one side in order O1,O2,O1; there are exactly two crossings and W_H=3. This violates C congruent W_H modulo2 (m=6 even).
2. If y=1 and O2 has no cross flags, only O1 flats can cross, hence x>=2. For x=3 all short crossings have length1 and at most one crossing can occur (three O1 flats and L<2); W_H=4 contradicts odd C. For x=2 there is one crossing between the two O1 flats, and a singleton O2 flat. The singleton cannot interrupt the cross, or occur before/after the pair on that side (its neighbors would be one H tip and one O1 flat). It lies on a separate side. As O2 is the annulus both H groups are disks; the two split sides are opposite. The singleton's half intervals self-pair, and the two outer proper intervals on the crossed side must pair to one another. Each split side has its two tips in the same actual H disk circuit. HPAIR contradicts.
3. If y=0, again x>=2. For x=2 there is exactly one cross, W_H=2, wrong parity. For x=3 the sole cross has length1 (the only short flat is O2's, whose group has no H vertex). There is at most one unit cross on any H side and only three eligible H flats. Whole-long-side parity makes the number of split H sides even, hence exactly two, one with the inner cross between two flats and the other with the remaining singleton refined flat of O1. The four proper noncross H intervals are two on each side, summing to L-1 and L respectively. If one pairs across sides then both do, forcing equality of sums. Thus on each side the two proper noncross intervals pair within that side, and its tips belong to the same actual endpoint circuit (which cannot contain O1 flats). If both H groups are disks, the sides must be opposite and HPAIR excludes.

This completes the exclusion of ALL extra-O W=4 profiles with both H groups disks. It also reduces the only potential exception to the following fixed allocation:

    one H group an annulus with 3 H tips, w=0;
    other H group a disk with 3 H tips, w=0;
    O1 disk: 4 O tips and all 3 of its flats on H;
    O2 disk: 4 O tips and its only flat on O;
    C=1, W_H=3, two split H sides, each has its tips in one circuit.

This follows from the preceding cases, not an enumeration of return pairings. In this allocation the crossed H side has outer residuals (L-1)/2 each, the singly split H side has halves L/2, and the only O flat splits its side into two intervals of length1/2 (they are the only proper O intervals, both noncrossing). All other sides whole. Thus the scalar lengths are fixed.

### 7.3 New two-branch angle-flow obstruction for the H annulus

Denote the two-tip boundary circuit of the H annulus by A,C (individual physical H tips), and its singleton tip by B. This notation is local, unrelated to the owners or to the tip-free component in §7.1. The three vertices lie in two circuits of sizes2,1. Their boundary rotations have order3 by CIRANGLE (angles 240 and120 degrees), so independent Theorem 2 gives full original record coverage of this profile.

A two-vertex circuit cannot contain adjacent refined exterior vertices: their connecting interval would need a distinct interval with the same two endpoints, by the two links between those vertices, which a simple cap cycle does not have. Thus A,C may be adjacent H tips only if their full side is split. A singleton B whose incident full sides are unsplit forces those two whole intervals to pair with each other and hence its two neighbors lie in the same actual circuit.

Both split H sides in §7.2 have tips in the same actual circuit. They cannot both be in the annulus because its only circuit with two distinct tips is A,C and there is only one full side between them. There are two possible distributions: both split sides in the H disk, or one in each group.

Assume first both split sides in the H disk. They must be the two same-group sides of its three contiguous tips (three vertices with two connecting full sides). Hence the annular three tips are also contiguous; because A,C cannot be adjacent on a whole side, B is the middle tip. The exterior cycle has form A,B,C,H_d,H_e,H_f (up to order reversal). The annulus has H resource p=1 and O resource q=2 by ANGLE/EULER. The disk H tips are unsplit. There are no refined flats on the annular three-tip arc or the two adjacent full sides connecting it to the H disk. Without a split tip in the annulus a single owner would hold a long arc with at least four consecutive H tips. Splitting only A or C still leaves an arc containing four consecutive tips (including that split endpoint). Thus B is the sole split tip, simple, exhausting p=1; there is no H internal branch in the annulus. A,C are unsplit and each has TWO full length-L flags.

We use the following elementary ray lemma. If points p and p+L u_j, with |u_j|=1, lie in a disk of radius R<L centered at c, then all the directions u_j belong to an open semicircle. In fact

    2L u_j dot (c-p) >= L^2+|p-c|^2-R^2 >0.

Thus all have strictly positive scalar product with c-p, and c!=p. In particular three such rays at a trivalent branch require one sector strictly greater than180 degrees. Two disjoint convex sectors of 120 degrees each, each bounded by length-L rays, cannot occur at the same site: their two smaller angular arcs would both lie in that open semicircle, with disjoint interiors, and have total measure240 degrees.

Trace A,C with their two whole length-L collars to their first physical stops, as in HSTAR. A same-level reflex240 sector cannot fit any convex H exterior site, and no H internal branch in this group exists. The group has no O exterior vertices. Both traces therefore reach O internal branches in their distinct 120-degree sectors, with both rays of length L. By the ray lemma they cannot reach the same branch. Since q=2, there are exactly two distinct trivalent O branches V1,V2 and no other resource sites in this complement.

Now use the actual annular endpoint spine. Its only leaves are the unsplit H tips A,C; B has degree2, and V1,V2 degree3. The leaf arms from A,C end at distinct branches as just proved. Therefore both branches lie on the unique cycle, each with one attached leaf arm. B also lies on that cycle: otherwise a tree attached on its singleton-boundary side would contain B, which has degree2, and would have a leaf beyond B. All leaves are A,C and belong to the OTHER boundary circuit, whereas the bridge edges of an attached tree are traversed twice on the same boundary side. This is impossible. More generally this argument proves that a singleton exterior vertex of degree>=2 with no other exterior vertex on its boundary must lie on the annular spine core in full coverage (all ordinary interior vertices degree2 and all internal physical branches degree>=3).

The singleton B circuit uses only the band pairing its two incident whole H sides, of length L. Every core edge has one record adjacency from this circuit, so at each core branch V1,V2 the third ray between the two core sectors, on the singleton side, is also of length L. The other two rays are those of its attached 120-degree leaf sector and have length L. This assertion follows from the actual local cyclic order of the endpoint spine: the leaf is on the other circuit's side, the singleton walk traverses the two cycle edges consecutively across the remaining seam ray. It is a length statement about real branch arms, not about abstract core words.

Let B's two sector angles be alpha and 120-alpha in degrees, 0<alpha<120. In cyclic order B,V1,V2, the three macro chains have endpoint placement pattern H--O, O--O, O--H, with no other special site on them. Angle-flow transports the first and last angles unchanged and the middle pair as complements. Hence the three sectors at the two branches are respectively

    V1: 120, alpha, 240-alpha;
    V2: 120, 120+alpha, 120-alpha.

If alpha<=60 then no sector at V2 exceeds180; if alpha>=60 then no sector at V1 exceeds180. In either case the ray lemma contradicts the three actual length-L arms in a disk of radius R_O<L. The equality alpha=60 is also excluded (opposite rays of length L cannot both fit). This proves a new complete exclusion of the both-split-sides-in-H-disk subclass.

The argument is a general two-branch annular obstruction: a split exterior singleton with angle120, one opposite-level attached 120 sector at each of two trivalent core vertices, and all three rays of length L at those vertices cannot be realized in an opposite disk of radius less than L. The proof is uniform in the lengths and owner labels of the intervening regular words.

**Remaining one-split-side-each case.** A,C are adjacent across the annulus's split side. B's two incident sides are whole; they self-pair at singleton B, so its two neighbors lie in the same actual circuit. They cannot both be A,C (these are already adjacent on the other side), hence both belong to the H disk. Its three tips include one same-group split side. Writing A for the two-tip circuit label, B for singleton, C for the three-tip disk label, the cyclic H tip order is necessarily

    A A C B C C

up to rotation and reversal; the split full sides are the AA and CC sides, with the prescribed inner-unit or singly split lengths in either allocation. This follows by distributing the three C vertices with B flanked by C and A,A adjacent. The arc between those split sides containing four consecutive tips must be broken by the sole possible split annular tip. Splitting one of the A tips still leaves an arc with four tip points; hence B is split, simple. Its two core sectors are irrational by IRR-CORE, and it lies on the core by the singleton argument above.

This last inventory is not excluded here. The two A tips have one proper residual flag and one full flag, so the two-branch all-long-ray argument cannot simply be reused. We do not replace the shorter branch arms by L.

### 7.4 W=6, tip-free two-flat annulus, extra flats in an O group

Here all four tip groups H1,H2,O1,O2 are disks, w=0,0,3,1, and A is the sole tip-free two-flat annulus (two noncrossing singleton flats, §7.1). The H tips are unsplit. Again let x be O1 long-flat count, y O2 long-flat count, and a_H in {0,1,2} the number of A's long flats. All crosses lie between O-group long flats, not H tips or A flats. O2, if y=1, must have both incident flags crossing (it is a disk).

If y=1, the two neighbors of O2's flat on its H side are O1 flats, so x>=2. If x=3, no short flat in O1/O2 can receive a proper crossing and A is noncrossing; both crossing lengths are1, impossible as L<2. If x=2, the three exceptional long flats are on one side with exactly two crosses. Parity W_H=3+a_H even gives a_H=1. The long singleton A flat cannot interrupt the cross cluster or sit at an outer end of that cluster (it would have unlike neighboring circuit types). Thus it is on a different side, opposite by unsplit-tip geometry. It self-pairs its halves; the only remaining proper H noncross intervals are the two outer intervals of the crossed side, which must pair. HPAIR excludes.

If y=0, then x>=2 and only O1 flats can cross. For x=2 there is one cross; parity forces a_H=1. The same separate singleton-side argument and HPAIR exclude. For x=3 there is one unit cross between two O1 flats: the only short flats (in O2 and possibly A) cannot cross. Parity gives a_H=0 or2. If a_H=0, as in §7.2 the two split sides have residual sums L-1 and L, so each pair self-matches on its own side, and HPAIR excludes.

It remains x=3,y=0,a_H=2. Both A singleton flats are long, in distinct circuits. They cannot be adjacent refined vertices: the shared interval would need a distinct partner with exactly the same endpoints (each singleton is fixed), impossible. At an A flat the adjacent intervals self-pair. Its two neighboring vertices therefore either are both H tips of the same circuit (A is the sole flat on that side), or both O1 flats. It cannot have one tip and one O1 flat. If an A flat is between two O1 flats, all three O1 flats must lie on that same side to allow an adjacent O1--O1 crossing pair. There cannot be two internal A flats: with three O1 flats the alternating order O1,A,O1,A,O1 has no adjacent O1 cross. Hence the other A flat is the sole flat on a separate side. The side count is two, and after taking the two self-pairs at A, the remaining proper noncross intervals are the outer two on the crossed side; they pair to each other. HPAIR excludes.

Thus both A flats must be sole flats of distinct H sides. The O1 flats must lie on two additional sides: if all three on one, the split-side count would be three, odd. Since a cross joins two O1 flats, their allocation on the two sides is 2+1. The four remaining proper O1-side noncross intervals have respective sums L-1 and L, hence pair within their own sides, as before. The two A sides self-pair. Each of these four split sides therefore has its endpoints in a single H disk group. Among six tips partitioned into two triples there are at most four same-group full sides, with equality only for two contiguous triples. Thus the H tip partition is forced to be two contiguous triples, and the four split sides are exactly their four same-group sides.

We have reduced the entire W=6 extra-O family to this one inventory:

    four split H sides, two per contiguous H triple;
    two of them have sole A singleton flats, halves L/2;
    one has two O1 flats with inner unit cross and outer (L-1)/2;
    one has sole O1 flat, halves L/2;
    O2 has the sole short flat, split lengths 1/2;
    A has its two H singleton half-turn circuits.

The placement of the four side types among the four same-group sides is not fixed. In particular the two A flats cannot both be true H roots because p(A)=1; at least one is an added cut and its through state must be accounted for. This condition is retained, not used to infer a further contradiction. Full original polygonality holds by §7.1. No further complete exclusion of this inventory is claimed.

### 7.5 Current hexagon/octagon ledger

Combine the pinned R5 exclusions with §§7.1–7.4. W=0,2 stay closed. Every surviving profile is crossed and has one annulus plus disks.

- W=4, g0=3,h=1, mixed H3/O4 disk, H3 disk, O4 disk, two-flat A: originally polygonal by §7.1. No full exclusion of this inventory.
- W=4, g0=4,h=0, four pure half-tip groups: if the extra two flats are in an H group, prior residuals remain. If extra in O, the sole reduced inventory is §7.3's one split side in each H group with H annulus and prescribed tip order.
- W=6, g0=4,h=1, four pure half-tip disks, two-flat A: originally polygonal. If extra flats are in H, prior crossed residuals remain. If extra in O, only §7.4's four-split-side inventory remains.

These are necessary residual families, not asserted realizable. In particular (6,8) is NOT removed from C12; no numerical lower-bound change follows. The four-piece Jordan/polygon threshold equivalence proved by R5 still holds, and the original-polygonality conclusion is stronger in the specified subclasses. No large matching enumeration was used.

## 8. Exact checks and research boundaries

The new numerical inequalities require only the rational enclosures already established in Theory R4/R5. The following small script was run with exact Fraction arithmetic. It verifies the new strict containment comparisons, the noncongruence calculation and several sample sizes of the counterexample slice/word formulas. The general N proof is the algebraic identities in §2, not induction from the samples.

```python
from fractions import Fraction as F

l=F('2.7784'); D=F('2.92382'); R=F('1.46191')
assert l*l+1>D*D
assert 2*l*l>D*D
assert l>2*R*F('.941')  # cos20 < .941, pinned R4
a=F('2.19736'); Do=F('2.61313')
assert 2*a*a>Do*Do

for N in [2,3,7,31,100]:
    d=F(1,N); b=d/2; a=b; h2=1-b*b
    assert h2>0 and b*b*9<h2
    assert h2+b*b==1
    for t in [F(0),F(1,9),F(1,2),F(7,9),F(1)]:
        p=-b*t; q=-b+b*t; u=d*t
        A=[(p+j*d,p+j*d+u) for j in range(N)]
        B=[(p+j*d+u,p+(j+1)*d) for j in range(N)]
        assert A[0][0]==p and B[-1][1]==p+1
        for j in range(N):
            assert A[j][1]==B[j][0]
            if j+1<N: assert B[j][1]==A[j+1][0]
            assert B[j][0]-b==q+j*d
            assert B[j][1]-b==A[j][0]+a
            assert A[j][1]+a==q+(j+1)*d
        if 0<t<1:
            Pleft=[p+j*d for j in range(N+1)]
            Qmid=[p+j*d+a for j in range(N)]
            for j in range(N):
                assert Pleft[j]+a==Qmid[j]
                assert Qmid[j]+b==Pleft[j+1]
            Qleft=[q+j*d for j in range(N+1)]
            Pmid=[p+j*d+u for j in range(N)]
            for j in range(N):
                assert Qleft[j]+b==Pmid[j]
                assert Pmid[j]+a==Qleft[j+1]
    assert (F(1,6)+b)**2-(F(1,6)-b)**2==d/3
    print(N, 2*N, 2*N, 4*N+4)
```

Outputs for N=2,3,7,31,100 were respectively total record counts 12,16,32,128,404. The angle and combinatorial exclusions are analytic paper proofs. No real quantifier-elimination run for a priority residual, no numerical search claimed as a nonexistence proof, no Lean run, no independent referee review. A small exploratory random placement of two long/half-long tripods in a disk did find disjoint examples; therefore we do not claim a universal two-tripod packing obstruction from their individual shapes.

## 9. Classification and continuation

The candidate set remains

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

Dudeney (3,4) is the inherited exact minimum4. The other eleven remain unresolved. The prior PD10 exclusion and all earlier numerical lower bounds are unchanged.

| Priority | Current range | New precise result |
|---|---|---|
| (3,9) | [4,8] | split tip on core, first seam record unit; l-l turns exactly20/340; degree-four B2 disk branch excluded; forced long/half-long terminal tripod |
| (4,8) | [4,5] | connected W=2: core irrational, bridge 45-degree grid, a-a noncore 45/315; one algebraic tangent-half-angle field |
| (6,8) | [4,7] | two-flat annuli originally polygonal; extra-O W4 and W6 families reduced to the stated inventories; new annular two-branch exclusion |
| other eight unresolved | unchanged | ANG-FLOW and repetition tests under their explicit hypotheses |

The question of finiteization has now split into two genuinely different directions. A bound using only the R5 macro count, length alphabet, min record length and low complement topology cannot be a theorem for general convex parents, even with all disk complements and even for a smallest fixed-motion witness. LONGWORD proves this, not just lack of a proof. For fixed regular parents ANG-FLOW adds a resource absent in that varying-angle family: an exact rational angle grid on all bridge chains and bounded-dimensional cycle flow. In the main unique-annulus residuals the irrational-turn degree of freedom is exactly one, and a rational core sector is impossible. This is a concrete route to infinite-word profile exclusions, as the two-branch proof demonstrates.

What remains missing is a uniform bound on the expanded word lengths in these fixed regular profiles, or a physically valid shortening allowing motion changes, or a proof rejecting all feasible angular/affine systems directly. The finite algebraic decision theorem here applies to the explicitly bounded cyclic-translation family and the two-piece same-linear-part case; it does not apply to the dense actual groups of the main (3,9)/(4,8) residuals. In particular the bounded number of x parameters does not bound the coefficients obtained by summing turns along an arbitrarily long owner boundary. No shortening of a free word is presumed to preserve Jordan simplicity, congruence or the two exact covers.

Only ROUND-06.md is added on the existing theory branch. The independent classification, other theory rounds, bounds, construction, equivalence, formalization, main and Context remain read-only.
