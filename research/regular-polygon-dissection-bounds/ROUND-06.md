# Round 06 — Exact octagon upper witness, local four-corner obstruction, and the four-piece candidate set

Independent paper research, 2026-12-11 JST.

## 0. Results and their status

Let d(m,n) be the minimum number of closed Jordan disks in an exact dissection between equal-area regular m- and n-gons, with pairwise disjoint ambient interiors and arbitrary Euclidean isometries, including reflections. The lower-bound statements below allow positive-area boundaries and arbitrary nonrectifiable Jordan seams. No general Jordan-to-polygonal equivalence or full synchronization of internal boundary orbits is assumed.

Fixed inputs (all fetched at the specified commits and blob IDs checked):

| Round | Commit | Blob |
|---|---|---|
| [R1](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md) | 8df2ee86f87b8aafe61d18b28c48362abf310c8b | 85bd240ee4f5c56719d464688692c0a9168596c6 |
| [R2](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md) | 0b7627efe171387d3a88182441cff7c454a94933 | e494b9d539bfc89f2e5d83683f76b3b58d9ff57c |
| [R3](https://github.com/tara-sooo/math/blob/8a3a60a6c0c1405c766506129361263c27db3162/research/regular-polygon-dissection-bounds/ROUND-03.md) | 8a3a60a6c0c1405c766506129361263c27db3162 | 4ee2b15abeb2a25de31255226a52bb9b4d8a274e |
| [R4](https://github.com/tara-sooo/math/blob/5312e2a3ae663ba4b4cc9fc53d54bd478cddf301/research/regular-polygon-dissection-bounds/ROUND-04.md) | 5312e2a3ae663ba4b4cc9fc53d54bd478cddf301 | 88b27672fa2746388534cbbc02e3a4050c40e4ad |
| [R5](https://github.com/tara-sooo/math/blob/c52c534d68cf80b8758e04b5265b6fb65fa8d6fb/research/regular-polygon-dissection-bounds/ROUND-05.md) | c52c534d68cf80b8758e04b5265b6fb65fa8d6fb | 090c1da98f97c8e036aa9cbc7ccbf5fda65ef8a1 |

Also use the intrinsic isotropic-curve lemma in [direct Dudeney R3 §3](https://github.com/tara-sooo/math/blob/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening/ROUND-03.md), as inherited and used in R5. R5's CLASS3, including its earlier Dudeney dependencies, is a fixed paper input, not independently reproved in this round.

**Main new mathematical results:**

1. An exact coordinate reconstruction and complete verification of the classical five-piece square/octagon construction. In particular d(4,8)<=5 now has an explicit algebraic witness within this research manuscript, independent of trusting the catalogue drawing. The five polygons and all their motions are given in §1, with exact coverage and interior-disjointness proofs. This is a rigorous reconstruction of an existing construction, not a novelty or priority claim. A restricted construction obstruction shows that one cannot absorb the central square into those four outer pieces, even by arbitrary curved subdivision, while retaining the four complete outer-piece matches.

2. With the inherited angle/Euler/return-band interface, **ten new four-piece exclusions** are proved:

       d(m,n)>=5 for
       (3,12), (5,7), (5,8), (5,9), (6,9),
       (6,12), (7,8), (7,14), (8,10), (8,16).         (EX10)

   These are exclusions of actual Jordan dissections, not just side graphs. The proofs use small partitions of the integer angle units, exceptional-flat counting, the actual cross endpoint circuit, and the disk-only DFA. There is no large matching enumeration. In particular A110000 at n=12 improves from lower 4 to lower 5, and a further pair (6,12) enters the one-unit-gap range [5,6].

3. Combining CG0, CG, GEN, GEN+, SQUARE/SQ+, TRI/TRI4/TRI+, DIAM, and CLASS3 leaves exactly 27 pairs under those displayed numerical filters. EX10 removes ten. Consequently the following is an explicit necessary candidate set for D4:

       D4 subset C17,
       C17 = { (3,n): 4<=n<=10 }
           union { (4,n): n=5,6,7,8,10 }
           union { (5,6),(5,10),(6,7),(6,8),(6,10) }. (C17)

   This is a candidate superset, not an assertion that any of the sixteen unresolved pairs has a four-piece construction. Of these candidates only the inherited Dudeney pair (3,4) is currently certified at minimum four in the fixed research. The proof of finiteness and exact integer calculation are in §2. Each candidate is compared with the inspected public construction catalogue.

4. **New concrete square/octagon terminal exclusions.** At k=4 and W=2, a disconnected exterior system with both flats on the square is impossible. The proof covers both a pure square tip disk with two unsplit right angles and one added flat (the R5 T obstruction) and the new four-unsplit-right-angle disk with no flat (a forced cross or two T's). A connected W=2 system must have exactly two unit cross returns on two distinct square sides, with the residuals paired to each other and the other two square sides paired. In this connected case, if all exterior returns preserve orientation and the complex exterior area quotient has dimension at most two, it is impossible by a small-support Hermitian norm argument. This is an actual exclusion of those subclasses, not a universal four-piece exclusion.

**The primary goal of a new exact nontrivial minimum beyond Dudeney is NOT completed.** No exact four-piece witness for any new distinct pair was obtained; no complete four-piece impossibility proof for any of the four requested unit-gap questions was obtained. In particular d(3,6), d(4,6), d(4,8) remain in [4,5], d(4,12) in [5,6]. The square/octagon upper endpoint is now independently proved here by exact coordinates. The new lower-bound results are paper deductions relative to the fixed inputs; no independent referee audit or Lean verification has been run. The scope of each remaining class is explicitly stated.

The branch head was the exact R5 commit before writing. This round adds only ROUND-06.md. Other branches, older rounds and Context are not modified.

## 1. Exact five-piece square/octagon construction

### 1.1 Public source and mathematical reconstruction

Theobald's [Octagon Dissections](https://www.gavin-theobald.uk/HTML/Octagon.html), section Square — Octagon, and [Completed Tessellations](https://www.gavin-theobald.uk/HTML/CompletedTessellations.html) give a five-piece dissection attributed to the circa-1300 Persian manuscript Interlocks of Similar or Complementary Figures. The [enlarged construction drawing](https://www.gavin-theobald.uk/HTML/LargeImages/4-8.pdf), p.1, and [overlay drawing](https://www.gavin-theobald.uk/HTML/LargeOverlays/4-8.pdf), p.1, were retrieved and visually inspected on 2026-12-11. They exhibit a central unit square and four congruent pentagons. The following coordinates reconstruct this arrangement exactly. No measurement from the PDF is used as a premise.

Normalize the octagon side to 1. Set

    a = sqrt(2(1+sqrt(2))),   b=1+sqrt(2),   s=(a-1)/2.
    2<a<3,  a^2+1=b^2.

Let R denote the counterclockwise quarter-turn R(x,y)=(-y,x). Let

    S=[-a/2,a/2]^2,
    C=(-a/2,a/2),   T=(1/2,a/2),   L=R T=(-a/2,1/2),
    v=(1,a)/b,
    q=v/sqrt(2),   q'=R q.

The vector v is unit, and q has norm 1/sqrt(2). Define a rotation U by U(1,1)/sqrt(2)=v. Its entries are algebraic, e.g. the first column is

    u=U(1,0)=( (1+a)/(sqrt(2)b), (a-1)/(sqrt(2)b) ).

Let Q be the square with cyclic vertices q,q',-q,-q'. It has side 1 and is exactly U[-1/2,1/2]^2. Q lies strictly inside S since its radius is 1/sqrt(2)<a/2. Define the closed pentagon

    P = polygon(C,T,q,q',L)                          (P)

with the listed cyclic order; it is the closed filled polygon, not just its boundary. Its five edges have lengths

    1+s, 1/2, 1, 1/2, s

in that order. In fact T=(b/2)v, so T-q=(b/2-1/sqrt(2))v=v/2; the corresponding left connector L-q' is its quarter-turn. The four radial rays through T,L,-T,-L divide S into four quarter-angle sectors. In the sector from T to L, the part outside Q is exactly P: the inner boundary is q q', the radial portions are Tq and q'L, and the exterior square boundary arc is T C L. Equivalently P is the intersection of the corresponding closed wedge, S, and the exterior supporting half-plane of the edge qq'. It is convex, has nonempty interior, and all five stated edges are nondegenerate. The same holds for R^kP.

Thus the five closed Jordan polygons

    Q, P, RP, R^2P, R^3P

cover S exactly and have pairwise disjoint interiors (the sectors meet along rays, and the pieces meet Q along its sides).

### 1.2 Target configuration and motions

Let

    Q0=[-1/2,1/2]^2,
    t=(1/2-a/2, 1/2+a/2),
    J(z)=-z+t.

The central square motion is U^-1. The motion on R^kP is

    J_k=R^k J R^(-k),       k=0,1,2,3.

It maps that piece onto R^kP*, where P*=J(P). All these motions are Euclidean isometries (indeed no reflection is required). We show that the target is a regular unit octagon, not just an approximately regular polygon.

The images of the three exterior square points are

    A=J(T)=(-a/2,1/2),
    D=J(C)=(1/2,1/2),
    B=J(L)=(1/2,a/2).

Write E=J(q), F=J(q'). Thus P* has a boundary arc

    A -- E -- F -- B

with consecutive vector steps

    E-A=v/2,
    F-E=q-q'=u,
    B-F=-Rv/2.

Their lengths are 1/2,1,1/2 and their directions are respectively the angle of u plus pi/4, the angle of u, and the angle of u minus pi/4. Thus the successive turns are -pi/4. Also B=R^(-1)A; concatenate this arc with its clockwise quarter-turn, then with the next two clockwise quarter-turns. At each junction the last half-unit edge and the first half-unit edge of the next arc have identical direction, so they form one straight unit edge. The concatenation has eight unit edges and turns -pi/4 at each of its eight true vertices. It is a regular octagon O: explicitly the successive edge vectors are one unit vector rotated by successive multiples of -pi/4; their partial sums are, up to a Euclidean similarity of scale 1, the vertices of the standard regular unit octagon. This verifies convexity and simplicity as well. It is centered at the origin by quarter-turn invariance. Its area is 2(1+sqrt(2))=a^2.

For completeness, the pieces lie inside O and have disjoint interiors. P* lies in the closed region {x<=1/2,y>=1/2}: the images under J of all vertices of P have these inequalities because P is in S. The four quarter-rotates of this region and Q0 have disjoint interiors. The three outer-arc edges of P* lie in O by the preceding exact edge construction, and D=(1/2,1/2) is in its interior: O has apothem b/2>1/sqrt(2), while D has norm 1/sqrt(2). All five vertices of P* are therefore in O, and P* is convex. The same holds for its quarter-rotates and for Q0. Their areas sum to the area a^2 of S, because the motions preserve area, and their interiors are disjoint. The resulting finite closed union must equal O: a missing point of O would have an open neighborhood disjoint from the union, with positive area intersection with O. This contradicts area equality.

We have proved the exact five-piece witness

    d(4,8)<=5.                                      (UP8)

All pieces are convex polygons and hence closed Jordan disks. Both exact covers, all congruences, and interior disjointness were proved, not inferred from numeric overlays. A floating-point polygon-union check of the same coordinates was also performed as an exploratory consistency test; the proof above is the certificate.

### 1.3 Why the simplest four-piece modification fails

One might attempt to leave the four outer pentagons intact, cut the central square into four arbitrary subregions, and append each to one outer pentagon so that the same four motions cover Q0 in the target.

This is impossible, even if the outer pentagons may be permuted among their four target locations. The pentagon P has no nonidentity Euclidean self-isometry: its adjacent edges of distinct unique lengths 1+s and s (where 1/2<s<1) must each be preserved by such an isometry; their common endpoint and their other two endpoints are fixed. Those three noncollinear points force identity. Thus every isometry taking the whole R^iP onto the whole R^jP* is uniquely R^j J R^(-i).

The preimage of Q0 under that isometry has center R^i t, independent of j, and circumradius 1/sqrt(2). The central Q has center 0 and the same circumradius. But

    |t|^2=(1+a^2)/2=b^2/2,  |t|=b/sqrt(2)>sqrt(2).

The two circumdisks are strictly disjoint, so no point of Q can map into Q0 under any of these allowed intact-pentagon motions. Any additional region annexed from Q would have to map into Q0, because the four fixed target pentagons already cover its complement. This is impossible even without regularity assumptions on the annexed regions. Thus the central square cannot be removed by simply subdividing and distributing it while preserving these outer-piece matches. This obstruction says nothing about a deformation that changes the pentagons or a completely different four-piece construction.

The exact construction and this restricted negative result are the extent of the new constructive achievement. We do not infer d(4,8)=5 from them.

## 2. Finite candidate calculation for four pieces

Throughout this section assume m<n and k=4, use the fixed paper lower bound CLASS3, and put

    E=gcd(m,2)+gcd(n,2),
    g=gcd(m,n),  G=max(g,E),
    A=m+n-2G,
    W=B+K_cut (refined flats, not all physical roots).

R1 GLOBAL and R3 CG0 give the necessary conditions

    m+n+W=12+2 sum chi(P),   0<=W<=12-m-n+2G,
    2(m+n)-3G-E<=24.                                (F)

The parity of W is the parity of m+n. These relations hold in the full Jordan model by the fixed R1 interface.

### 2.1 Finiteness without an assumed search cutoff

If G=E<=4, (F) implies m+n<=12+2E<=20, hence n<=17. If g>E, write m=g h,n=g j with positive coprime h<j. Then

    g(2(h+j)-3)<=24+E<=28.

Since h+j>=3, g<=9. Also 2(h+j)-3>=2j-1, so 2n<=28+g<=37. Hence n<=18. Thus the finite integer range 3<=m<n<=18 is a proved consequence of CG0, not a search horizon chosen by trial.

### 2.2 Exact formula-only filter

Apply the stated GEN/GEN+, SQUARE/SQ+, TRI/TRI4/TRI+, CG0 and CG inequalities. Here is a short reproducible integer calculation, with the two CG comparisons justified below. It enumerates only integer polygon counts, not any matching, geometry or group representation.

    from math import gcd
    C = []
    for m in range(3,19):
        for n in range(m+1,19):
            E = gcd(m,2)+gcd(n,2)
            G = max(gcd(m,n),E)
            A = m+n-2*G
            if 2*(m+n)-3*G-E > 24: continue  # CG0
            if A > 12: continue             # GEN
            if A%4 in (0,3) and A>8: continue # GEN+
            if m==3:
                if n+6-2*G>12: continue     # TRI
                if ((n%4 in (0,1) and n%3!=0)
                    or n%4==3) and n>8: continue # TRI4/TRI+
            if m==4:
                if n%4==2:
                    if n>12: continue       # SQUARE
                elif n>8: continue          # SQ+
            if (m,n) in [(5,15),(9,18)]: continue # CG, below
            C.append((m,n))

The CG0 candidates with G>E are exactly (3,9),(5,10),(5,15),(6,12),(7,14),(8,16),(9,18), as can also be checked from the preceding factorization. In five of these, A+(G-E)<=12, so CG cannot remove them. For (5,15), the equal-area length ratio L is strictly greater than 3: in general A_n/A_m>(n/m)^2 for n>m, where A_p=(p/4)cot(pi/p), since x cot x strictly decreases for 0<x<pi/2. Thus lambda=1+1/(ceil L-1)<=4/3 and A+(G-E)/lambda>=10+3*3/4>12. For (9,18), L^2=2(1+sec(pi/9)) lies strictly between 4 and9, hence lambda=3/2 and A+(G-E)/lambda=9+6*(2/3)=13>12. These justify the two removals and do not use a rounded side ratio.

**DIAM does not further shrink these 27 formula candidates.** To verify this without trusting floating-point chord comparisons, use the following lower estimates on the parameter a_p of R1 DIAM. At unit area every regular q-gon has diameter at least 2/sqrt(pi). Indeed for even q this follows by comparison to its circumdisk. For odd q put x=pi/q; its diameter is 2rho_q cos(x/2), and area is q rho_q^2 sin(2x)/2. The inequality sin(2x)<=2x cos^2(x/2) follows from sin x<=x and cos x<=cos^2(x/2), giving the claimed diameter bound.

For p>=4 a unit-area side is at most 1, so a_p>=2. For p>=6 the squared second-neighbor chord is 8 sin(2pi/p)/p<=2sqrt(3)/3<4/pi, so a_p>=3. For p>=10 the third-neighbor chord also has squared length <=4/pi: write x=pi/p; it suffices that 2x sin^2(3x)<=sin(2x), which follows from sin(3x)<=3x, sin(2x)>=2x(1-2x^2/3), and x^2<=pi^2/100<3/29. Thus a_p>=4 for p>=10. Use a_3>=1. For each of the 27 pairs below, substitution of just these lower estimates into the DIAM right-hand sides gives

    A+m <= 6(a_m+1),
    A+n <= 6(a_n+1),
    A+m+n <= 6(a_m+a_n),

as may be checked by elementary integer arithmetic. These are exactly the three additional subset inequalities at k=4. Since we used lower estimates on the denominators, the actual DIAM cannot eliminate any of the 27. The optional vertex-owner count based on diameter alone cannot eliminate them either: every p-side vertex set has a consecutive subset of size at least ceil(p/4) with all pairwise distances <=D_q by these same estimates (p<=16 in this list). This is not an assertion that every owner actually realizes such a subset. It merely checks that the displayed diameter formula and its diameter-only clique lower bound do not remove additional pairs.

The exact resulting table before the new terminal arguments is

| m | possible n under the displayed formula filters |
|---|---|
| 3 | 4,5,6,7,8,9,10,12 |
| 4 | 5,6,7,8,10 |
| 5 | 6,7,8,9,10 |
| 6 | 7,8,9,10,12 |
| 7 | 8,14 |
| 8 | 10,16 |

Total 27. This calculation combines the named numerical formulas, not every imaginable local resource inequality. The following sections use the actual ANGLE/EULER/RES/CB conditions to remove ten. In particular a list of formula survivors alone is not the result of this round.

## 3. Small-exception cross principles

For a complementary component with t long-polygon tips, v short-polygon tips, chi and w flats, use

    delta=2t/m-2v/n=q-p,
    2chi=t+v+w-p-q,
    w = delta-t-v mod 2.                            (PARITY)

Every disk has at least one polygon tip (R1). Every tip-free complement has w even and >=2 (R2 TF). A component containing tips from both caps must have at least two boundary circuits if N is disconnected; it is not a disk. A no-cross exterior has two cap components, so a connected X must have at least one complement meeting both.

Normalize the short side to 1 and long side to L>1. R3 CB compresses across regular flats (those in tip-free complements with exactly two flats). The compressed cross blocks have length <=1 and have endpoints at tips or exceptional flats. If E_L counts exceptional long flats, then

    C_b <= E_L+floor(E_L/(ceil L-1)).

Each mixed disk (one meeting both caps, possibly one only at flats) uses at least two cross endpoint flags. A positive-length compressed block cannot touch two long tips, and its endpoints still belong to their actual complement classes. The paired endpoint link cannot join vertices in different components. Removing regular flats does not remove endpoint flags of tip-bearing disks.

We isolate a few elementary consequences to avoid a separate matching argument for each pair.

**(SM1) One exceptional flat in total and L!=2.** There is at most one cross block. If E_L=0 this follows from CB. Otherwise no short exceptional flat exists; every compressed cross block occupies a full short side of length1. Two blocks with only one long exceptional flat would occupy both portions of a single long side, forcing L=2. Hence C_b<=1.

In particular if all tip groups are pure in tips (each has tips on only one cap), and the only exceptional flat is one long flat, there is no cross: every short endpoint of a block is a short tip, and neither long endpoint may be a long tip because no component contains both. One long flat cannot supply two distinct endpoints. The same absence holds if the only exceptional flat is short (CB).

**(SM2) Two pure tip disks, one on each cap, each with one exceptional flat, no other exceptional flats.** For L>1 there is no cross. If E_L=0, CB suffices. If E_L=2, all short blocks would be full short sides; their two long endpoints must be distinct exceptional flats in the short-tip disk. That disk has just one. If E_L=1 and E_short=1, a cross block must touch a long tip (there is only one long exceptional flat) paired to the unique short exceptional flat. At most two blocks can occur. If two, they are the two portions adjacent to the single exceptional flat on each cap and cover the full side on each, giving L=1, impossible. If just one, its long tip must pair to the short flat and its long flat to the short tip, so both tip disks have an opposite-cap flat, and exactly one cross flag in each disk. But a mixed disk needs two flags. Contradiction.

**(SM3) One pure long-tip group, two pure short-tip groups, each with exactly one exceptional flat, no other exceptional flats. At least one short-tip group is a disk.** If L!=2 there is no cross. We do not assume that all three groups are disks.

Proof. If no crossing block touches a long tip, both long endpoints of every block must be exceptional long flats in the two short-tip groups. A flat in the long-tip group on the long cap cannot pair to anything on the short cap: that group then has no short vertex at all. Thus at most one block between the two short-group long flats is possible (it would be the contiguous gap on one long side). At least one of the groups is a disk, and as it has just one long vertex and short tips it needs two cross flags there. This is impossible. If there is a block touching a long tip, its paired short endpoint must be the unique flat F of the long-tip group on the short cap. At F both incident flags cross: there is no other short vertex in its component, so a same-cap endpoint link at F would have to use both its flags, making a singleton circuit with no cross. Compression retains both flags at F. The two blocks adjacent to F both have long-tip endpoints there. Their other ends on the long cap are long exceptional flats. If these were the same flat, the two blocks would cover the entire long side between its two tips, whereas their short lengths sum to at most one (they meet at F on one short side). Contradiction L>1.

Thus their other ends are distinct long flats, necessarily one in each short-tip group, because these are the only remaining exceptional flats. At least one of those groups is a disk and needs its other flag at the long flat to cross as well. No additional block can touch a long tip, since both flags of F have already been used. Therefore the additional block joins the two long flats; it is the intervening gap on a common long side. The first two blocks reach the tips of that same side, so all three cover the full long side. On the short cap F is now the only exceptional flat. The first two blocks cover its full short side and have combined length1. The third block has two short tips as endpoints (the F flags are used), so has length1. This forces L=2. Contradiction.

These principles are statements about actual compressed endpoint blocks. They do not equate compressed words with single congruences. For the occurrences of L!=2 below we can use R2's general proof that distinct regular polygons have no equal-area side ratio exactly two; in the octagon section use the exact explicit value.

## 4. Ten four-piece exclusions

For all this section assume k=4, so the resources at each level sum to 6 and sum chi=(m+n+W-12)/2. We use DFA_min from R2 whenever all complements are disks. In this situation N is necessarily connected and all linear coefficients are in the aligned direction field K_l, l=lcm(4,m,n). For gcd(m,n)<=2 the negative-conjugate criterion SIG of R2 applies. For (3,12),(6,12),(6,9) the separate conjugates are checked below. We never assume that a missing original rotation matrix lies in K_l when a nondisk remains.

### 4.1 (3,12)

Here G=3, W<=3, W odd. Each triangle full side needs a true open root, because no owner can contain two distinct triangle tips (R1 diameter inequality at equal area). Hence W>=3, including when triangle tips are split among four owners. Thus W=3 and sum chi=3. There are at most three tip groups, so exactly three tip disks.

ANGLE says 4t-v=0 mod 6. The triangle tip counts sum to 3; the only three-group tip partitions, up to ordering, are

    (3,0),(0,6),(0,6);
    (2,2),(1,4),(0,6);
    (1,4),(1,4),(1,4).

For example a pure dodecagon group needs at least six tips; the allowed positive counts with t=1 or2 have v>=4 or2 respectively, forcing equality of those minima. In each listed group PARITY requires w odd. Hence W=3 supplies exactly one flat to each disk and no tip-free complement. All complements are disks.

The squared scale of the long triangle relative to the unit dodecagon is A_12/A_3=12+8sqrt(3), with conjugate 12-8sqrt(3)<0. DFA_min excludes. Therefore d(3,12)>=5. This is a new A110000 lower bound at n=12.

### 4.2 (5,9)

G=2, W=0 or2, sum chi=1+W/2. For W=0 no cross is possible, but the two caps have odd full-side counts, so cannot be paired separately. For W=2 exactly two tip disks are required. As 5 and9 are coprime odd integers, each polygon's whole tip set is indivisible under ANGLE. Thus the two disks are pure tip groups, one with all five and one with all nine. Both require w odd by PARITY, exhausting W=2, so all complements are disks. DFA_min by gcd1. Therefore d(5,9)>=5.

### 4.3 (7,8)

G=3, W=1 or3, sum chi=(3+W)/2. The seven tips are indivisible; the eight tips can occur in groups of four or eight (ANGLE). With W=3, three tip disks are required, hence the pure groups seven, four, four. All need odd w, exhausting W, so DFA_min by gcd1.

With W=1 there is no cross (R1/R2 no-cross one-flat lemma, L!=2). At least two pure-cap disks are necessary. A pure seven group and each half-eight group require odd w; the only way to have two pure disks with one flat is the seven-tip disk and the full-eight-tip disk (whose w is even). They exhaust all tips and W, and there cannot be a tip-free complement (TF). All disks cannot connect the two components of N. Hence d(7,8)>=5.

### 4.4 (8,10)

G=4, W=0 or2, sum chi=3+W/2. The tip units are halves (four octagon tips and five decagon tips). W=2 needs four tip disks; each group consumes one unit, so all four are pure half groups. Each four-tip octagon group has odd w, each five-tip decagon group even w. W=2 is exhausted by the former two, so all complements disks and gcd2 DFA_min.

With W=0, no cross and no tip-free complement. Three pure disks are required. A pure half-octagon disk requires odd w and is impossible. The only way to have three pure disks is a full-eight-tip disk and two half-decagon disks. They exhaust the tips; no complement can connect the two cap components. Hence d(8,10)>=5.

### 4.5 (5,7)

G=2, W=0,2,4, sum chi=W/2. Both polygons have odd full-side counts, so W=0 fails no-cross parity.

With W=2, if a single mixed tip group contains all tips it must be a disk (sum chi=1); its flat count is even, hence either W=2 all in it and all complements disks (DFA_min), or its w=0 and a tip-free two-flat component remains. In the latter case f=W-2h=0, so no cross by CB, impossible for that mixed disk.

Otherwise the tip groups are pure five and pure seven; each requires odd w, so w=1 in each. The two groups are one disk and one chi=0 complement. With no long flat there is no cross. With one flat on each cap, any cross uses both proper long intervals on the sole split long side (a remaining proper long interval cannot pair with a full long side). Their partners must either be two full short intervals, forcing L=2, or both proper short intervals (forcing L=1); a single proper short interval cannot be used because its remaining proper partner would be unpaired. Thus no cross. With two long flats and no short flats, a cross must match two short tips to two long flats in the short-tip group (no mixed tip group). That group has only one long flat. Again no cross. No-cross parity requires one flat on each cap. But the unique nondisk must connect the two caps and so its one flat must lie on the other cap; the disk's flat lies on its own cap. This would put both flats on the same cap, contradiction.

With W=4, two pure tip disks are necessary. Each requires at least one flat. If no tip-free complement, all disks are excluded by gcd1 DFA_min. Otherwise exactly one tip-free two-flat complement remains, and each tip disk has w=1. SM2 gives no cross. The nondisk must be mixed, hence is an annulus with one flat per cap (both boundary circuits nonempty). The two pure disks' flats are on their own caps, so each cap has two flats. But both full-side counts are odd, violating no-cross parity.

All possibilities are excluded; d(5,7)>=5.

### 4.6 (6,9)

G=3, W=1 or3, sum chi=(3+W)/2. Write t for hexagon tips and v for nonagon tips. ANGLE requires v=3j and t-2j=0 mod3. With three nonempty tip groups, the only partitions are

    A: (3,0),(3,0),(0,9);       minimum flats (0,0,1)
    B: (2,3),(2,3),(2,3);       minimum flats (1,1,1)
    C: (3,0),(2,3),(1,6);       minimum flats (0,1,0).

Indeed the j counts sum to3; partition them as 3,0,0; 1,1,1; or 2,1,0, with nonempty pure hexagon groups consuming at least three hexagon tips. The displayed minima follow by PARITY.

W=1 forces no cross and two disks. If only two tip groups, both disks and no other complement (TF), contradiction disconnected N. For three groups, B needs too many flats; C has two mixed-tip groups, at most one pure disk, contradiction. In A only the nonagon group has a flat; no-cross parity forces that flat on the nonagon (the hexagon side count is even). Thus none of the groups meets both caps, impossible.

W=3 forces three disks. If no tip-free complement, DFA_min applies: in K_36 take the embedding with exponent 7, which is 1 mod6 and 7 mod9, putting the two cotangent factors in SIG in opposite halves. If a tip-free complement remains, exactly one with w=2 is possible, and f=1. B needs three tip flats and is impossible. For C the two mixed disks need at least two compressed blocks, contradicting SM1. For A all tip groups are pure and the single exceptional flat gives no cross by SM1's pure-tip consequence. The tip-free complement must then be a mixed annulus, one flat per cap; the pure nonagon disk's flat lies on the nonagon. The hexagon consequently has just one flat, contrary to its even full-side count in no-cross.

Hence d(6,9)>=5.

### 4.7 (5,8)

G=3, W=1,3,5, sum chi=(1+W)/2. The pentagon tips are indivisible; the octagon tips come in half-groups of four or one full group of eight. With two tip groups the only partitions are

    A: (5,0),(0,8)    (minimum flats 1,0);
    B: (5,4),(0,4)    (minimum flats 0,1).

With three tip groups they must be the pure groups (5,0),(0,4),(0,4), each requiring odd w.

W=1: no cross, one disk, and no tip-free group. Three tip groups need three flats, so there are one or two. With one group the disk would be mixed, impossible. In A the lone flat belongs to the pentagon group and no-cross parity forces it on the pentagon, so neither group connects the caps. In B the mixed-tip group cannot be a disk; the pure octagon-half disk has the only flat, which must be on the pentagon by parity, impossible for a disk without cross.

W=3: at least two tip disks. If two tip groups, both disks. When no tip-free group, DFA_min by gcd1. Otherwise there is one two-flat tip-free group, f=1. In A the pure-tip SM1 consequence gives no cross. The pure pentagon disk's flat is on the pentagon; the connecting annulus has one flat on each cap. This gives two long flats, contradicting odd-side parity. In B the lone exceptional flat belongs to the pure octagon-half disk. If it is short, E_L=0 and no cross, contradicting the mixed-tip disk. If it is long, each crossing block has a full short side as partner; SM1 permits at most one. The long block must join a long tip in the mixed disk to the lone long flat in the other disk. It gives one crossing flag in each disk, but both disks meet both caps and require two flags each. Contradiction.

If three tip groups at W=3, every group has exactly one flat and there are two disks and one chi=0 complement (TF leaves no other components). At least one of the two pure short-tip groups is a disk. SM3 gives no cross. Then the unique nondisk must meet both caps, so its one flat is on the other cap. If this is the long-tip group, the long cap has zero flats; if a short-tip group, the long cap has two flats. Both violate the pentagon's odd parity. 

W=5: all three tip groups are disks, pure in tips. If no tip-free complement, gcd1 DFA_min. Otherwise exactly one tip-free group with w=2 remains and each tip disk has one flat. SM3 gives no cross, the tip-free group must be a mixed annulus with one flat per cap, and each tip disk has its flat on its own cap. Thus the pentagon has two flats, violating its odd parity. This completes d(5,8)>=5.

### 4.8 (6,12)

G=6, W=0,2,4,6, sum chi=3+W/2. Use units i=t and j=v/2, with i-j=0 mod3, sum i=sum j=6. A pure group consumes at least three units, a mixed group at least two.

For W=6, six tip disks are required, hence six groups of unit type (1,1). Each has actual tip counts (1,2) and needs odd w, so all six flats are exhausted by disks. For W=4, at least five tip disks are required. Six groups need at least six flats as just shown. Five groups consume twelve units, so either four (1,1) and one (2,2), or one (3,0), one (0,3) and three (1,1). To see completeness, the baseline ten units leave two excess units: a group of unit sum3 must be pure, so the two such groups balance each other; a group of unit sum4 must be (2,2). In the former partition the four (1,1) groups require at least four flats; in the latter the pure short half (0,3) and three mixed groups require at least four. Thus all four flats are exhausted by disks. 

W=2: four tip disks required; five or six tip groups need at least four or six flats, impossible. So exactly four tip disks. If a tip-free group remains, it has w=2, all tip groups have w=0 and f=0. Hence no cross, and all four disks must be pure in tips. They must be two pure half-hexagon and two pure half-dodecagon groups; the latter each require odd w, contradiction. Thus W=2 also has all disks if feasible.

All these disk-only cases are impossible by DFA_min because A_12/A_6=2+4/sqrt(3) has negative conjugate 2-4/sqrt(3). For W=0 there is no cross, three pure disks are necessary, and a pure half-dodecagon disk requires odd w. The only possible three pure disks are two pure half-hexagon disks and one full-dodecagon disk. They exhaust all tips; TF forbids other tip-free groups at W=0. All disks cannot connect disconnected N. Therefore d(6,12)>=5.

This brings the pair (6,12) to the interval [5,6], using the inherited/public six-piece construction bound. The six-piece witness itself is not reconstructed in this round, so no new exact minimum is inferred.

### 4.9 (7,14)

G=7, E=3, W=1,3,5, sum chi=(9+W)/2, L= sqrt(2(1+sec(pi/7))) in (2,3). Every mixed group consumes at least three actual tips by ANGLE (2t-v=0 mod7), and every pure group at least seven.

W=5 requires seven tip disks, so all seven groups have exactly three tips, necessarily (1,2). Their w are all odd, requiring W>=7, impossible. W=3 requires six disks, and no pure tip group can exist: six groups with one pure group already need 5*3+7=22>21 tips. Thus at least six mixed disks, whereas CB gives C_b<=3+floor(3/2)=4. W=1 requires five disks. At most one pure tip group is possible among at least five groups (two pure would need 2*7+3*3=23>21 tips), hence at least four mixed disks, whereas C_b<=1. All impossible. Therefore d(7,14)>=5.

### 4.10 (8,16)

G=8,E=4, W=0,2,4, sum chi=6+W/2, L in (2,3). Use units i=t,j=v/2 with i-j=0 mod4 and both total 8. Each mixed group consumes at least two units and each pure group at least four.

W=4 requires eight disks, so eight groups of type (1,1), all mixed. Yet C_b<=4+floor(4/2)=6. W=2 requires seven disks, at most one pure group among at least seven groups (two pure plus five others use at least18>16 units). Thus at least six mixed disks but C_b<=3. W=0 no cross, so at most E=4 pure disks, not the required six. Therefore d(8,16)>=5.

This completes EX10. Every argument used actual complementary components and their flags, not an exhaustive list of paired-interval permutations.

## 5. Octagon geometry: new exclusions at W=2

Return to (4,8), k=4, octagon side1, square side a, octagon circumradius

    R0=1/(2 sin(pi/8)),   a/R0=sqrt(2 sqrt(2))>8/5>sqrt(2).

Use the inherited OCT notation t=2i octagon tips, v square tips, r=(i+v)/2, sum r=4, p octagon resource, q square resource:

    p=(3r+w)/2-chi, q=(r+w)/2+i-chi, w=r mod2,
    W in {0,2,4,6,8}, sum chi=W/2, e=6+W/2,
    beta_tot<=2.

The new proofs in this section concern W=2 only. They do not erase W=0,4,6,8 or the remaining W=2 classes.

### 5.1 Five consecutive octagon tips do not fit the equal-area square

After an octagon symmetry, five consecutive tips are the points of its circumcircle at angles -pi/2,-pi/4,0,pi/4,pi/2. A square containing them has an axis making angle theta in [0,pi/4] with the vertical; by symmetry and reversal take the axis unit vector (sin theta,cos theta). For theta<=pi/8, the two opposite tips give projection width at least 2R0 cos theta>=2R0 cos(pi/8). For theta>=pi/8, the projection difference between the bottom tip and the upper-right tip gives width

    R0[(1+1/sqrt(2)) cos theta + (1/sqrt(2)) sin theta].

By concavity its minimum on [pi/8,pi/4] is attained at an endpoint, giving at least min(2R0 cos(pi/8),R0(1+1/sqrt(2))). Both exceed a: a^2/R0^2=2sqrt(2), whereas (1+1/sqrt(2))^2=3/2+sqrt(2)>2sqrt(2), and 4cos^2(pi/8)=2+sqrt(2)>2sqrt(2). This is an exact containment obstruction for finite points, not an assumption that the piece is convex.

As in R1/SQARC, every closed octagon arc between true roots is owned by a piece, so in particular

    8+s_split,O <=4 J_O.

If no open octagon roots exist, then J_O=s_split,O and J_O>=3. Call this width consequence OCTARC.

### 5.2 A four-right-angle complement disk: forced cross or two T's

We prove a geometric terminal lemma using the actual regular return itineraries. This is a modest extension of R5 §3's three-flag T lemma; it is stated with explicit resource/flag conditions to avoid an unjustified general assertion about arbitrary corner tracing.

Let a square of side a be one target, and the other target lie in a disk of radius R0, with a>8R0/5. Suppose a complement disk P_S has:
- precisely the four unsplit square tips as refined exterior vertices, no square flats and no vertices of the other cap;
- square resource q(P_S)=0, other-target resource p(P_S)=2;
- its actual endpoint circuit is an alternating four-cycle of two links of length a and two positive links whose lengths sum to a.

Then such a complement is impossible.

Here is the local reasoning. Start at an unsplit square tip, whose owner occupies the exact local 90-degree sector (the finitely many other closed pieces avoid that tip). Transport its two straight collars by the actual owner congruence. Until the first original physical branch or exterior stop, ordinary internal seam switches take the complementary angle 270 or90; both collars follow the same unique owner sequence because at an ordinary seam there are just two incident owners. Following the endpoint of one adjacent finite regular exterior interval proves termination at a first branch or exterior stop, as in R5 §3. All these endpoint paths stay in P_S, as endpoints of the corresponding strips or their residual gaps. A same-level return to an unsplit square tip would give a 270-degree sector (even number of congruences, one fewer switches), impossible there. There is no other square vertex or square resource in this complement, and no other-target exterior vertex in it. Thus the first stop is at an internal branch of the other target, and at that opposite level the transported angle is 90 degrees (odd number of congruences, even number of switches). Different tip paths reach different owner sectors, by reversing the unique ordinary path. They carry two actual nonzero straight boundary collars at each sector. This reasoning uses the finite exterior itinerary, not a claim of finite arbitrary interior corner orbits.

The resource 2 at the other level, with no exterior vertices there, means either one internal degree-four branch or two internal degree-three branches. If all four right-angle sectors arrive at the degree-four branch, they fill its four sectors and their separating rays are perpendicular/opposite. At such a branch the endpoint links correspond to its four separating rays: the regular interval incident to a sector can be transported in full length to that ray. Reversing the adjacent sector's ordinary path identifies its actual paired flag. This last assertion follows because in the open straight collar of a shared branch ray there is exactly one other owner; the switch takes the regular interval into the ordinary itinerary of that adjacent sector, which can then be followed backwards. This is the same local flag/length tracing used in R5's three-flag lemma. In particular two distinct rays have length a. Their endpoints are separated by at least sqrt(2)a>2R0, impossible.

If there are two degree-three branches, neither can contain three 90-degree sectors: then the three sectors would sum to 270 degrees rather than 360. Hence each has exactly two of the transported right-angle sectors, and the remaining sector has angle 180. It is a straight-through sector: the two outer rays of the two right angles are opposite. The two right-angle sectors share the perpendicular ray, which is one endpoint link between their two tip paths, by the same unique ray tracing. Thus the shared ray (stem) at each branch is a link of the four-cycle, and the other two rays (bar) carry the two other flags of these two vertices. If the stem link is one of the proper (non-a) links, both bar links have length a (alternation), and their opposite endpoints are 2a apart. If the stem link is full length a, the other two flags are the two proper links and their lengths sum to a. This is precisely the T configuration of R5.

For clarity, that configuration in a radius-R0 disk has endpoints (-x,0),(a-x,0),(0,a), with 0<x<a. Its containing disk center (c,d) must satisfy a^2/4+d^2<=R0^2 and d>=a-R0>0. Hence a^2/4+(a-R0)^2<=R0^2, which rearranges to a<=8R0/5. Contradiction. The same calculation rules out a single T in this size range irrespective of the split fractions.

This proves the lemma. It is applicable to any target contained in the stated disk, including the regular octagon. It is not a restriction on arbitrary branch angles: the right angles and straight rays were forced by the actual unsplit tips and actual flag itineraries.

### 5.3 Exclude all disconnected W=2, W_square=2, W_octagon=0 cases

No cross is present. All octagon sides are full refined intervals, and there is no open octagon root. The Euler sum is 1, so at least one disk exists and each disk is pure-cap.

No pure octagon tip disk can exist. A pure octagon tip group contains four or eight octagon tips (ANGLE). For four tips its r=1, requiring odd w; it cannot have a square flat because a disk is pure-cap, and W_octagon=0. For all eight tips r=2,w=0,chi=1 gives p=2. But all octagon roots (which are split tips) would be in this disk, and OCTARC requires at least three. Contradiction.

Therefore there is a pure square tip disk P_S. Its square tip count is two or four (ANGLE for pure square tips). We handle both, using only its actual endpoint circuit.

**Four tips.** Here i=0,v=4,r=2, w even and <=2. If w=2 then q=(2+2)/2-1=1 and all square roots would be in P_S (all its refined exterior vertices), contrary to J_S>=2. Thus w=0, p=2,q=0. All four square tips are unsplit; the two square flats outside P_S must both be genuine open roots since J_S>=2. By SQARC they lie on opposite sides.

There are precisely two full square intervals and four proper square intervals. The two full sides pair to each other, and the four proper intervals pair among themselves since their lengths are strictly less than a. At a proper interval its tip endpoint is in P_S, its flat endpoint outside P_S. Thus any proper pair matches tip to tip and flat to flat. All four square tips have one flag from a full interval and one from a proper interval. The endpoint circuit of the disk P_S is one four-cycle, whose links alternate: two full links of length a and two proper links of total length a (total length of the four proper occurrences is 2a). No loops arise from a full pair because the two full sides are opposite; no tip-to-itself proper link can arise because the two split sides are opposite, and the two intervals of one split side have distinct tip endpoints. In any event a one-circuit disk with four vertices has a four-cycle. This is exactly the four-right-angle lemma of §5.2, contradiction.

**Two tips.** Here i=0,v=2,r=1, w odd, so w=1. OCT gives p=1,q=0. Its flat F is an added return cut, not a physical root, and both its square tips U,V are unsplit. Only two other square tips and the other square flat F0 can support any roots. SQARC forces an open root, so F0 is that root, and then 4+s_split<=2(1+s_split) requires s_split>=2. Both other tips are split. The three physical roots (two split tips and one open root) give three closed exterior arcs, each with exactly two square tips by equality in SQARC. The two split tips are adjacent (their mutual root-free arc contains exactly two tips), and the open root is on the opposite side, between the unsplit tips U,V. No assumption of simple roots beyond this counting is necessary.

The two refined flats are on distinct square sides: otherwise the three full square intervals could not pair among themselves in no-cross, and cannot pair with shorter intervals. The proper interval pairs are either two same-side self-pairs or two parallel pairs between the split sides. A self-pair on the F side is impossible. With reverse order F would be a singleton endpoint circuit, contrary to its disk also containing U,V; with preserved order its two adjacent tips would lie in P_S. Then F would be on the side connecting U,V, which already contains F0 and is a different side. Thus the pairs are parallel.

Both proper occurrences at F0 have their tip endpoints in P_S, while F0 is outside that disk. Their two matching intervals on the F side have common flat F in P_S. Consequently both tips of the F side must match F0's flags, and both of them lie in its component outside P_S. In particular the F side is the side joining the two split square tips (and the proper tip-to-flat links in P_S join U,V to F). The remaining two full square sides pair to each other; their flags in P_S connect U to V. This establishes the three-vertex circuit of P_S with link lengths a,x,a-x for 0<x<a, just as in R5's square/hexagon proof.

The unique other-target internal resource p=1 is one trivalent branch; Klocal sends F's added cut to its through state. R5's three-flag argument applies without change: U,V's right-angle sectors reach the two other sectors, and the actual return links force a length-a stem and a straight bar of total length a. Its proof uses only this tip/flat/resource inventory, not the size or number of sides of the other target. The T cannot fit the circumdisk because a>8R0/5. Contradiction.

Both possible pure-square disks are impossible. Therefore

    W=2, N disconnected, W_square=2, W_octagon=0
    cannot occur in a four-piece square/octagon dissection. (O2NC)

The other no-cross W=2 allocation, W_square=0,W_octagon=2, is NOT excluded by this argument. It has all square tips split and can have a pure octagon-tip disk instead of the right-angle disks above.

### 5.4 Connected W=2: length and topology constraints

If N is connected, there is a cross. At W=2 the square is the longer-side polygon (a in (2,3)). W_square=0 cannot supply a cross. W_square=1,W_octagon=1 is also impossible: both proper square intervals must cross, and either match two full unit intervals (a=2), or the two proper intervals on the split octagon side (a=1). Exactly one proper short partner cannot be used because the other proper short interval could not pair with any remaining full interval. Thus W_square=2,W_octagon=0.

All cross pairs have length1. If the two square flats lie on one full side, there are three proper intervals, so the number of crosses is odd (the remaining proper intervals must pair), whereas the total square refined interval count is even, requiring an even number. Hence the flats lie on two distinct square sides. There are four proper intervals. Their cross count is 2 or4; four, or two from one side, requires a=2. So there is exactly one unit cross from each split square side; the residual two intervals have length a-1 and pair to each other. The other two full square sides pair to each other. In the octagon, the other six unit sides pair within the cap.

Both square flats touch actual cross flags to octagon tips (all octagon intervals whole), so neither is in a tip-free complement. There are no other flats, hence no tip-free complement. The number g0 of tip groups satisfies beta_tot=g0-1 (sum chi=1), so 1<=g0<=3. The g0=1 case consists of a single disk and is excluded by DFA_min. The remaining g0=2 (rank1) and g0=3 (rank2) tip partitions are respectively (r values) (2,2) or (3,1), and (2,1,1), with w parity as in OCT.

This is a length/endpoint reduction for the actual connected W=2 models, valid for reflected returns as well.

### 5.5 Connected W=2 with preserving returns and complex area dimension <=2

In the situation of §5.4 suppose every exterior return preserves orientation. Align one actual cross as in R2. The exterior tangent and rotation field is F=Q(i_complex,sqrt(2)). This assertion concerns only the finite exterior system, not the original invisible relative owner matrices.

We prove that

    dim_F H <=2 is impossible.                       (O2HP)

Use the quotient of R1 §7. Let e=7 and c be the number of actual endpoint circuits. For a compact connected surface with boundary, b<=1+beta, where beta=1-chi. Thus c<=sum chi+2 beta_tot<=1+4=5=e-2. The abstract orientable exterior quotient (two cap polygons glued in reverse directed order across each pair) has genus g=(e-c)/2>=1.

Use the unsigned side matrix M (twelve rows: eight short, four long). The actual positive scalar lengths solve M l=b_O+a b_S, where each demand vector is 1 on its own cap sides. Rational left-null separation (a irrational) gives rational lifts u,v of these two demands. Choose the lifts on a minimal positive support as follows. Among nonnegative solutions choose one with fewest positive columns. Its columns are independent by the usual kernel-vector variation (columns have positive total sum, so any nonzero kernel vector has both signs). On this support both separate demand vectors have rational solutions. Its graph components are trees or odd unicycles by the unsigned incidence rank formula. Every side occurs. There are e'<=7 supported edges on 12 side vertices, hence at least 5 tree components, each with at least 2 vertices.

A mixed tree has even counts of each side type by bipartition balance and irrationality of a; no long leaf can occur since it would exhaust a same-length neighbor or exceed a short neighbor. No short leaf can meet another short side except an isolated pure edge. Thus a mixed tree needs at least 4 vertices. If present, it must use exactly 4, the other four tree components using at least eight vertices. It is a path O-S-S-O, with coefficient vectors (1,0),(-1,1),(1,0) on its three edges. (The two short vertices cannot both be leaves on one long vertex with the other long vertex a leaf, since long leaves are impossible.) Its ordered skew contribution D=Omega(u,v) has absolute value at most 2, one per internal vertex. Every pure component has contribution zero, since choose only its own demand lift nonzero. If no mixed tree, the at least five pure trees use ten vertices, leaving at most two for mixed odd unicycles. The only mixed two-vertex possibility is a short leaf on a long vertex with a loop. Its edge coefficient (1,0), loop coefficient (-1/2,1/2) give absolute contribution at most1 (two loop occurrences). Therefore for these chosen rational lifts

    |D|<=2.                                        (D_O2)

This support reduction is not claimed to preserve actual endpoint classes. We need only its algebraic area form on the original exterior quotient, where the removed coefficients can be set to zero. In particular we do not need a full-column-rank hypothesis or a separate KR theorem here.

The direction-weighted complex two-scale assignments span a Hermitian plane with matrix

    G0 = [[4(1+sqrt(2)), -i_complex D/2],
          [i_complex D/2, -2]].

The expansion is R1/DR3's ordered side area identity: the chord polygons give their double areas times squared scales, and the within-side ordered determinant contributes the skew coefficient. The determinant is -8(1+sqrt(2))-D^2/4<0, so their two quotient images are independent. Hence if dim_F H<=2 it equals two and these lifts form a basis.

We check splitting over F rather than assuming it. The exact complex dimension is 2g-2+r+2epsilon (R1 CPIECE), with r nonidentity endpoint holonomies and epsilon=1 for trivial exterior character, else0. If epsilon=1 then r=0 and g=1; the ordinary torus cohomology contains a nonzero real cocycle, isotropic for the determinant area. If epsilon=0, the only possibilities with g>=1 and dimension two are (g,r)=(1,2),(2,0). In the first choose an embedded disk containing the nonidentity vertices and a primitive zero-monodromy slope in the remaining once-holed torus. A zero slope exists because all visible rotations are eighth roots of unity; choose integer exponents p,q of handle generators and slope (q/d,-p/d), d=gcd(p,q), or any primitive slope when both zero. Its complement is connected and contains nonidentity vertices. In the second, choose two handle tori with nontrivial character on at least one; take a zero-monodromy primitive slope in the other. Its connected complement contains a nontrivial loop. The intrinsic isotropic-curve lemma of direct Dudeney R3 §3.1 (also used in R5 §5) applies in each case: the signed crossings of the simple curve with transported nonzero coefficient produce a zero-area cocycle, not a potential because its complement has nontrivial holonomy. This establishes a nonzero isotropic vector over F. The genus-one trivial-character case was separately handled by ordinary cohomology.

For a nonsingular split Hermitian plane its negative determinant is a field norm: in an isotropic basis it is the norm of the off-diagonal entry, and changes of basis multiply it by a nonzero norm. Hence

    8(1+sqrt(2))+D^2/4 = z conjugate(z), z in F.

Apply the embedding fixing i_complex and sending sqrt(2) to -sqrt(2); it commutes with conjugation. Its right-hand side is nonnegative real, whereas by D_O2 the left-hand side is at most

    8(1-sqrt(2))+1 <0.

Contradiction, proving O2HP.

For example, among the preserving W=2 topology types this excludes the nontrivial-character rank-one annulus with identity boundary holonomies (g=2,r=0); rank-two types with two Mobius bands and nontrivial character; and all two-annulus types with at most two nonidentity boundary holonomies and dim<=2 (including the trivial-character genus-one type). These examples follow from c=sum boundary counts and the dimension formula. We do not exclude a higher-dimensional area space merely because its two-scale subform is indefinite at the physical embedding. The norm argument needs the two-scale images to span the whole plane.

The remaining connected W=2 cases include reflecting returns and preserving-return systems of complex dimension >=3. The other W values in OCTB retain their previously stated residual topologies. We do not claim that any residual case is realizable.

## 6. Construction sources and the reduced candidate table

Public records inspected on 2026-12-11 (catalogue data are construction counts, not lower proofs):

- [Theobald, Triangle Dissections](https://www.gavin-theobald.uk/HTML/Triangle.html): ordinary single-polygon table and headings; triangle/hexagon five pieces, attributed to Harry Lindgren, TT2 method; triangle/square four.
- [Theobald, Square to Polygon Dissections](https://www.gavin-theobald.uk/HTML/Square.html): ordinary square table and headings; square/hexagon five, square/octagon five, square/dodecagon six (Lindgren 1951).
- [Theobald, Pentagon Dissections](https://www.gavin-theobald.uk/HTML/Pentagon.html): ordinary pentagon row.
- [Theobald, Hexagon Dissections](https://www.gavin-theobald.uk/HTML/Hexagon.html): ordinary hexagon row, including reflected seven-piece hexagon/octagon, reflected eight-piece hexagon/decagon, six-piece hexagon/dodecagon (completed tessellation, Freese; also a curved variant).
- [Theobald, Heptagon Dissections](https://www.gavin-theobald.uk/HTML/Heptagon.html) and [Octagon Dissections](https://www.gavin-theobald.uk/HTML/Octagon.html): ordinary heptagon/octagon tables. These also distinguish regular polygons from starred figures.
- The completed-tessellation method and the two actual square/octagon diagrams are identified in §1.1. The exact coordinate reconstruction in §1 is stronger evidence than just the source drawing.
- [OEIS A110000 internal record](https://oeis.org/A110000/internal), revision header Jul 13 2026, identifies the entries as conjectured minimum values; includes 1,4,6,5,8,7,8,7 at offset3 and allows turning over and simple bounding curves. No minimum beyond the fixed theorem is inferred from those numbers.
- [OEIS A110312 internal record](https://oeis.org/A110312/internal) failed direct retrieval in this round; use the inspected Theobald square table for current catalogue upper comparisons and the earlier R1 sequence ledger for the inherited status. We do not assert a fresh complete A110312 review or edit OEIS.
- The triangle/hexagon TT2 vector and enlarged-diagram URLs were located ([image](https://www.gavin-theobald.uk/HTML/Images/3-6.svg), [drawing](https://www.gavin-theobald.uk/HTML/LargeImages/3-6.pdf), [overlay](https://www.gavin-theobald.uk/HTML/LargeOverlays/3-6.pdf)), but the PDF retrieval and direct SVG extraction were unavailable. No exact reconstruction of that witness was obtained; the catalogue heading itself was inspected. Do not confuse this with the separate hole or multiple-triangle examples identified in R5.

No ordinary single-regular-polygon four-piece witness other than Dudeney was found in the inspected candidate rows. This is a bounded source check, not a literature-wide proof of nonexistence. Hole dissections, multiple polygons, star polygons, and non-square rectangles are not witnesses for this problem.

### 6.1 Surviving four-piece candidates

Combine §2's 27 with EX10 to obtain C17. The table's upper column means public ordinary construction count (including reflections when applicable), unless explicitly designated exact here/inherited. Every unresolved row has the inherited lower bound 4.

| Pair | Upper | Four-piece status |
|---|---:|---|
| (3,4) | 4 | inherited exact Dudeney minimum |
| (3,5) | 6 | unresolved |
| (3,6) | 5 | unresolved, no new exact reconstruction |
| (3,7) | 8 | unresolved |
| (3,8) | 7 | unresolved |
| (3,9) | 8 | unresolved |
| (3,10) | 7 | unresolved |
| (4,5) | 6 | unresolved |
| (4,6) | 5 | unresolved |
| (4,7) | 7 | unresolved |
| (4,8) | 5 | unresolved, exact five-piece upper now verified in §1 |
| (4,10) | 7 | unresolved |
| (5,6) | 7 | unresolved |
| (5,10) | 9 | unresolved |
| (6,7) | 8 | unresolved |
| (6,8) | 7 | unresolved, catalogue reflected witness |
| (6,10) | 8 | unresolved, catalogue reflected witness |

For all distinct pairs outside C17 four pieces are impossible under the fixed paper results plus EX10. C17 contains 17 pairs, including Dudeney; the sixteen other entries are not asserted feasible. There is no new exact minimum and no new public four-piece witness awaiting exact verification in the inspected rows. For EX10 the lower bound is 5; in particular (6,12) has catalogue upper6, an additional concrete unit-gap target. The catalogue upper for (3,12) is8.

### 6.2 Sequence and minimum status

| Pair | Prior range | Current range | What changed |
|---|---|---|---|
| (3,6) | 4–5 | 4–5 | no strict improvement |
| (4,6) | 4–5 | 4–5 | no strict improvement |
| (4,8) | 4–5 | 4–5 | exact upper witness; O2NC and O2HP exclusions |
| (4,12) | 5–6 | 5–6 | no new terminal exclusion or exact upper reconstruction |
| (3,12) | 4–8 | 5–8 | new lower bound EX10 (A110000 n=12) |
| (6,12) | 4–6 | 5–6 | new lower bound EX10, not an A110000/A110312 entry |

The other eight EX10 pairs are outside the two named sequences. A110312 gains no new numerical lower or upper entry in this round. The earlier d(3,19)>=7 correction remains unchanged. The exact upper proof of d(4,8)<=5 is not an upper *improvement*, but it supplies the rigorous construction needed if a subsequent lower proof establishes 5.

## 7. Verification boundary and remaining mathematics

The paper-level new lower deductions use R1 ANGLE/EULER/finite return supply, R2 TF/DFA_min, R3 CB and OCTB, and R5's local flag tracing. None uses finite material reflex-corner counts, synchronized interior subdivisions, or general polygonalization. The integer candidate calculation ranges only over m,n and is backed by the analytic cutoff. The small partitions in §4 are complete by angle congruence and unit totals. The norm argument uses a minimal support purely for the scalar area lifts and does not pretend that the reduced support is a realized matching diagram. The exact upper witness requires no inherited lower-bound theorem at all.

We concentrated the constructive work on the octagon because its publicly available enlarged diagram exposed an exact five-polygon geometry. The triangle/hexagon original diagrams were located but not retrieved in usable vector/PDF form; the exact four-piece search there was not completed. Square/hexagon and dodecagon constructions were not independently reconstructed in this round. No approximate geometric fit or mere four-piece catalogue entry is promoted to a witness.

The remaining octagon equality problem includes:
- W=0's mixed-axis annular regimes from R2/R3;
- W=2 disconnected with W_square=0,W_octagon=2, and connected with reflection or larger preserving quotient dimension;
- W=4,6,8 residual rank-one/rank-two regimes of OCTB.
There is no complete elimination of those classes here. In particular one must not apply O2HP to a complex quotient of dimension >2, or apply an all-preserving obstruction to a reflecting return system.

The exact first new nontrivial minimum is still unresolved. This is a mathematical limitation of the current deductions, not an assertion that all the surviving cases are physically possible. The new concrete progress is the exact five-piece witness, ten complete four-piece exclusions, and actual octagon subclass eliminations, rather than an additional purely conditional general inequality.

No independent referee audit of the fixed paper interface, the new terminal proofs, or the complete R5 classification was undertaken; no Lean formalization or kernel verification was requested or performed. The constructive coordinate witness has an elementary standalone proof. Only this new manuscript is added to the research branch, preserving Round 01–05 and all other branches.
