# Round 07 — A triangle–decagon exclusion, two-root hexagon obstructions, and the octagon W=2 terminal reduction

Independent paper research, 2026-12-11 JST.

## 0. Scope, fixed inputs, and status

The model is exact equiareal dissection by finitely many closed Jordan disks with pairwise disjoint ambient interiors, allowing arbitrary Euclidean isometries including reflections, and allowing boundaries of positive area. No finite material corner count, finite perimeter, tangent, general polygonalization, or full synchronization of internal orbits is used. The finite exterior-band/physical-graph interface and prior terminal proofs are explicit fixed paper inputs, not new independent referee-certified results.

All six fixed input files were fetched at the user-specified commits:

| Input | Commit | Blob |
|---|---|---|
| [R1](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md) | 8df2ee86f87b8aafe61d18b28c48362abf310c8b | 85bd240ee4f5c56719d464688692c0a9168596c6 |
| [R2](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md) | 0b7627efe171387d3a88182441cff7c454a94933 | e494b9d539bfc89f2e5d83683f76b3b58d9ff57c |
| [R3](https://github.com/tara-sooo/math/blob/8a3a60a6c0c1405c766506129361263c27db3162/research/regular-polygon-dissection-bounds/ROUND-03.md) | 8a3a60a6c0c1405c766506129361263c27db3162 | 4ee2b15abeb2a25de31255226a52bb9b4d8a274e |
| [R4](https://github.com/tara-sooo/math/blob/5312e2a3ae663ba4b4cc9fc53d54bd478cddf301/research/regular-polygon-dissection-bounds/ROUND-04.md) | 5312e2a3ae663ba4b4cc9fc53d54bd478cddf301 | 88b27672fa2746388534cbbc02e3a4050c40e4ad |
| [R5](https://github.com/tara-sooo/math/blob/c52c534d68cf80b8758e04b5265b6fb65fa8d6fb/research/regular-polygon-dissection-bounds/ROUND-05.md) | c52c534d68cf80b8758e04b5265b6fb65fa8d6fb | 090c1da98f97c8e036aa9cbc7ccbf5fda65ef8a1 |
| [R6](https://github.com/tara-sooo/math/blob/6d00444a1a3aa0c7e34cccbf0986f82b4d549372/research/regular-polygon-dissection-bounds/ROUND-06.md) | 6d00444a1a3aa0c7e34cccbf0986f82b4d549372 | 8e8618cad8f4a1be60433e372690871c06f4aa2f |

The branch head was identical to the R6 pin before writing. This round adds only ROUND-07.md. Neither another mathematical research branch nor construction or formalization branches nor the earlier rounds nor Context are altered.

**New complete paper exclusion (TD): d(3,10)>=5.** The entire W=3 and W=5 range is closed in §2, with reflections and arbitrary Jordan disks included. The decisive last contradiction is that a genuine root on a triangle side would have to lie within 1/2 of a tip in short-side units, making the other owner's boundary segment exceed the decagon diameter.

Consequently the new set of fully excluded C17 candidates is

    EX07 = {(3,10)},     D4 subset C17 \ EX07 = C16.

There are 16 remaining candidates including Dudeney, hence 15 unresolved pairs. The long-term assertion D4={(3,4)} is still a conjecture.

**Additional concrete partial exclusions (not complete four-piece exclusions):**
- (6,10): W=0 impossible; W=2 and W=4 each reduce to one no-cross mixed-annulus profile, both with two opposite simple hexagon roots in the SAME annular boundary circuit, matched in parallel. All other resource/topology profiles are excluded (§4).
- (6,7): W=1 impossible. W=3 has only the two residual kinds explicitly specified in §5; W=5 must have exactly one tip-free component (the disk-only and two-tip-free alternatives excluded).
- (3,7): substantial W=4 reduction, including every pure-group case except one specific inner-cross profile; W=6 requires exactly one tip-free component (§6).
- (3,9): at W=4 with two tip groups only a specific mixed two-disk/one-annulus profile remains; at W=6 there must be exactly one tip-free component, and its possible flat counts and some endpoint orders are further restricted (§7).
- (6,8): W=0 excluded; W=2 reduces to the same two-parallel-root profile as the W=2 hexagon/decagon residual. W=4,6 additional exact subclasses excluded (§8).
- (4,10): the beta_tot=2, W=4 profile in R3 is impossible by R6's four-right-angle lemma; W=0 has a single remaining mixed-annulus resource profile (§9).
- (4,8): for W=2, disconnected with W_square=0, there is exactly one resource profile (one pure octagon disk and one mixed annulus); if the square cap's return subgroup preserves orientation, this profile is impossible. For connected W=2, if both same-square return pairs preserve orientation, every profile is excluded except one adjacent-split-side disk/annulus profile, even allowing reflections in other returns. Thus all-preserving W=2 has just that single resource/holonomy profile remaining, of complex quotient dimension four. The W=0 square matching structure is further restricted (§10).

No new minimum is established. In particular the octagon W=2 analysis is NOT a full exclusion and d(4,8)=5 remains unproved. The exact R6 upper witness UP8 is retained. The other major unit-gap intervals remain unchanged. There is no new construction and no construction-side literature investigation in this round (as requested, lower bounds were prioritized). No independent referee audit or Lean verification was run.

## 1. Common interface and three elementary refinements

For m<n normalize the shorter n-gon side to 1, and write L for the longer m-gon side. Let t,v count tips at the two levels in a complementary component P, p,q the integer physical branch resources, w the combined refined flat vertices, chi its Euler characteristic. Use the actual R1/R2 interface:

    delta=q-p=2t/m-2v/n in Z,
    2chi=t+v+w-p-q,
    sum p=sum q=6,             sum chi=(m+n+W-12)/2
    w=t+v-delta mod 2.                                  (LED)

Here k=4, W=sum w, a flat is either a true open-side root or an added return cut. A physical split tip is not a refined flat; it consumes at least one resource at that level. Every true open root consumes at least one resource, and every such root belongs to the component of its physical vertex. Therefore a cap's number of true open roots in a component is bounded both by its cap resource and by the number of that cap's refined flats in the component. A tip-free component has p=q, w even >=2, chi<=0. A disk is one actual endpoint circuit, contains tips, and has chi=1. A component of chi=0 is an annulus or Mobius band.

N is disconnected iff there are no cross returns. With no cross, a component meeting both caps cannot be a disk; if every complement is pure-cap, the connected X is impossible. Every boundary circuit contains at least one refined exterior vertex. We never identify the different boundary circuits of an annulus.

Let g0 count tip-bearing components and h tip-free components. f=W-2h is R3's excess-flat parameter. A regular flat for CB compression means a flat in a tip-free component with exactly two flats; all others are exceptional. We use R2 SCV/TFL and R3 CB in the following forms:

- A mixed endpoint circuit has at least two cross flags. If it contains just one vertex on one cap, BOTH flags at that vertex cross. This last assertion applies to a mixed CIRCUIT even inside a nondisk.
- A tip-free two-flat component either has no incident cross or consists of a single mixed endpoint circuit with one flat on each cap, both flags at each cross. At a regular crossing join the two adjacent intervals merge into one block on each cap. Compressed cross blocks lie on one long and one short full side, have length <=1, and their endpoints are tips or exceptional flats. A block cannot touch two long tips.
- If there are E_L exceptional long flats, the block count C_b satisfies C_b<=E_L+floor(E_L/(ceil(L)-1)). The compressed endpoints still lie in the same actual endpoint circuit as their partners.
- In particular f=0 implies no cross. For f=1, with its only exceptional flat in a tip group, use SM1. Use SM2/SM3 only with their stated tip/disk hypotheses.
- A whole long side can only pair to another whole long side. Therefore the number of long full sides containing at least one refined flat is even when m is even. It cannot be one. The actual (uncompressed) cross count C satisfies C=m+W_long=n+W_short mod 2.
- When every tip group is pure in tips, a cross cannot identify a long tip with a short tip. A pure-cap component has no crossing endpoint. If all long-tip groups have no short vertices, a compressed crossing block needs two distinct exceptional long flat endpoints.

When all complements are disks we invoke R2 DFA_min for gcd(m,n)<=2. The needed negative conjugate follows from R2 SIG (CRT). For (3,9) use the embedding exponent 7 in the field with conductor 36, 1 mod3 and 7 mod9, so the two cotangents have opposite signs. This too gives a negative conjugate. In no nondisk case do we infer invisible rotations are rational without a separate argument.

### 1.1 A genuine root must not be too near a triangle tip (TR-gap)

At equal area the diameter of each other regular n-gon, n>3, is less than the triangle side L (R1). Therefore no owner contains two distinct triangle tips. On each full triangle side there must be at least one true open root: otherwise the complete side, hence both endpoints, is owned by one owner. In particular W_T>=3 even with a fourth owner, even if a triangle tip is split.

Suppose W_T=3. All three flats are genuine roots, exactly one on each side. Every refined interval on a triangle side is an entire subsegment from its tip to its true root, and is contained in an actual owner. This remains true at a split tip; it does NOT assert that the same owner holds both incident tip rays. If D is the other polygon diameter, both subsegments on a side have length <=D, since each owner must fit the other polygon. Hence each has length >=L-D.

If L-D>1/2, two such triangle intervals cannot match intervals having combined length <=1. In particular they cannot be the two crossing halves of a sole split short side. This is a geometric inequality on the actual physical segments, not an assumption that an indirect cross return is a direct owner congruence.

For the three target values n=7,9,10 used below, L-D>1/2. Exact checks:
- n=10: D=1+sqrt(5)<7/2, L^2=10 cot(pi/10)/sqrt(3)>16, using cot(pi/10)=sqrt(5+2sqrt(5))>3 and sqrt(3)<15/8. Thus L>4.
- n=7: use 3.14<pi<22/7, sqrt(3)<7/4, x=pi/7 in (0.448,0.45). Taylor bounds sin x<=x, cos x>=1-x^2/2 give L^2=7 cot(x)/sqrt(3)>4(1-0.45^2/2)/0.45> (2.826)^2. Also sin x>=x-x^3/6>0.448-0.45^3/6, hence D<=1/sin x<2.312. The difference exceeds 1/2.
- n=9: x=pi/9 in (0.348,0.35); the same estimates give L^2>9(1-0.35^2/2)/(0.35*(7/4))>(3.71)^2, D<=1/sin x<2.94, so the difference exceeds 1/2. In particular L>3, needed for CB with Q>=3.
For all these n, L>2, and for n=10 L>4. All decimal constants in these checks are finite rational numbers, not numerical equality assumptions.

### 1.2 Hexagon three-tip star (HSTAR)

Normalize a regular hexagon to side l (we will often take l=1 or l=L). The equal-area regular n-gon, n>=7, has circumradius R_n<l. Indeed its area is n R_n^2 sin(2pi/n)/2=3sqrt(3)l^2/2, and n sin(2pi/n)>6 sin(pi/3)=3sqrt(3), since sin x/x is strictly decreasing on (0,pi).

A complementary disk with precisely three hexagon tips, no refined flats, and no vertices of the opposite cap has by LED resources p=0,q=1 (hexagon first). The three tips are unsplit. There is exactly one physical internal trivalent branch in the other cap, and no branch at the hexagon level in this component. If all the hexagon intervals incident to these tips have full length l, such a disk is impossible.

Proof. Use actual finite corner tracing as in R5 §3 and R6 §5.2, with 120 degrees in place of 90. Start with both straight collars at an unsplit hexagon tip; its owner fills the local 120-degree sector. Transport by its owner isometry, then at any ordinary internal seam point switch to the unique other owner (complementary 240-degree sector), and repeat. Both collars follow the same ordinary path until the first physical branch or exterior stop. Finiteness up to that stop follows by following the endpoint of an adjacent finite regular exterior interval; the path stays in this complement. A smooth exterior point has angle 180, and a return to an unsplit hexagon tip without a branch would carry a 240-degree sector, impossible. There is no other exterior vertex and no source-level branch in this disk. Thus each path reaches the sole opposite-level branch at a 120-degree owner sector. Paths from different unsplit tips reach different sectors by reversibility of their ordinary parts. They fill the three sectors at the branch, so the separating rays meet at 120 degrees.

Trace each actual adjacent regular interval in full length along its finite itinerary to the branch ray. At a branch ray the ordinary switch on its open collar identifies the adjacent sector path; reversing that sector path gives the paired endpoint flag. This is exactly the local flag/length argument of R5 §3, with the sector angles just established. No claim about all unused internal arcs is made. The branch has three straight separating rays carrying the three endpoint-link lengths, each l in the full-interval case. Their outer endpoints form an equilateral triangle of side sqrt(3)l, which needs circumdisk radius at least l. It cannot fit the opposite regular n-gon, whose circumradius is strictly smaller.

More generally if the actual three-vertex circuit has link lengths l,l,x, then the opposite cap contains a 120-degree tripod with these ray lengths. We will use the full case for contradictions and the variable-length case as a precise residual geometric condition. We do not assert a general packing bound for two such tripods.

### 1.3 Opposite split-side parity (HPAIR)

Suppose a hexagon's six tips belong to two actual endpoint circuits A,B, each containing three tips. There are exactly two hexagon full sides containing refined flats, and these sides are opposite. Suppose the two tips of EACH split side are in the same circuit (the two sides may have different numbers of flats). The other four full hexagon sides pair within the hexagon, since they are longer than any opposite-cap side.

This is impossible. Label the split sides 0--1 and 3--4 in cyclic vertex numbering 0,...,5. Their tip pairs must be in different circuits, since each circuit has only three tips. Say 0,1 in A and 3,4 in B. Tips 2 and 5 go one to each circuit. In either allocation the remaining four full edges 1--2, 2--3, 4--5, 5--0 comprise exactly one AA, exactly one BB, and two AB edges. The AA edge has no possible full partner, a contradiction.

A singleton flat at a side with just two adjacent intervals forces those intervals to pair to each other, with the common flat mapped to itself, and hence identifies the two tips of the side. Thus two opposite singleton flats are a useful sufficient hypothesis for HPAIR. Another application below uses a split side with one internal cross and two residual intervals paired to each other.

We also use this consequence of the diameter bound: if no hexagon tip is physically split and all its true roots lie on at most two full sides, both sides must be occupied and opposite. Each closed exterior arc between consecutive true roots is owned by one piece; four consecutive hexagon tips contain opposite tips, whose distance exceeds the other cap's diameter. If the roots lie on a single side, one arc contains all six tips. If they lie on two nonopposite sides, one arc between the two side clusters contains more than three tips. These arguments concern true roots, not arbitrary added cuts. In particular with exactly two roots they are on opposite open sides.

### 1.4 Pure half-hexagon disks and two parallel flats (PARHEX)

Here the same two triple-tip circuits A,B occur as in HPAIR. There are exactly two refined long flats, each a true root, on opposite hexagon sides, both belonging to the SAME other endpoint circuit C, which contains no hexagon tips. There is no cross.

They cannot be self-paired on their own sides: reversing order would create a singleton flat class, inconsistent with both flats in C; preserving order identifies flat and tip, also impossible. Hence their four proper intervals pair in parallel, necessarily flat to flat and tip to tip.

Write the opposite sides as 0--F--1 and 3--G--4. If the parallel pairs identify 0~3 and 1~4, these two pairs must be in different triple classes; the remaining tips 2,5 go one each. Directly the four remaining full edges have one AA and one BB, impossible as in HPAIR. The only possibility identifies 0~4 and 1~3. Both proper pairs reverse the cyclic order in that case. The root fractions are complementary along the cyclic side directions. Each triple-tip disk has a single proper link and two full links, with the two proper link lengths x and l-x, where l is the hexagon side and 0<x<l. By HSTAR's length tracing the other cap contains two trivalent 120-degree tripods, with lengths (l,l,x) and (l,l,l-x), at the two distinct internal branches supplied by these two disks.

This is a concrete residual structure, not itself an impossibility theorem. We explored the simultaneous embedding problem for these tripods numerically; no rigorous packing exclusion was obtained. Near-collisions at a branch must not be mistaken for disjoint seam graphs. No numerical output is used below as a proof.

## 2. Complete four-piece exclusion of triangle–decagon (TD)

Use long triangle side L>4, unit decagon side, and decagon diameter D<7/2. As in §1.1, there are at least three true triangle open roots. ANGLE forces all three triangle tips in one component Y; the decagon tip counts are 0,5,10. Let j denote the number of half-decagon tip units in a group, t either0 or3. Parity gives odd w in Y, even w in every pure decagon tip group: for Y, t+5j-delta=1+6j, for the others 6j. G=3. Thus

    W=3 or5,    sum chi=(1+W)/2,
    g0<=3.

We close both values without using any assumption on the signs or invisible rotation angles.

### 2.1 W=3

All flats are genuine triangle open roots, one per side. The decagon cap has ten full intervals. Sum chi=2, so g0 is 2 or3.

If g0=2, both tip groups are disks and every tip-free component has chi=0. If h=0 this is DFA_min (gcd1). If h>0, odd w(Y)>=1 and TF force exactly one tip-free component Z with w=2, and w(Y)=1, with no other tip-group flat. Both Z flats are triangle flats and Z has no short vertex. Therefore every cross must be incident to Y's sole triangle flat: each long occurrence touches its true root, and the other two roots are in Z. At most one such interval crosses, because two at that flat would cover a full triangle side of length L>2. The decagon has an even number of intervals, hence C is even. No cross exists. If Y includes decagon tips it is a mixed disk, impossible without cross. If Y is pure triangle, all components are pure-cap (the other disk has all decagon tips, Z only triangle flats), so X cannot be connected.

If g0=3, tip groups are pure in tips: Y all three triangle tips and two groups of five decagon tips. Every triangle interval touches a triangle tip, while every decagon interval has decagon tips at its ends; no cross is possible. If Y is a disk, p(Y)=(w(Y)-1)/2<w(Y). All its w(Y)>=1 flats are genuine triangle roots, contradiction. Thus Y is nondisk. Sum chi=2 requires both decagon tip groups to be disks. Their vertices must all lie on decagon in no-cross, so neither contains a triangle flat. Y has only triangle vertices and any tip-free components also have only triangle flats. No component connects the caps. Contradiction.

### 2.2 W=5

Now sum chi=3=g0, so there are exactly three tip disks, pure in tips: Y has all three triangle tips, and the other two disks Z1,Z2 have five decagon tips each. Every tip-free component has chi=0. If h=0, DFA_min excludes. Since w(Y) is odd and w(Zi) even, the remaining allocations are as follows.

For h=2, both tip-free components have w=2 and Y has w=1, Z1,Z2 w=0. The triangle resource of Y is zero; neither Zi has a triangle vertex. The two tip-free components each have p=1. They supply at most two true triangle roots, not three. For h=1 with w=4 in that component, the tip flats are again just w(Y)=1 and the tip-free triangle resource is 2, same contradiction.

For h=1 with w=2 in the tip-free component A, the tip-flat total is3. If all three are in Y then p(Y)=1, the two decagon disks contain no triangle vertices, and p(A)=1. Again at most two roots.

The sole remaining allocation, up to Z1,Z2 interchange, is

       component         triangle tips   decagon tips    w    p   q
       Y                         3              0        1    0   2
       Z1                        0              5        2    3   2
       Z2                        0              5        0    2   1
       A                         0              0        2    1   1

All three necessary true triangle open roots must be supported by the two flats of Z1 and one resource in A. Therefore both Z1 flats are genuine triangle roots, and A has a genuine triangle root. There are exactly three true roots, one on each triangle side. No triangle tip is split, because p(Y)=0. The two Z1 flats lie on distinct full sides. Y's flat F cannot be a triangle root. A has either both flats on triangle (one is added) or one on each cap.

If F lies on triangle, Y has no short vertex. No crossing block can touch any triangle tip, and both of its long endpoints would have to be the two exceptional long flats in Z1. They lie on different long sides, so no such block exists. This is also true if a regular join in A could have been used: CB would merge it, and its endpoints still would have to be the two Z1 flats. Thus N is disconnected. Z1 is a mixed disk, contradiction.

Therefore F lies on decagon. Y is a mixed disk, with exactly one short vertex. SCV forces both intervals at F to cross. A cannot have crossing at either flat if both on triangle. If A has one flat on each cap, W_T=3 and its genuine triangle root is the only refined flat on its full side; crossing at A would force both adjacent long intervals to cross by TFL, contrary to their total L>2. Hence in all cases A has no incident crossing. Every cross not touching F would have to pair to a full short interval (or to one with A flat, forbidden), and therefore join two Z1 long flats, impossible on distinct sides. So exactly two actual crosses exist.

If A has both flats on triangle, W_T=4, giving seven triangle refined intervals, whereas C=2 is even. This is impossible.

If A has one flat on each cap, W_T=3 and W_short=2. The short flat of A has no incident cross, so it cannot lie on the same full short side as F (otherwise their connecting interval would have to cross at F). Consequently the two intervals incident at F together have length1. One of them has length <=1/2. Its long partner is an entire triangle subsegment from a tip to its unique genuine side root, since W_T=3. The other subsegment of that side has length >=L-1/2>D. That subsegment is contained in an actual piece and must fit the decagon. Contradiction by TR-gap.

All W=3,5 profiles are excluded. By the inherited CLASS3 and the new four-piece argument,

    d(3,10)>=5.                                         (TD)

This is the sole new complete C17 exclusion asserted in this round. It is not an exact minimum (the inherited catalogue upper is 7).

## 3. A shared no-cross resource mechanism for hexagon pairs

We give a compact form of several repeated terminal steps. For a long hexagon against any of n=7,8,10, a pure half-hexagon disk with w=0 has p=0,q=1. Its three tips cannot be split. If two such disks exhaust the six hexagon tips, all true hexagon roots must be open roots outside those disks. If only two flat positions can support roots, both must be true roots on opposite sides by §1.3.

Suppose two tip-free two-flat components A,B each have chi=0 and both are required to support one long root, with no other possible source of long roots. If all tip disks are pure-cap and N is disconnected, at least one A,B must meet both caps. No-cross parity on the long hexagon requires an even number of its flats. Since each of A,B has at least one long flat, having just one mixed component would give 1+2=3 long flats. Therefore both A,B are mixed annuli with one flat per cap (no crosses, so two distinct boundary circuits). Each long flat is a singleton. The two long roots are opposite, hence HPAIR is a contradiction. Call this mechanism (2ANN).

The same argument works if one of the two singleton long roots lies in a tip-bearing mixed annulus, provided no other long vertices of that annulus occur and both pure half-hexagon disks still have w=0. This is a statement about actual endpoint circuits of the two distinct annuli.

A second mechanism will be used when all tip groups are pure in tips, and the only two tip-group flats are in one group of the short polygon. There is one tip-free two-flat component A. All tip groups are disks; the two half-hexagon disks have w=0. Suppose a cross exists. Since no long-tip group contains short vertices, a compressed cross must connect the two exceptional long flats of the short group. They lie on the same full long side, and there is exactly one compressed block between them. Both flats must be long. If A has a regular crossing join, its long flat is inside that block on that same long side. Then all possible long roots are on one side, impossible. If A has no cross, C=1; parity forces W_long=3 (two exceptional long flats and precisely one long flat in A), since W_long=2 or4 is even. Thus A is a mixed annulus with a singleton long flat. That flat must be on a different side to supply a root, and the two occupied sides must be opposite because no long tip is split. The singleton side has its two intervals self-paired, each of length L/2. On the other side the central actual crossing interval has length1 (no exceptional short flats, no regular crossing join). Its two outer residual intervals are the only remaining proper long intervals, since the singleton pair is already paired. They pair to each other, with tips matched to tips (tip disks versus the short tip disk). Hence both split-side tip pairs are each identified. HPAIR excludes. Call this (INNER2).

We will only invoke 2ANN and INNER2 with the stated root supply and disk assumptions, and will spell out those assumptions for each application. They are stronger than counting just C_b.

## 4. Hexagon–decagon: exact reduction to two parallel-root profiles

Here m=6,n=10, G=4, W=0,2,4, sum chi=2+W/2. ANGLE gives t=3i,v=5j, totals sum i=sum j=2, and delta=i-j. Every group has even w (t+v-delta=2i+6j). The four tip units can partition into at most four groups; if all four groups occur they are pure half groups (two H3 and two D5). A pure half-H disk with w=0 has p=0,q=1; pure half-D disk with w=0 has p=2,q=1. If all tip groups are disks and h=0, DFA_min excludes (gcd2).

### 4.1 W=0: complete exclusion

No cross, no tip-free component. At least two pure-cap disks required. If all groups pure in tips they are also pure-cap, disconnected. A mixed component uses at least one unit of each type; to leave two pure disks it must use one of each and the other two groups are the pure half-H and half-D disks. The former has w=0 and all its incident intervals whole. HSTAR excludes. This exhausts W=0.

### 4.2 W=2

Sum chi=3 requires g0>=3. If g0=3,h=0 all disks, DFA_min. If h=1, its w=2 and all tip groups w=0, so f=0 and no cross. The two flats in the tip-free component must be one per cap to connect otherwise pure-cap groups. Justification: if a mixed-tip group exists among g0=3, it consumes two units, leaving at most two pure disks, insufficient for sum chi=3 regardless of the tip-free component. Therefore all tip groups are pure; without a mixed tip-free component X disconnected. One flat per cap violates the even no-cross parity on both caps. This argument includes g0=4,h=1, where all four tip groups are necessarily pure.

It remains g0=4,h=0. There is one nondisk with chi=0 and three disks; exactly one tip group has w=2, the other three w=0. All tip groups are pure in tips. If the w=2 group is long-tip, no cross is possible: either it has no short flat, or only one short flat (not two distinct short endpoints), or both short flats and no exceptional long flat anywhere. If the w=2 group is short-tip, a cross could only be between its two distinct long flats. If both are long there is at most one such interval and W_long=2 even, so C must be zero; with fewer than two long flats there is no block. Thus always no cross.

Connectivity requires the unique nondisk to be the w=2 group and to meet both caps. Even no-cross parity forces both its flats on the cap opposite its tips. If it is long-tip, all hexagon sides are whole; the other half-H disk is excluded by HSTAR. If it is short-tip, the two half-H groups are disks with p=0 and no flats. Both long flats must be true roots, on opposite sides. Their short-tip component is a mixed annulus with precisely one long boundary circuit containing both flats (no-cross), no other long vertices there. PARHEX applies.

Therefore the only W=2 residual is

       two pure H3 disks, w=0 each;
       one pure D5 disk, w=0;
       one mixed annulus with D5 tips and two H flats, w=2.

The two H flats are opposite genuine open roots, paired in parallel in a single annulus boundary circuit as PARHEX. No feasibility is asserted.

### 4.3 W=4

Sum chi=4 forces four pure half-tip disks, every tip-free component chi=0. With h=0, DFA_min. With h=2, all tip groups have w=0 and each tip-free w=2. CB gives no cross. Two true H roots must be supplied by these two components (p=1 each); 2ANN excludes.

With h=1, either the tip-free component A has w=4 and all tip disks w=0, or A has w=2 and one tip disk has w=2.

In the latter case, if the w=2 disk is H-tip, no cross by the same endpoint argument as §4.2, now after regular compression at A. Every tip disk is then pure-cap and A must connect the caps. A has one flat per cap, so W_H=3 (the two H-tip-disk flats on H), contradicting no-cross parity. If the w=2 disk is D-tip and no cross, its two flats are on D, A has one per cap, and W_H=1, also impossible. If it is D-tip and a cross exists, INNER2 excludes, since the two H disks have no root resource and the only possible roots are the two D-disk flats and the one resource in A.

If A has w=4 and all tip groups w=0, A has p=q=2. The two necessary H roots are in A, hence exactly two distinct simple roots, opposite open sides. A cross requires two long flats AND two short flats (neither cap's tips can meet the other cap). Thus if a cross exists A has two flats per cap, the H flats being the two genuine roots on opposite sides; no block can join them on one full side. This is impossible. Hence no cross. A must meet both caps, and no-cross parity requires two flats per cap. It is a mixed annulus. PARHEX applies again to its H boundary.

Thus the only W=4 residual is

       four pure half-tip disks H3,H3,D5,D5, all w=0;
       one mixed tip-free annulus, two H flats and two D flats.

In both residual profiles the H roots satisfy PARHEX, and the decagon contains the two internal 120-degree tripods with lengths (l,l,x),(l,l,l-x), l the hexagon side. There is no proved exclusion of this last simultaneous embedding/holonomy configuration. In particular no claim d(6,10)>=5 is made. The reduction includes reflecting returns; no coefficient field for an unknown reflection axis has been assumed.

## 5. Hexagon–heptagon: W=1 excluded and W=3 sharply reduced

Here G=3, W=1,3,5, sum chi=(1+W)/2. ANGLE gives H tip counts 0,3,6 and all seven short tips in a single group Y. Parity is odd for Y and even for every other tip group. Normalize short side1; 1<L<3/2 (for example A_7<49/(4pi), A_6=3sqrt(3)/2, their ratio <9/4). There is no equal-area side ratio 2. gcd1 supplies DFA_min.

### 5.1 W=1

No cross, W_H=0 by parity, no tip-free component. The sole flat is in Y, on the heptagon. If Y is pure in tips, every component is pure-cap, disconnected. If Y contains all H tips as well, it is the only tip group and would have to be a mixed disk, impossible. The only other mixed-tip possibility is Y with three H tips and seven heptagon tips, plus a pure H3 disk (sum chi=1). The latter has w=0 and all intervals whole, excluded by HSTAR. Hence W=1 impossible.

### 5.2 W=3, two tip groups

Sum chi=2. Both tip groups are disks, and if h=0 DFA_min applies. If h=1, it has w=2 and Y has the sole exceptional flat w=1. If the two tip groups are pure in tips, SM1 gives no cross, so the two disks are pure-cap and the tip-free component must be a mixed annulus with one flat per cap. Then W_H=1 (Y's flat is short) violates even H parity.

If the groups are mixed Y=(3,7) and pure H3, the mixed disk requires a cross. By SM1 there is exactly one compressed cross block; its long endpoint other than a long tip must be Y's sole exceptional long flat, and its short block is a full short side (no short exceptional flat). If the tip-free component has crossing at its regular join, its long flat and Y's long flat lie on the same full long side, and there are no other long flats. This is incompatible with the even number of split long full sides. If it has no incident cross, C=1. Then W_H must be odd; W_H=1 is impossible because only one split long side. Thus W_H=3, all flats long, and the tip-free component's two long flats have no cross. This is a residual profile, not excluded here. It consists of the mixed tip disk, pure H3 disk, and one tip-free chi-zero component, with exactly one cross of length1.

### 5.3 W=3, three tip groups

The groups are necessarily the two pure H3 groups and the pure heptagon group Y. If h=1, its w=2, Y has w=1 and the H groups w=0. SM1 pure-tip gives no cross. If Y's flat is short, connectivity requires the tip-free component to be mixed, giving W_H=1 odd. If Y's flat is long, Y is mixed and nondisk; sum chi=2 forces both H disks and the tip-free chi-zero component. Both H disks have p=0. At least two true H roots are needed, and even W_H forces the tip-free component to have one long flat in addition to Y's one. Both roots are genuine on opposite sides, each a singleton of a distinct mixed annulus (Y's one long vertex, the other tip-free's one long vertex). HPAIR excludes. If Y's flat is long but the tip-free component has both flats short or both long, W_H is odd. This exhausts h=1.

For h=0 there is one nondisk with chi=0 and two disks. Parity permits only (a) Y has w=3 and H groups w=0; or (b) Y has w=1 and one H group has w=2, the other w=0.

Case (a). No long-tip group has short vertices. A cross needs two long flats in Y. W_H=1 is impossible by full-long-side parity. W_H=0 gives no cross and all pure-cap, impossible. For W_H=2 the flats must be on distinct sides (even number of split sides), no inner interval exists, and there is no cross. Y is the mixed annulus (the sole nondisk) with two H flats and one heptagon flat, both H groups disks w=0. Both H flats are genuine roots, opposite sides, same annulus boundary. PARHEX supplies the remaining parallel-root configuration.

For W_H=3, short cap all seven full sides, hence C odd. There are exactly two split full long sides, one with two flats and one with one flat. Since a cross cannot touch a long tip, at most one inner interval can cross. Thus C=1, length1, on the doubly split side. The four noncross proper long occurrences pair among themselves. Their sums on the two split sides are respectively L-1 and L. They cannot pair across sides in both pairs, since these sums differ, and if one pair goes across, so must the other. Thus each side's two residual intervals self-pair. The singly split side's flat is a singleton because flat-to-tip mapping would equate Y and a pure H group. If Y were a disk, this is impossible (Y has all seven heptagon tips, not a singleton class). So Y is the nondisk and both H groups are disks with p=0. All H roots are on these two split sides, hence they are opposite. Their two tip pairs are each identified by the self-pairs of residuals, contradicting HPAIR.

Case (b). Denote the H group with two flats by Z. If W_H=0, no cross, Z is mixed and nondisk, the other H group is a pure H3 disk with all intervals whole, HSTAR contradiction. W_H=1 is impossible by whole-long-side parity. If W_H=3, all flats are long; the H tip groups have no short vertex, and Y has just one long flat, so no cross block is possible. Then W_H odd contradicts no-cross parity.

If W_H=2, the flats lie on different long sides. If both are in Z and Y's flat is short, no component has both caps; impossible. The other allocation has one long and one short flat in Z, and Y's flat long. Both groups meet both caps. The actual cross count is even and at most4. There is exactly one split short side; either both its proper intervals cross or neither does, since a lone proper interval cannot pair to a full short side or to itself. If C=4, all four long proper intervals cross, and 2L is either 4 or 3 according as there are no proper short crosses or two. Both contradict L<3/2. If C=2 both crosses cannot be on the same long side: two full short intervals would give L=2, and two proper short intervals L=1, while one proper alone is impossible. Thus one cross on each split long side, and the residual two long intervals pair. The cross lengths are equal, either both1 (full short) or both1/2 (the proper short pair). In the full case both short endpoints of each cross are Y tips, but each long interval touches an H tip outside Y. In the proper case both intervals touch Z's short flat and a Y short tip; their long partners must each touch Y's unique long flat. They are on distinct long sides, impossible. So C=0, but Z and Y would then both be mixed nondisks, leaving at most one disk, contradicting sum chi=2.

This completes W=3 except the two stated residual kinds:
1. Two tip disks, Y=(3,7), other H3; one tip-free chi-zero component with both flats long; Y has its one long flat, C=1 unit cross.
2. Two pure H3 disks w=0, one mixed heptagon-tip annulus with two long flats and one short flat, no cross, PARHEX.

### 5.4 W=5

All three tip groups are pure-tip disks. With h=0, DFA_min. With h=2, both tip-free components have w=2, Y has w=1, and both H disks w=0. SM1 pure-tip gives no cross; Y's flat is short, both H roots must be in the tip-free components (p=1 each), and 2ANN excludes. h>=3 impossible from Y's odd w>=1. Thus h=1 remains, of w=2 or4 and the corresponding tip-flat distribution. No complete exclusion of W=5 is claimed.

## 6. Triangle–heptagon: low-W resource reduction

Here G=2, W=4,6 (three genuine T roots and even parity), sum chi=(W-2)/2. ANGLE: each polygon's full tip set is indivisible. Thus tip groups either one mixed group of all ten tips (w even) or two pure groups Y=(3,0) and Z=(0,7), each with odd w. L>2 and TR-gap applies.

### 6.1 W=4 with two pure tip groups

Sum chi=1. If h=1, it has w=2 and each tip group w=1. If both tip groups are disks, SM2 gives no cross, so they are pure-cap, with Y p=0. The tip-free component has chi=-1, p=2, and cannot supply three T roots. If just one tip group is a disk then the other and tip-free component have chi=0. If Y is the disk its p=0, the other tip group has at most one flat root and the tip-free at most one root, insufficient. If Y is nondisk its p=1; exactly three roots are needed from the one flat of Y, one of Z, one resource of the tip-free component. Thus Y's flat and Z's flat are long, true roots, and Y has no short vertex. A compressed cross would require two distinct long flat endpoints in Z (only one available), impossible. Z is a mixed disk, contradiction. Both tip groups nondisk cannot give sum chi=1. h>=2 incompatible with the two odd tip flats.

Now h=0. Exactly one tip group is a disk, the other chi-zero. If Y is a disk with w=3, p(Y)=1, and Z's single flat can supply at most one additional T root, contradiction. If Y is disk with w=1, p(Y)=0, all three Z flats must be true T roots on different sides. If Y's flat is on triangle, all T tips belong to a pure-cap group, and the only possible cross would be an inner interval on the sole doubly split side; its ends would need to be two Z flats, which are on different sides. No cross then violates odd short-side parity. If Y's flat is on heptagon, W_T=3, sole short flat F is in Y, and SCV forces both its intervals to cross. Their sum1 is incompatible with TR-gap. Thus Y cannot be the disk.

Let Y be nondisk. If w(Y)=3, p(Y)=2, so both true roots there and Z's single flat must supply all three true T roots. Z's flat is long. If Y has no short flat, no cross can touch Y's T vertices and a compressed cross would need two Z flats, impossible. If Y has one short flat, both other Y flats are true T roots, W_T=3. The sole long flat of mixed disk Z must have both flags crossing, but these two intervals cover one entire triangle side L>2, impossible. Y cannot have two short flats because it needs two T roots. Hence w(Y)=3 is excluded.

Finally w(Y)=1, w(Z)=3. If Y's flat is short, all three true roots are the Z flats, one per side, W_T=3. The mixed disk Z requires a cross; any cross interval touches a T tip in Y and therefore the sole short flat F in Y. Its mixed circuit has exactly one short vertex, so both F flags cross even though Y is nondisk. Their total1 contradicts TR-gap. Thus Y's flat must be long. If W_T=3, every long interval touches a T tip, and no cross is possible since Y is pure-cap. Z then cannot be a mixed disk. So W_T=4, all flats long, and C odd by short-side parity. Only the inner interval on the unique doubly split side could cross, with its two endpoints in Z; C=1 and it has length1. These two Z flats are on that side and Y's flat lies on another side. This is the sole remaining W=4 pure-tip profile: pure triangle-tip nondisk (w=1), mixed seven-tip disk (w=3), one inner unit cross, no tip-free component. It is not excluded here.

### 6.2 W=4 with one mixed tip group

The sole group is a disk (sum chi=1), tip-free complements chi=0. h=0 DFA_min. h=2 gives all flats in two regular components, f=0, no cross and hence mixed disk impossible. h=1 with w=4 in the tip-free component gives p=2 there, while there are no flats in the tip disk; insufficient true T roots.

Thus one tip-free component A has w=2 and the mixed tip disk has w=2. Both disk flats must be genuine T roots on distinct sides, and the single p(A)=1 supplies the third T root. A has either both flats long or one per cap. If one per cap, W_T=3; A cannot have crossing at its unique long root since TFL would cross the entire side of length L>2. If both long it has no opposite vertex, so again no cross there. Crosses occur only at the two mixed-disk true roots, at most one per root: if there is an additional refined flat on one such side it belongs to A and cannot be a crossing endpoint. Otherwise two crosses would cover a length-L side. Because the tip disk is mixed, there is at least one cross. If A has one flat per cap then C=2 by parity; A is a mixed annulus with singleton flats. Both unit crosses occur on two distinct sides (the short A flat has no cross), their residuals length L-1 pair, and the third T side self-pairs into equal halves. If A has both flats long, C=1 by parity. These two explicit alternatives remain.

### 6.3 W=6

Both pure tip groups must be disks (sum chi=2 and G=2), all tip-free components chi=0. h=0 DFA_min. h=2 forces each w=2 and tip flats w(Y)=w(Z)=1. SM2 gives no cross, so both tip disks pure-cap. The T disk has p=0 and the two tip-free components p=1 each, too few T roots. More tip-free components impossible. Therefore h=1, with w=2 or4 and the remaining odd tip-flat allocations. This is not yet fully excluded. In particular no new numeric lower bound for (3,7) is claimed.

## 7. Triangle–nonagon: compressed block reductions with common angle units

Here G=3, W=4,6, sum chi=W/2. ANGLE gives v=3j and t-j=0 mod3, sum t=sum j=3. Possible partitions into three nonempty groups are exactly three mixed (t,v)=(1,3): any pure group consumes all units of its type and leaves at most two groups; if all mixed, each uses at least one unit of each, so equality forces the three stated groups. Two tip groups are either two pure whole-tip groups or mixed (1,3),(2,6). In the pure case parity odd at both, in the mixed case even at both. L>3, so Q=ceil L-1>=3. DFA_min with exponent7 as in §1.

### 7.1 W=4 with exactly two tip groups

Both tip groups disks. If h=0 DFA_min. If pure, h=1 forces w=1 each and A w=2; SM2 gives no cross. Both disks must be pure-cap, and A is mixed to connect the caps; its one long flat plus the one T disk flat gives W_T=2<3. No h>=2 in pure case.

If both groups mixed, h=2 gives f=0 and no crosses, contradiction. h=1 with w=4 in A gives p(A)=2 and no tip-group flats, too few genuine T roots. The remaining h=1 has w(A)=2 and two flats in one mixed tip disk, zero in the other. Both tip flats must be true T roots, and A must supply the third. Thus E_L=2 and C_b<=2. Both mixed disks need two crossing flags, hence C_b=2.

If A has both flats long it has no crossing, and then C=2 but W_T=4 and the total T interval count 7 odd. If one flat per cap, W_T=3, A's true long root is the sole flat on its full side, and TFL precludes crossing there (L>2). Thus A is a mixed annulus with one singleton flat per cap. Both actual crosses are unit (A's short flat has no cross), on different triangle sides (L>2). The two residuals L-1 pair, and the third triangle side self-pairs at its genuine midpoint root. This is the only surviving two-tip-group W=4 profile.

For W=4 with three mixed tip groups, h=2 (f=0) is impossible because at least two mixed disks are needed. If h=1 and w(A)=4 (no tip flats), then either A chi=0, giving p(A)=2 too few roots, or A chi=-1 and all three tip disks (sum chi=2); then six distinct cross blocks are required at the three sole T tips, whereas E_L<=4 and CB<=5. Other W=4 three-group profiles remain. We do not claim W=4 is completely classified here.

### 7.2 W=6

All three tip groups are disks (1,3) with even w, all tip-free chi=0. Each w=0 disk has just one long vertex, its triangle tip, and three short tips, hence SCV requires two compressed cross flags there. The corresponding two blocks are distinct, and blocks at distinct triangle tips are distinct, because a length<=1 block cannot touch two long tips.

h=0 DFA_min. h=3 gives f=0 impossible. h=2 either has two regular components and one tip disk w=2 (the other two w=0), or one w=4 and one w=2 tip-free component with all tip disks w=0. In the first case four blocks are needed from the two zero-flat disks, but E_L<=2 and CB<=2. In the second case six blocks needed but E_L<=4 and CB<=5. Hence h=2 impossible.

For h=1, if A has w=6 then all tip disks w=0. Six blocks are needed, one at each end of each triangle full side. Since L>3, each side with both ends crossed needs at least two exceptional long flats: with zero or one such flat the whole side would be covered by at most two blocks of length<=1. So all six exceptional flats must be long, all in A. But A has no short vertex and cannot be a crossing endpoint. Every long block needs at least one flat endpoint, contradiction.

For h=1 with w(A)=4, one tip disk has w=2, other two w=0. If all six flats are long, then A has no short vertex and every block must end at one of the two exceptional tip flats (at most four flags total). At least four blocks are needed at the two zero-flat disk tips. Thus C=4 exactly, but the short cap has nine whole intervals, odd. Hence at least one flat must be short. Other such allocations not excluded.

For h=1 with w(A)=2, the tip-flat total is4. If all four lie in one tip disk Y, the other two disks X,Z each have two forced crossing blocks at their triangle tip. On the side between those two tips, both ends are crossed, requiring at least two exceptional long flats; each of the other two sides needs at least one, since a whole side cannot cross. Thus E_L>=4, and all four exceptional flats are long. They are distributed exactly 2,1,1 among those three sides. None can be fully crossed (at most three blocks of length<=1 per side, L>3). The four required blocks at the two tips consume all possible cross transitions; there is no additional block. Explicitly on the side between the tips there are two unit crosses and a noncross middle; on the two remaining sides one unit cross and a noncross residual. Short blocks are full short sides, as there are no short exceptional flats. C_b=4, and the noncross long block lengths are L-2,L-1,L-1.

If A has a crossing join, actual C=5 and W_short=1, so short interval count10 even contradicts C odd. If A has no crossing, C=4; short-side parity forces one short flat of A. Thus A is a mixed annulus, with both flats singleton. Its long flat lies inside one of the three noncross long blocks and self-pairs the two resulting intervals. The other two blocks pair equal, so A must split the length L-2 middle block between the forced tips into two equal parts. This exact residual order may be useful: two long end unit crosses around a central midpoint singleton, and one unit cross on each other side, all four exceptional flats belonging to Y. It is not claimed impossible. If the four tip flats are divided as two and two between two mixed disks, that case also remains.

Consequently W=6 necessarily h=1, with w(A)=2 or4; the w=4 case must have a short flat, and the w=2 single-four-flat allocation has the preceding specific order. This substantially reduces W=6 without assigning an unproved unique triangle owner at a shared triangle tip.

## 8. Hexagon–octagon: low-W terminal reductions

Here G=4, W=0,2,4,6, sum chi=1+W/2. Tip units t=3i,v=4j, sums i=j=2, delta=i-j, w=j mod2. Thus each octagon half group has odd w, a full octagon group even w. L>1, L!=2. gcd2 DFA_min. As before HSTAR and HPAIR apply.

### 8.1 W=0

All eight octagon tips in one group (j even), no crosses. If pure in tips, all components pure-cap, disconnected. If mixed with all H tips, sole group must be a mixed disk, impossible. If mixed with H3, the other pure H3 disk is required by sum chi=1; HSTAR excludes since all H sides whole. Thus W=0 impossible.

### 8.2 W=2

Sum chi=2. If h=1, f=0; octagon all eight tips in one group, no crosses. A mixed-tip group would leave at most one pure disk, insufficient. Thus all tip groups pure, connectivity requires the tip-free component mixed (one flat per cap), contradicting even no-cross parity. If h=0 and g0=2, all disks, DFA_min.

With h=0,g0=3 the group partitions are exactly:
 A: H3,H3,O8;
 B: H6,O4,O4;
 C: (H3,O4), H3, O4.
For A, each w even and one group w=2; two disks and one chi-zero component. The same endpoint argument as §4.2 shows no cross: one pure group with two flats is the only possible mixed-in-vertices group, and a cross must either require two distinct short flats but a long tip-to-tip interval, or two long flats in the short group with at most one cross and even W_H. Thus unique nondisk connects caps and has both flats opposite its tips. If it is H-tip, HSTAR excludes the other pure H3 disk with all intervals whole. If it is O8-tip, both H disks w=0, its two H flats are true roots on opposite sides, same H boundary of mixed annulus. PARHEX applies. This is the residual A.

For B, both O half groups w=1, H group w=0. No cross touches a long tip. If both flats are long, their full sides must be distinct (whole-long-side parity), so no inner interval can cross. With one long flat the whole-long-side parity fails; with zero no cross. In no-cross if both flats long then both O groups mixed nondisks, at most one disk, contradicting sum chi=2. If both short, disconnected. Hence B impossible.

For C, the mixed tip group and pure O half group each w=1, pure H3 w=0. If W_H=0, no cross, mixed tip group nondisk, pure H3 disk required by sum chi=2, HSTAR. W_H=1 impossible. W_H=2: both long flats on distinct sides; all short intervals whole. Each split side has two intervals; both cannot cross since L!=2. Thus C=0 or2 by parity. If C=2, one unit cross at each flat. The pure O half group has only one long vertex. A cross at it gives a mixed endpoint circuit, whose two flags must both cross by SCV (even if nondisk). But it has only one crossing flag. Contradiction. If C=0 both the mixed-tip group and the O half group with long flat are nondisks, impossible with sum chi=2. This excludes C.

If g0=4, all pure half groups, O halves w=1 each, H halves w=0. The same no-cross argument as B applies. W_H=0 disconnects, W_H=1 impossible. W_H=2 means both O groups meet both caps, hence nondisks. Sum chi=2 forces both H disks and both mixed components chi=0. H roots are precisely the two O-group long flats, genuine open roots on opposite sides, each singleton of a different mixed annulus. HPAIR excludes.

Thus the only W=2 residual is two pure H3 disks w=0 and one mixed O8-tip annulus w=2 with both flats long, PARHEX.

### 8.3 W=4: additional full subclasses

Sum chi=3, g0=3 or4. g0=3,h=0 all disks, DFA_min.

For g0=3,h=2, f=0, hence O8 one group, two H3 groups (all pure tip groups are required since no-cross and three disks), all w=0. Both H roots must be supplied by the two tip-free components, each p=1, and 2ANN excludes.

For g0=3,h=1 and O8 one group, the three tip groups are H3,H3,O8 and all disks. If A has w=2, the other two flats lie in one group. If H-tip, no cross as in §4.3 and A must be a mixed annulus, W_H=3 odd. If O-tip, no-cross would give W_H=1 odd, and a cross is excluded by INNER2. If A has w=4 and tip groups w=0, its p=2 supplies both genuine H roots. A cross would require two long and two short flats in A, the two H flats being opposite roots, so no cross. Thus A mixed annulus with two flats per cap by parity, and PARHEX on H remains.

For g0=3,h=1 with two O half units in distinct groups, both groups have w=1, A w=2. If tip partition pure H6,O4,O4, no long tip can cross; at most one compressed block between the two O-group long flats, but SCV at either sole long vertex of a mixed circuit requires two crossing flags there. Hence no cross; both O disks are pure-cap (flats short), A must meet both caps, W_H=1 odd. This excludes the pure partition. The other partition (H3,O4), H3, O4, with one exceptional flat in each O-bearing disk, remains in part; no all-profile exclusion is claimed.

For g0=4,h=1, all pure half groups; A w=2, each O group w=1, H groups w=0. Same argument: no long tips cross, a compressed cross between the two exceptional long flats would be the only possible block and each endpoint at a sole long vertex of its component would require both flags crossing. So no cross. If both O flats short, connectivity requires mixed A and W_H=1 odd. If both long, both O components nondisks, at most two disks, contradicting sum chi=3. If one long one short, the mixed O group is nondisk, the three other tip groups disks, and A chi=0. Even W_H requires A to have one long flat, one short. The two long roots are forced (both H disks p=0), opposite sides, singleton long circuits in two distinct mixed annuli. HPAIR excludes. This closes all g0=4,h=1 cases. g0=4,h=0 with extra tip flats remains.

### 8.4 W=6

All four pure half-tip groups are disks, every tip-free chi=0. h=0 DFA_min. h=2 forces O halves one flat each, H disks w=0, both tip-free components w=2. The same SCV argument as §8.3 excludes crosses. Both O flats short because the disks must be pure-cap in no-cross. Both H roots supplied by the two tip-free components, p=1 each; 2ANN excludes. h>=3 violates the two mandatory odd tip flats. h=1, w=2 or4, remains.

Thus (6,8) is still unresolved, with W=0 excluded, W=2 reduced exactly to one profile, and the stated W=4,6 exclusions.

## 9. Square–decagon: direct use of the four-right-angle lemma

Here use R3 §3 with j=2, square side a=sqrt(A_10), oct/decagon level notation replaced by the short decagon with unit side. The R3 exact ledger is

    t=5i, v=2s, sum i=sum s=2,
    p=2i+(3s+w)/2-chi, q=3i+(s+w)/2-chi,
    w=s mod2, sumchi=1+W/2, W even<=6,
    beta_tot<=2.

DFA_min excludes beta=0. R3 already reduces beta=2 to two no-cross mixed-annulus profiles W=4 and W=6, each with two simple opposite open square roots, no square tip split, each root in its own singleton annular square boundary.

### 9.1 The W=4, beta=2 profile is impossible

In this profile all four square tips are in one pure disk without flat, square resource q=0, opposite resource p=2. The two opposite square roots are singletons. Their adjacent intervals pair to each other and are halves of their respective sides, lengths a/2. The remaining two full sides pair, length a. Thus the actual four-tip disk circuit alternates two links length a and two links whose sum is a (both a/2). Precisely the hypothesis of R6 §5.2's four-right-angle lemma holds.

For the equal-area decagon circumradius R0,

    a^2/R0^2=5 sin(pi/5)> (8/5)^2.

For example sin(pi/5)=sqrt(10-2sqrt(5))/4>11/20, using sqrt(5)<9/4, hence 5 sin(pi/5)>11/4>64/25. Therefore the forced four-way cross or two T's cannot fit the decagon circumdisk. This closes beta=2, W=4, including all reflection signs.

We do not apply this to the W=6 beta=2 profile: its two pure square half-tip disks each have an added flat, and the resulting T stem and bar lengths need not equal a and a. R3's W=6 structure remains open.

### 9.2 W=0 profile

No cross, no flats. All square tips split by SQARC, so q>=v in each component. By w=s mod2, all four square tips lie in one group. If it is pure square, q=1-chi<=? more explicitly q=1-chi>=4 requires chi<=-3, and at most two pure decagon groups can contribute +2 to chi. This contradicts sumchi=1. If the square group also contains all decagon tips, sole component mixed cannot supply chi=1. Thus the square group contains five decagon tips, leaving one pure half-decagon group. The mixed component is nondisk, sumchi=1 forces a mixed annulus and a pure half-decagon disk. Resources respectively (p,q)=(5,4) and (1,2); their w=0. In particular all square resource outside the pure decagon disk is exactly the four split square tips. The two units in the pure decagon disk are internal square branch resource. This is a specific residual, not eliminated by the four-right-angle lemma (the opposite angles here are 144 degrees, not right angles).

The remaining beta=1 profiles and W=6 beta=2 are not all excluded. No new numerical lower bound d(4,10)>=5 is asserted.

## 10. Square–octagon W=2: endpoint paths and the exact remaining preserving regime

Use R2 OCT, R3 OCTB and R6 §§5.3–5.5. Normalize octagon side1, square side a=sqrt(2(1+sqrt(2))). For a tip-bearing component:

    t=2i, v square tips, r=(i+v)/2,
    sum i=sum v=sum r=4,
    p=(3r+w)/2-chi, q=(r+w)/2+i-chi,
    w=r mod2, W=0,2,4,6,8, sum chi=W/2.
    
At W=2 the Euler sum is1. At W=2 with no cross and W_square=2, W_octagon=0, R6 O2NC excludes. With crosses R6 forces W_square=2, W_octagon=0, two distinct split square sides with one unit crossing from each and two residuals of length a-1 paired; the other two full square sides pair. The remaining six whole octagon sides pair within octagon. No tip-free component, g0=2 or3 (g0=1 disk-only excluded), beta=g0-1. We first address the other disconnected allocation, then give a sharper exact connected analysis.

### 10.1 Disconnected, W_square=0, W_octagon=2

All square sides whole, all four square tips split by SQARC, q>=v. A disk must be pure-cap. No pure square disk can exist: for two square tips w odd (but no square flat exists), for four square tips q=1-chi=0 in a disk with w=0, contrary to q>=4. Thus there is a pure octagon disk. If it has all eight octagon tips (i=4,r=2,w even) then q=(2+w)/2+4-1>=4, leaving at most two units for the four split square tips elsewhere. Impossible.

So there is a pure octagon disk P with four tips (i=2,v=0,r=1) and one octagon flat, p=1,q=2. Its two square resource units are internal branch resource. Outside P exactly four square units remain, all needed at split square tips, hence for each remaining component q=v. Its formula gives

    chi=(5i-3v+2w)/4.

The remaining totals are i=2, v=4, w=1. No further pure octagon component: with v=0 a positive i is even, i>=2, giving chi>1. Every pure square group has strictly negative chi by the formula (v=2 or4, w<=1). Every mixed group has chi<=0. There are no tip-free components because only one flat remains. The remaining Euler sum is zero, so all remaining groups have chi=0 and none pure-square. Two mixed groups would each have i=1 and v odd, so one has v=1; its formula gives positive chi, impossible. Thus exactly one mixed annulus A contains all remaining tips and flat. The exact profile is

       P: 4 octagon tips, 0 square tips, 1 octagon flat, disk, (p,q)=(1,2)
       A: 4 octagon tips, 4 square tips, 1 octagon flat, annulus, (p,q)=(5,4).

This closes all other resource partitions in this allocation. It does not assume P's flat is a true root: p=1 could instead be used at a split octagon tip or an internal branch; an added cut need not consume that same level resource.

The two octagon flats F,G lie on distinct full sides, since otherwise seven whole sides could not pair. Each is in a different octagon endpoint circuit (one disk P, one octagon boundary of A). Their four proper intervals either self-pair on their sides or pair in parallel between those sides. A self-pair reversing order would create a singleton flat, impossible in either circuit (each has four tips). A self-pair preserving order identifies both adjacent tips with that flat. For parallel pairs, F cannot match G; hence both tips of each split side are in the OTHER flat's class. These are precise necessary endpoint conditions.

**Further exclusion if square cap subgroup preserves.** With one mixed annulus and two components of N, GENRANK gives h_new=0. Choose the octagon cap as reference; its visible same-cap linear transports lie in a totally real cyclotomic direction field. The square cap's subgroup, assumed preserving, consists of rational-angle rotations in its own reference frame. Transport to the octagon frame by the connecting annulus path conjugates rotations only to themselves or their inverses, regardless of the unknown connector axis. The two based cap subgroups generate the owner free group; thus all relative owner linear matrices lie in a totally real field K containing both unit reference direction sets. The octagon directions are fixed in this frame, its subdivisions are collinear unknowns. Every square interval is a whole side, so the unaligned whole-side DFA of R2 §2.4 applies with square scale/orientation two real variables x,y (the second reference polygon has no unknown fractions). All complements are disks/annulus, so HD area separation applies as stated in DFA_ext. The square side scale squared 2(1+sqrt(2)) has a negative conjugate; the unaligned scale-line argument is a contradiction. This does not require the octagon subgroup to preserve. The reverse situation with reflecting square subgroup and unknown octagon fractions is not silently covered by this proof.

Thus the only remaining disconnected W=2 type has the exact P,A inventory above and a reflecting square cap subgroup. The mixed-axis case is unresolved.

### 10.2 Connected W=2 with the two same-square pairs reversing endpoint order

We distinguish the square pair endpoint order in the chosen directed cap cyclic order. Reversed order means preserving exterior isometry by R1's convention. We make NO assumption on the octagon pair bits or the two cross bits in the following path argument. It is sufficient that the residual pair and the full-square-side pair both reverse endpoint order.

Remove the paired cross links temporarily, keeping the within-square links at endpoints of the residual and full pairs. The square has six refined vertices, four cross flags. Its link graph consists of two open paths (possibly one vertex with two missing flags) and perhaps closed endpoint circuits. After reattaching the octagon paths by the cross flags, each of the two open square paths belongs to a mixed endpoint circuit. They may end up in one circuit or two. Any closed square circuit is already a pure-square actual endpoint circuit.

Every complement in this W=2 profile must contain at least one square refined vertex. Indeed if it had none it would be pure octagon with w=0, ANGLE and w parity forcing all eight octagon tips there. But the two distinct octagon cross edges have endpoints in mixed circuits, a contradiction. There are no tip-free components here. Thus the square paths/circuits supply every complement; we may count components without equating the two boundaries of an annulus.

The possible tip-group r partitions are:
- g0=2: (2,2) if both flats in one component, or (1,3) if in distinct components;
- g0=3: (2,1,1), with the two flats in the two r=1 components.
These follow from sum r=4, w=r mod2, W=2.

**Opposite split square sides.** Label square tips 0,1,2,3 in directed order, split sides 0--1 and 2--3 with flats F,G. A unit interval may be first or last on its side. Up to interchange and reversing labels, the two positions are either both first, or first/last. Directly following the reverse-order residual and full pairs gives:
- both first: two paths, each with two tips and one flat, e.g. {0,3,G} and {F,1,2} up to cyclic relabeling (the actual order of the paths is immaterial here); no closed circuit;
- first/last: one path containing all four tips, no flat; the other path contains just F,G; no closed circuit.
For an explicit check using sides 0--F--1 and 2--G--3, in the both-first case the residual links are F~3, 1~G and full links 1~0,2~3. The paths are 0--1--G and F--3--2, so indeed each contains two tips and one flat. In the first/last case residual links F~G and 1~2 give paths 0--1--2--3 and F--G.

Since every component needs a square vertex, g0<=2. g0>=2, so the two open paths belong to distinct components. Each must meet octagon tips through its cross flags. In the first case each component has v=2,w=1, with r partition (1,3). The r=1 component has i=2r-v=0, contrary to its meeting octagon tips. In the second case both flats in one component, partition (2,2). The component with v=4,w=0 has i=0, same contradiction. Hence opposite split sides impossible under the two reversed same-square pairs.

**Adjacent split square sides.** Label split sides 0--F--1 and 1--G--2, full sides 2--3 and 3--0. Their reversed full-side pairing always gives 2~0 and singleton 3. Follow the reversed residual pair. The following small path table is just these two link rules on the six square vertices, not a matching enumeration of the octagon or the original pieces. Denote the first or last unit occurrence on each split side by f or l. The table gives each open path's (v,w), and the pure-square closed circuits.

    unit positions     open paths (v,w)        closed circuits (v,w)
    f,f or l,l         (2,1), (1,1)            (1,0)
    f,l                (2,0), (0,2)            (1,0), (1,0)
    l,f                (0,2), (1,0)            (2,0), (1,0)

Verification: for f,f the residual links are F~2,1~G, giving paths 0--2--F and 1--G plus singleton 3; l,l reverses the analogous labels. For f,l residual links F~G,1~1, paths 0--2 and F--G, singleton 1 and3. For l,f residual links 0~2,F~G, the full-pair 0~2 closes that pure two-tip circuit, and the two open paths are F--G and isolated tip1 (its two flags both cross); singleton3 remains. This accounts for all four local positions without choosing the octagon matching.

A singleton square tip cannot be a disk by ANGLE. A pure two-square-tip circuit without flat also cannot be a disk (OCT requires w=r=1 mod2). In the f,l and l,f cases both flats lie in one open path, so g0=2, r=(2,2); there is just one nondisk, chi=0, and it has at most two boundary circuits. Both pure-square closed circuits must lie in that nondisk; they exhaust its possible circuits, with no octagon vertex. Their total v is 2 or3, w=0. This violates OCT parity or ANGLE. Both cases excluded.

In f,f or l,l denote the open paths by X=(2,1), Y=(1,1), singleton Z=(1,0). If both open paths belong to the same component then both flats are in it, g0=2, r=(2,2). That component cannot also contain Z, for then no square vertex remains for the other component. It has v=3,w=2, hence i=1, t=2. But both distinct whole octagon cross sides have all their endpoints in it, at least three distinct octagon tips, contradiction.

Thus X,Y belong to distinct components. If g0=3, each of X,Y must be an r=1 group; X has v=2 so i=0, incompatible with its cross flags. If g0=2, Z belongs to either X or Y's component. If Z joins Y, both components have v=2,w=1, and one has r=1, again impossible. Therefore Z joins X. Its v=3,w=1 forces r=3,i=3; Y has r=1,i=1. Z is a separate pure singleton circuit, so its component is nondisk, and Y's component is disk. The nondisk has chi=0 and at least two circuits, hence is an annulus with exactly the X mixed circuit and singleton Z.

The single remaining inventory is

       square split sides adjacent, same unit positions f,f or l,l;
       disk: t=2, v=1, w=1, r=1, p=q=1;
       annulus: t=6, v=3, w=1, r=3, p=q=5;
       one annulus boundary is the singleton square tip between the two full sides,
       the other is the mixed X circuit.

The unit octagon edge matched to the disk's cross interval has its two adjacent octagon tips in the disk. In particular the disk's two octagon tips are adjacent. Its remaining octagon flags have to connect via the same-cap pairs to complete that circuit. These are necessary constraints on the actual endpoint diagrams. No assertion of geometric realizability.

At the singleton square tip the full-side return maps two perpendicular square sides with reversed order, giving nonidentity quarter-turn linear holonomy. Its other annulus boundary is conjugate inverse (possibly with determinant twist) and also nonidentity. If ALL exterior returns preserve, c=3, r_nonid=2, epsilon=0 and

    dim_C H = e-2-c+r_nonid = 7-2-3+2=4.

This is the exact higher-dimensional regime left after R6 O2HP, not a two-dimensional plane. In particular the trivial exterior rotation-character case is now excluded without any additional field assumption. A dimension-two norm argument cannot dispose of the remaining dimension-four space. This also confirms why using only that norm would not close W=2.

The proof in §10.2 allows arbitrary reflection signs on the octagon internal pairs and the two crossing pairs. What remains with reflecting returns, beyond this profile, includes systems where at least one of the two square internal pairs preserves endpoint order (hence reverses the isometry orientation). Those have not been fully analyzed here.

### 10.3 W=0 square matching restriction

Use the inherited R2/R3 W=0 result: no cross, either one mixed annulus or two mixed annuli. In the two-annulus case each has i=v=2, so each square boundary circuit contains exactly two square tips. All four tips split, all sides whole.

There are only the opposite-side pairing or two adjacent pairs, up to square rotation/reflection. For two adjacent pairs, a reversed-order pair produces a singleton common square tip. If both pairs reverse, the circuit sizes are 1,1,2; if exactly one reverses, sizes 1,3; if neither reverses (both reflecting returns), one circuit of size4. For opposite pairs, if both orders reverse there is one circuit of size4, and with exactly one reversed order still one circuit of size4. If both orders preserve there are two size-two circuits (opposite tips identified). These facts follow immediately by identifying the two paired endpoint flags for each of the four sides; no octagon matching is involved.

Therefore:
- Two mixed annuli require opposite square side pairs, both preserving endpoint order, hence both reflecting returns. Their linear reflection axes are perpendicular (opposite directed square tangents are sent to one another), and the two square size-two boundary circuits have half-turn linear holonomy. Each annulus's octagon boundary must also have half-turn holonomy by conjugacy.
- One mixed annulus, with a reflecting square subgroup as required by the residual R2 W=0 case, has either two adjacent reflecting return pairs (the linear reflection axes agree), or opposite pairs with exactly one reflecting pair and one orientation-preserving translation pair. The all-preserving opposite-pair case was already excluded in R2 for one annulus when at least one cap subgroup preserves.

This is a restriction on the actual linear image and square boundary words. The unknown relative axes between the two caps are not determined by it. No complete W=0 exclusion.

### 10.4 W=4,6,8

The fixed OCTB bounds and prior partial exclusions remain in force, but no new general exclusion of these three W values was completed in this round. The W=2 result above depends on there being precisely two square same-cap pairs and two cross pairs of unit length; higher W need not have that structure.

Thus even using the exact independent upper witness UP8, the present interval remains

    4<=d(4,8)<=5.

## 11. Updated classification and numerical results

New complete exclusion set EX07={(3,10)}. Combining TD with the pinned R6 C17 and R5 CLASS3 gives the paper candidate theorem

    D4 subset C16
       = {(3,4),(3,5),(3,6),(3,7),(3,8),(3,9)}
         union {(4,5),(4,6),(4,7),(4,8),(4,10)}
         union {(5,6),(5,10)}
         union {(6,7),(6,8),(6,10)}.

The old 17 candidates and this round's actual status are:

| Pair | Status after R7 | Lower | Upper (inherited unless stated) |
|---|---|---:|---:|
| (3,4) | exact inherited Dudeney minimum | 4 | 4 |
| (3,5) | unresolved; no new terminal exclusion | 4 | 6 |
| (3,6) | unresolved; no new four-piece terminal exclusion | 4 | 5 |
| (3,7) | partial exclusions §6 | 4 | 8 |
| (3,8) | unresolved; no new terminal exclusion | 4 | 7 |
| (3,9) | partial exclusions §7 | 4 | 8 |
| (3,10) | completely excluded at four pieces by TD | 5 | 7 |
| (4,5) | unresolved; no new terminal exclusion | 4 | 6 |
| (4,6) | unresolved; no new four-piece terminal exclusion | 4 | 5 |
| (4,7) | unresolved; no new terminal exclusion | 4 | 7 |
| (4,8) | partial W=2 and W=0 restrictions §10 | 4 | 5 (R6 exact independent witness) |
| (4,10) | partial W=4 rank-two exclusion §9 | 4 | 7 |
| (5,6) | unresolved; no new terminal exclusion | 4 | 7 |
| (5,10) | unresolved; no new terminal exclusion | 4 | 9 |
| (6,7) | W=1 excluded, W=3 two residual kinds, W=5 reduced §5 | 4 | 8 |
| (6,8) | W=0 excluded, W=2 one residual profile, W=4,6 partial §8 | 4 | 7 |
| (6,10) | W=0 excluded, W=2,4 each one residual profile §4 | 4 | 8 |

The upper numbers other than Dudeney and R6 UP8 are inherited catalogue bounds, not freshly reconstructed witnesses. A110000 gains the new numeric lower d(3,10)>=5, retaining R6 d(3,12)>=5 and earlier bounds. A110312 has no numeric lower/upper improvement this round. The other hexagon and pentagon pair lower numbers do not change merely because partial regimes were excluded. No additional exact minimum or exact construction. The unit-gap questions (3,6),(4,6),(4,8),(4,12),(6,12) retain [4,5],[4,5],[4,5],[5,6],[5,6] respectively. No five-piece dodecagon exclusion is asserted.

## 12. Verification and specific open obstacles

The new proof TD is a complete small-case argument from the inherited Jordan interface: the W=3 and W=5 integer flat budgets, true open root capacities, actual SCV/TFL/CB flag incidences, and a strict diameter inequality on the last physical interval. It does not assume all four triangle owners have exclusive tips. The partial hexagon deductions rely on HSTAR (finite endpoint/length tracing adapted from R5), the elementary HPAIR parity of four full edges, and actual distinct annulus boundary circuits. In particular the parallel-root profiles use PARHEX rather than identifying the two annulus boundaries. The octagon path table follows just two square same-cap pairs and uses actual components and their Euler counts; it does not enumerate all external matchings or infer orientability of the original owner system from its visible returns.

The main unresolved concrete obstructions are:
1. The parallel opposite-root hexagon profiles of §4, also appearing in §§5 and8. Two distinct internal 120-degree tripods with two full arms each and complementary third lengths are forced. Need a rigorous simultaneous embedding/physical ownership obstruction or a group/area argument. Exploration of this packing question was inconclusive; there is no theorem here that two such tripods never fit a disk.
2. Triangle/heptagon and triangle/nonagon profiles where one tip-free component supplies additional cuts and the fourth triangle owner may share a tip. The precise root positions and cross orders of §§6–7 narrow several cases but do not exclude all.
3. Square/decagon rank-two W=6, whose T stem/bar lengths are not uniformly a and a, plus beta=1.
4. Octagon W=2: the disconnected mixed annulus with reflecting square subgroup; connected adjacent-side disk/annulus profile with quarter-turn boundary and four-dimensional complex quotient in the preserving regime; square internal reflecting pairs not covered by the reverse-order path table. W=0 mixed axes and W>=4 remain.
5. The first new nontrivial exact minimum remains unproved.

The two local square position patterns and the hexagon opposite-side parity were checked through small endpoint graph calculations during discovery; the manuscript supplies the direct paths and parity proof. No generated large matching list is a premise. Exact inequalities used finite rational trigonometric bounds or closed radical formulas. The proof dependencies are the pinned paper lemmas, especially R1 geometric supply, R2 SCV/TFL/DFA, R3 CB and equality resources, R5's finite corner/length tracing, R6 SM1/SM2 and four-right-angle lemma. No independent re-audit of the complete prior proofs or Lean kernel check is claimed. This round deliberately spends research effort on the lower-bound terminal structures rather than a construction search. The main achieved classification change is one complete pair, not seven and not all sixteen. Only the new ROUND-07.md is added to the independent research branch.
