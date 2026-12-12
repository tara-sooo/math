# Round 02 — Cross-forest capacity, pentagon/decagon exclusion, and boundary-local Witt theory

2026-12-12 JST. Independent paper research on `research/regular-polygon-dissection-theory`.

## 0. Main results

The model remains equal-area regular polygons, arbitrary finite closed Jordan disks with exact covers and disjoint ambient interiors, arbitrary Euclidean isometries including reflection, and no null-boundary-area, smoothness, rectifiability or synchronized finite internal subdivision assumption. The new arguments use the fixed finite exterior interface. They do not assume polygonalization.

**New unconditional numerical lower bound (relative to the pinned paper interface):**

    d(5,10) >= 5.                                     (PD10)

This removes one of the twelve previously unresolved four-piece pairs. Together with Bounds R09's complete three-piece classification and C13 restriction, the four-piece candidate set is now contained in

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

Dudeney is the known member; eleven other pairs remain unresolved. The inherited upper bound for (5,10) is 9, not independently reconstructed here. No new exact minimum is established.

**New all-k cross-forest theorem (CF):** for irrational equal-area side-length ratio, the number of compressed crossing blocks is at most the total number of exceptional flats. The exact slack decomposes into cycle rank, number of partially crossed side vertices, and unused flat capacity. This is stronger than the previous bound that depended only on long flats. It gives

    d(m,n) >= 1 + ceil((m+n-G-E)/4)                  (ICG)

with E=gcd(m,2)+gcd(n,2), G=max(gcd(m,n),E), and a further weighted mixed/pure-tip bound (WCG). In particular

    d(m,2m) >= m/2+2       for even m>=14,
    d(m,2m) >= (m+3)/2     for odd m>=7.             (DOUBLE)

The proof uses CF, elementary tip consumption, and (for the even case at equality) disk-only DFA; no finite matching enumeration.

**Witt theorem (BWT):** the real rank-two area form of *any* closed surface with an orthogonal local system of determinant character equal to the orientation character is hyperbolic, over its real coefficient field. This is stronger than OWL's Witt conclusion (not its assertion about the actual owner Lagrangian). For arbitrary compact surfaces the Witt class can be computed from an oriented planar core, with all handles and crosscaps contributing zero to the Witt class. The explicit nonzero block for a pair of pants is a scaled binary norm form, with a rational expression in boundary rotations. This gives a signed extension of GI to higher-rank complements.

A consequential negative result: when all complements are disks, annuli or Möbius bands, the exterior Witt form is automatically hyperbolic over the visible real field as soon as the boundary holonomies can be filled by those complements with the prescribed orientation signs. In particular **the connected square/octagon W=2 residual cannot be eliminated by a further determinant square-class or local Witt invariant of the whole exterior form alone**, once the annular boundary holonomies have passed their existing conjugacy test. The actual affine-period Lagrangian still imposes additional restrictions. No octagon minimum is claimed.

**Additional concrete reductions:** the two-nondisk triangle/nonagon W=4 residual of Bounds R09 §7.4 is impossible by the endpoint-type balance principle (ETB); the remaining W=4 all-long-flat regime is further restricted. A weighted orbit Hall theorem (WOH) gives an independent obstruction even for the triangle/hexagon pair, which lacks a negative real scale-square conjugate: no dissection between these two polygons, with any number of pieces, can have a common fixed point of all relative owner motions.

All results are paper proofs relative to specified earlier paper results, not Lean verification or independent referee certification. No new upper witness, no claim of literature priority.

## 1. Pinned inputs

- [Theory R1](https://github.com/tara-sooo/math/blob/4e15ef0f306bcb8f51d4325d851b29495db29c1e/research/regular-polygon-dissection-theory/ROUND-01.md), blob 0a009124a338fd5713dfaeb65f543f3b8befc6ab. OWL, CUT, REL, PDIM, FVG, GI, OHC.
- [Bounds R9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md), blob 19b6ece6036eee42c310271e043b4d0d9eba17cb. §§3,5,7,9,12,13 are particularly relevant.
- [Construction R3](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-03.md), blob c6b9cc0f556d9f65f2c9ccf6469e4e773a35370e. MFPROP and precise fixed-motion scope.
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds), at the same immutable pin. In particular R1 §§1–2,7 (arbitrary-Jordan exterior interface, ANGLE/EULER, local-coefficient form), R2 §§2,3,10 (DFA_ext, no ratio 2, defect dimension), R3 §§1,6 (CB, CG, RSKR/RHKR), R6 §§2,3,5 (small exception and octagon reductions), R7 §§1,7–10, R8 §7 (actual residual profiles). CLASS3 is the inherited R5 result.
- [Direct Dudeney shortening](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening). The finite HD/area and endpoint interface, already incorporated in the fixed bounds.
- [Curved/polygonal equivalence](https://github.com/tara-sooo/math/tree/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence). No unproved equivalence is used.

The three user-specified files were retrieved at their exact commits and the blob IDs checked. The theory branch head was exactly Theory R1 before this round. Earlier bounds files were read selectively for the statements and actual residual conditions used, not comprehensively re-audited.

## 2. CF: an irrational cross-forest capacity theorem

### 2.1 Definitions and exact combinatorial identity

Use R3 §1's compressed crossing blocks. Normalize the short full side length to 1 and the long to L>1. A regular flat for this compression is a flat of a tip-free complement with exactly two flats. All other flats are exceptional. Write E_L,E_S for the respective exceptional flat counts, E_x=E_L+E_S. (E_x is not the pure-tip capacity E below.)

By R3 CB/TFL, the crossing intervals through regular flats merge into blocks, of equal positive length in the two caps and of length at most 1. On either cap partition each full side at its exceptional flats, retaining the genuine tips as endpoints. Every block is exactly one of the resulting segments on each of its sides. Indeed at a regular flat with crossing status, both incident intervals cross, their partners are adjacent at the opposite regular flat, and neither is exceptional. A block cannot pass an exceptional flat on either cap. The same argument shows that on every segment the crossing status is constant. Noncrossing segments need not be given any compressed congruence word; only their lengths and positions are used.

Construct a finite bipartite multigraph B:
- vertices are full sides on either cap with at least one crossing block;
- edges are the compressed crossing blocks, joining their two full sides;
- a vertex is called full if every segment of its side crosses, partial otherwise.

Let C_b be the number of edges, V the number of vertices, c the number of connected components, F_c the number of full vertices, P_c=V-F_c the number of partial vertices, and b_1=C_b-V+c the graph's cycle rank. Isolated inactive full sides are omitted. If there are no crosses all these counts are zero.

At each active side s, write d_s for its crossing degree, r_s for the number of exceptional flats on it. The number of segments is r_s+1. If s is full then r_s=d_s-1. If partial then r_s>=d_s. Define slack

    z=E_x-(2 C_b-F_c) >=0.

Explicitly z counts all exceptional flats on inactive sides and, on each partial active side, the number of noncrossing segments minus one. Hence the identity

    E_x-C_b=b_1+P_c-c+z.                            (CF-ID)

This identity is true without an irrationality hypothesis, but P_c-c need not then be nonnegative.

Assume L is irrational. If one component consisted entirely of full vertices, every length on every participating side would be counted exactly once among its incident edges, so

    L * (#long vertices) = #short vertices.

Both counts are positive integers, a contradiction. Thus every component has at least one partial vertex, P_c>=c. We conclude

    C_b <= E_x-b_1-(P_c-c) <= E_x <= W.             (CF)

The proof is purely a length conservation law, not a rank estimate that presumes the pieces polygonal. Equality C_b=E_x requires b_1=0, one partial vertex per component, and z=0. In particular each component is a tree rooted at its unique partial side. On that side there is exactly one noncrossing segment; all inactive sides have no exceptional flat.

The sharper one-sided inequality

    F_L <= E_S                                      (CF-L)

also holds, where F_L counts fully crossed long sides. To see it, remove the degree-one whole short sides from the crossing graph restricted to full long sides; retain short sides split at exceptional flats incident to those long sides. Every connected component of this restricted graph has an external segment at a retained short side: otherwise the sum of the full long lengths would be an integer sum of whole and fully used short sides. In a component with f long vertices and s split short vertices, the internal edges are at least f+s-1 and there is at least one external short segment. Thus the total segments on those short sides are at least f+s, so their exceptional flats are at least f. Every full long side has at least one split short neighbor, by irrationality, and summing proves CF-L. Equivalently, in the earlier CB estimate C_b<=E_L+F_L, each full long side consumes an additional unit of short-side flat capacity.

The proof of CF is also a useful direct restriction on proposed side-graph supports. In a forest equality profile, the sole noncrossing segment is determined by integer length conservation: its length is the residual of the integer counts of the two scales, with sign according to its cap. This includes profiles whose actual interval lengths are not assumed algebraic in advance.

### 2.2 Explicit all-k improvement

Let

    A=m+n, R=4(k-1), S_chi=sum_P chi(P),
    E=gcd(m,2)+gcd(n,2), G=max(gcd(m,n),E).

The inherited ANGLE/EULER/CB framework gives

    2 S_chi=A+W-R,   S_chi<=G,   W<=R-A+2G.

Each mixed disk has at least two cross flags, and the compression retains them; hence the number of mixed disks is at most C_b. Pure-cap disks consume at least a half polygon (or a whole odd polygon), so their number is at most E. Every other component has chi<=0. Therefore

    S_chi<=E+C_b<=E+W.

Rearrange: R>=A-2E-W, and combine with W<=R-A+2G, obtaining

    R>=A-G-E.
    d(m,n)>=1+ceil((m+n-G-E)/4).                    (ICG)

Compare R3 CG, R>=A-2G+(G-E)/(1+1/Q), Q=ceil(L)-1. ICG replaces the denominator by 1, and is strictly stronger in the unrounded expression whenever G>E. It is not asserted for rational L. The original CG remains useful in that case and CB can remain stronger for particular profiles with very small E_L.

A weighted variant is useful when almost all disks would have to be mixed. Let a_m=m/gcd(m,2), a_n=n/gcd(n,2). Let c_* be the minimum t+v over positive t<=m,v<=n satisfying 2t/m-2v/n integral; this is the minimum possible mixed-tip inventory under ANGLE. In a mixed disk with tips of only one cap but flats on the other, this c_* need not apply. To avoid that problem, we use the following corrected classification: count D_mix as disks containing tips of BOTH caps, and D_p as all other tip disks (including disks with opposite-cap flats). The latter have pure-tip inventory >=a_m or a_n. Every disk with both tip types is a mixed disk and uses at least two cross flags. Denote p,q the numbers of the latter pure-tip disks on the respective cap. Then

    S_chi<=D_mix+p+q<=W+p+q,
    A>=c_* D_mix+a_m p+a_n q.

Here p<=gcd(m,2), q<=gcd(n,2) by tip consumption; opposite-cap flats do not change this. In particular S_chi>=A-R-(p+q). Combining D_mix>=S_chi-p-q with the tip count yields

    c_* R >= (c_*-1)A+(a_m-2c_*)p+(a_n-2c_*)q.     (WCG-profile)

Consequently

    R >= (1-1/c_*) A
         - [gcd(m,2)(2c_*-a_m)_+
            +gcd(n,2)(2c_*-a_n)_+]/c_*.           (WCG)

This is an explicit integer-tip bound after division by 4 and rounding up for k-1. In particular if both a_m,a_n>=2c_* then R>=(1-1/c_*)A. No assumption that a mixed-in-vertices disk necessarily contains both types of tips is made in this argument.

### 2.3 The infinite family (m,2m)

For m>=3 the squared side-length ratio is

    L^2=2(1+sec(pi/m)).

For m=3 this is 6, hence L irrational. For m>=4 cos(pi/m) is irrational: 2 cos(pi/m) is an algebraic integer in the open interval (1,2), so if rational it would be an integer. Thus L^2, and a fortiori L, is irrational.

For m>=5 the mixed-tip condition is 2t-v=0 mod m, long t and short v. Every mixed-tip group has at least 3 tips; (1,2) attains this, so c_*=3. A pure-tip disk has >=m/2 tips for even m and >=m for odd m.

Even m>=14: suppose R<=2m. Put p for the total pure-tip disk count. From CF,

    S_chi<=W+p, S_chi>=3m-R-p>=m-p.

The total tip consumption is >=3(S_chi-p)+(m/2)p, even if some nondisk components have tips. Therefore

    3m >= 3m+(m/2-6)p.

Since m>12, p=0. Then W>=S_chi, and the two Euler bounds give R>=2m, W>=m, W<=R-m=m. Consequently R=2m, W=m, S_chi=m. The angle maximum G=m is attained, so all m tip groups are disks and use exactly (1,2) tips. Their w parity is odd, hence each consumes at least one flat. W=m leaves no tip-free complement. N is connected because the disks have both tip types. Disk-only DFA applies: the actual aligned rotation field is totally real, and L^2 has a negative real conjugate under the cyclotomic root substitution with exponent m-1 (coprime to 2m), sending cos(pi/m) to -cos(pi/m). Since 0<cos(pi/m)<1, the transformed squared scale is negative. The exponent substitution extends to the full real aligned cyclotomic field. This contradicts the existence of the dissection, proving R>2m and k>=m/2+2.

Odd m>=7: suppose R<=2m-2. Then S_chi>=m+2-p, and

    3m >= 3(S_chi-p)+m p >= 3m+6+(m-6)p,

impossible. Thus R>2m-2 and k>=(m+3)/2.

For the even family, the new bounds at m=14,20,100 are 9,12,52 respectively, compared with R3 CG bounds 7,9,42. These are improvements of the named general bounds, not claims of optimality. The asymptotic leading slope changes from 5/12 to 1/2. This uses no matching enumeration at all.

## 3. Application: complete four-piece exclusion for (5,10)

### 3.1 Common ledger and small arithmetic

Normalize decagon side to 1 and pentagon side to

    L=sqrt(2 sqrt(5)),  2<L<3,  L irrational.

The negative conjugate is the one in Bounds R9 §13. For k=4 write t,v for pentagon and decagon tip counts in a complementary component. Use

    2t-v=0 mod5, delta=(2t-v)/5,
    w=t+v-delta mod2,
    sum t=5, sum v=10,
    sum chi=(3+W)/2, W odd, 1<=W<=7.

G=5, every disk has tips, every tip-free component has even w>=2 and chi<=0. The pure-tip capacity is three (one pentagon group, two half-decagon groups). Use R9 §13 for the full W=7 exclusion and for W=5 with four tip groups. These are fixed paper inputs; the remaining W=1,3,5 cases are proved below.

For reference the following small integer-tip check is sufficient for W<=3. A tip group uses a positive number of tips satisfying the displayed congruence; list groups as (t,v), their minimum w is the displayed parity.

- Three tip groups and sum of minimum w <=1:
  (0,5),(0,5),(5,0);
  (0,5),(1,2),(4,3);
  (0,5),(2,4),(3,1);
  (1,2),(2,4),(2,4).
- Four tip groups and sum of minimum w <=3:
  A=(0,5),(1,2),(1,2),(3,1);
  B=(1,2),(1,2),(1,2),(2,4).
- Five tip groups force all (1,2), hence minimum W=5.

These can be derived just from tip consumption: minimum mixed size is three, minimum pure size five; the mixed sizes 3,4,5,6 respectively have types (1,2),(3,1), none,(2,4) within the total inventories. With four groups the excess over 12 is three. A pure group costs at least two excess units, so at most one; otherwise the sizes must be 3,3,3,6 or 3,4,4,4 (the latter uses too many pentagon tips). The three-group check can be reproduced by the following complete tiny integer loop; it does not consider any return matchings, owners, endpoint assignments, geometry or isometries.

    from itertools import combinations_with_replacement
    types=[(t,v) for t in range(6) for v in range(11)
           if t+v and (2*t-v)%5==0]
    def parity(a):
        t,v=a
        return (t+v-(2*t-v)//5)%2
    for g,limit in [(3,1),(4,3),(5,5)]:
        out=[p for p in combinations_with_replacement(types,g)
             if sum(t for t,v in p)==5 and sum(v for t,v in p)==10
             and sum(map(parity,p))<=limit]
        print(g,limit,out)

We also use several general elementary rules:
1. Each actual endpoint circuit has an even number of cross links (the circuit changes caps at each cross). Thus the total cross flags in each complement is even. Every mixed disk requires at least two.
2. In no-cross, a disk can have vertices from only one cap. A nondisk meeting both caps with no cross flags and chi=0 is an annulus with one pure-cap circuit on each cap.
3. Whole long sides cannot cross, or pair with proper long intervals; their number is even. When no short side is split, every crossing interval has length 1. A single split short side has its two proper intervals both crossing or both noncrossing, since they cannot pair with whole short sides and otherwise there is no partner for the unused one.
4. **Endpoint-type balance (ETB).** Every paired interval has the same unordered pair of complementary components at its endpoints as its partner. This holds even if components have several boundary circuits or reflections occur. If adjacent intervals on a full side self-pair, a reversed directed order makes their common flat a singleton endpoint circuit; a same directed order identifies all three refined vertices in one circuit. If a circuit consists of just two vertices U,F, they cannot be adjacent in the refined cap order: the interval U--F would need a distinct partner with the same two endpoints, since both circuit links must connect U to F. A simple cap cycle with at least three vertices has no such second occurrence.
5. In the W=3,5 cases with no tip-free component, all flats are exceptional; actual cross count C equals compressed C_b. CF gives C<=W. At a fully crossed long side at least three intervals cross, so it consumes at least two long flats. On a nonfully crossed long side the number of crosses is at most its number of long flats.

### 3.2 W=1 excluded

Here sum chi=2 and no tip-free complement exists. No cross is possible (R2 no ratio 2; a single split side cannot supply a cross unless L=2). If there are just two tip groups both must be disks; they are pure-cap, so X cannot be connected. At least four tip groups are impossible by the arithmetic and parity above.

For three groups, all partitions except the three pure groups contain at most one pure-tip disk. Since N is disconnected, they cannot supply sum chi=2. In the three pure groups the sole flat is in the pentagon-tip group. To connect the two caps it must be a short flat, and its group must be nondisk; if it is long all components are pure-cap and disconnected. But one short flat gives eleven decagon intervals, which cannot all pair within that cap. Contradiction.

### 3.3 W=3, three tip groups

Now sum chi=3. With three groups they are all disks, and all tip-free components have chi=0. If no tip-free component exists, N is connected and disk-only DFA excludes the diagram.

Otherwise there is exactly one two-flat tip-free component A and just one exceptional flat in a tip disk. R6 SM1 gives C_b<=1 because L!=2. Each of the non-pure partitions of the three-group table has at least two mixed-tip disks, so is impossible. In the pure partition, SM1's pure-tip conclusion gives no cross. All tip disks are pure-cap and the pentagon-tip disk's one flat is long. To connect the caps A must be a mixed annulus with one long and one short flat. The short cap then has exactly one flat, impossible in no-cross. This closes the three-group case.

### 3.4 W=3, four tip groups

Only types A and B of §3.1 occur. All three odd groups have exactly one flat and the even group none; there is no tip-free component. Exactly one component has chi=0, all others are disks. At least two mixed-tip disks are present. Thus C>=2.

Write W_L for pentagon flats and W_S=3-W_L for decagon flats. C has the parity of 10+W_S. The one-sided CB/CF bounds give:
- W_L=0,1: C<=1, impossible.
- W_L=2, W_S=1: C=3. A full long side is required and consumes both long flats, all three crossing intervals lie on that side. The short split side's two proper intervals either both cross or neither crosses. In the former case the three cross lengths sum to 2; in the latter they sum to 3. Neither equals L.
- W_L=3, W_S=0: C=2. Type B has at least three mixed-tip disks, impossible. Type A must have the pure short group as a disk and precisely two of the mixed groups as disks. The third mixed group is the sole nondisk. Each mixed disk consumes exactly two cross flags, exhausting all four. The nondisk has no cross flags and is therefore a mixed annulus with two pure-cap circuits. Each of the three mixed groups has one long flat.

It remains to analyze this last all-long-flat case, using only endpoint balance.

Let r be the number of split pentagon sides. Whole-long parity implies r odd, hence r=1 or3.

If r=1, all three flats are on one side. It has four subintervals, two crossing of length 1 and two noncrossing of equal length (L-2)/2, paired together. The annulus flat has no cross flag, so the two noncrossing intervals are adjacent at it. Reversed-order self-pairing makes it a singleton, incompatible with its pure-long annulus circuit containing long tips. Same-order self-pairing identifies the common flat with both outer endpoints; at least one of the latter has a crossing flag, since the other two subintervals cross. This contradicts the annulus having no cross flags.

If r=3, the three split sides are singly split. The two crosses are on different sides (L!=2), and the two residual intervals of length L-1 must pair to each other. Indeed if not they must match the two intervals of the third split side, giving 2(L-1)=L. The third split side therefore self-pairs its halves. Reversed order again gives a forbidden singleton (a tip disk or the pure-long annular circuit has tips). Same order places its two distinct tips and common flat in one group. The only group with at least two long tips is (3,1). If that group were a disk, the annulus would be a (1,2) group whose flat is one of the other two flats on crossed sides, impossible. Thus (3,1) is the annulus, and the two mixed disks are the two (1,2) groups, call them Y,Z.

Each Y,Z has one long tip, one long flat, and exactly two cross flags. Its flat is on a crossed side and supplies one flag, so its tip supplies the other. The two residual intervals of the crossed sides have respective endpoint types {Y,U},{Z,V}; ETB forces U=Z,V=Y. The long tip at the crossing end of the first side cannot be Z (that side has distinct tips), hence is Y, and on the other it is Z. Thus both distinct full sides have exactly the same two pentagon tips as endpoints. A pentagon has no such pair of sides. Contradiction.

All W=3 possibilities are excluded, independently of return signs and interior regularity.

### 3.5 W=5, five groups: the previously live class

R9 §13 excluded the four-group case. With five groups all groups have (t,v)=(1,2), each has exactly one flat, and there are four disks and one chi-zero complement. N is connected. R9 LOW2-HT excludes the Möbius alternative; in the all-long case below its zero crossing flags also imply directly that it is an annulus. All four tip disks are mixed, so C>=4. No tip-free component occurs. By CF, C<=5.

Write W_L for long flats and W_S=5-W_L. Since C<=W_L+floor(W_L/2), W_L<=2 is impossible. There are three cases.

**W_L=3, W_S=2.** Parity gives C=4. Some long side must be fully crossed. It has either 3 or 4 crossing intervals. With 3 intervals it uses two flats, and the remaining cross requires the third flat on another side, leaving three whole long sides, which cannot pair. With 4 intervals all three flats lie on one fully crossed side, and there are no other crosses. Both its endpoints are distinct long tips, in distinct groups, each carrying one cross flag. The one flat of either group supplies either zero flags (if short) or two (if on this full side). Thus either endpoint group has an odd number of cross flags, impossible. This does not rely on which group is nondisk.

**W_L=4, W_S=1.** Parity gives C=5. A fully crossed long side is required; there cannot be two because each requires at least three crosses. The sole split short side has both proper intervals crossing: at least one must be used by the full long side because L is irrational; the other has no same-cap partner. Both proper short intervals cannot lie on the full long side, since their sum is 1 and all other cross intervals are full unit sides. Thus exactly one proper interval lies on the full long side. Since 2<L<3, that side has two full unit crosses and one proper cross of length L-2. It consumes exactly two long flats. The remaining two long flats must lie on distinct other sides, since if on one side there would be three whole long sides. Each of those singly split sides has one cross. Their cross lengths are 1 and 3-L, unequal, so their residual lengths L-1 and 2L-3 are unequal. But they are the only two proper noncross long intervals and must pair. Contradiction.

**W_L=5, W_S=0.** Parity gives C=4. Each of the four mixed disks uses exactly two cross flags; the nondisk has none, hence is a mixed annulus with one pure-cap circuit on each cap. Its pure-long circuit consists exactly of its long tip U and long flat F. By ETB rule 4, U and F cannot be adjacent refined vertices. Both incident intervals at U pair to the two intervals incident at F (in some order), which have length <L. Thus both full sides at U are split. Whole-long parity and W_L=5 give r=3 or5 split sides. Four distinct proper noncross occurrences are incident at U or F, and their total at U equals their total at F.

If r=3 there are two whole long sides and exactly four proper noncross occurrences, the special occurrences just identified. If F lies on one of the two full sides incident to U, then the third split side consists entirely of crossings, giving L an integer value. Otherwise F lies on the third split side. Let B be the sum of the two special lengths at U, also the sum at F. The remaining subintervals on the two full sides at U and the full side at F are all unit crosses. Thus 2L-B and L-B are integers, again forcing L integer. Both alternatives impossible. This argument allows extra flats on any of the three split sides; it does not assume they are singly split.

If r=5 all sides are singly split. F is on a side not incident to U, and the two lengths at F sum to L. The two lengths at U also sum to L, so the other two intervals on the sides at U have sum L. At least one is noncrossing because L!=2. There are exactly two noncrossing occurrences beyond the four special ones.
- If both other intervals on the U sides are noncrossing, they exhaust this pair, so the three sides at U or F have no crosses. The remaining two sides would each be composed of two unit crosses, L=2.
- If exactly one other interval on the U sides is noncrossing, its partner must be on one of the remaining two sides. The other remaining side then has two unit crosses, again L=2.

All cases impossible. The proof uses only actual endpoint circuits, positive length conservation, parity and CF. It does not invoke any list of pentagon/decagon matchings.

Together §§3.2–3.5 and the fixed W=7/four-group exclusions of R9 §13 prove PD10. The full four-piece candidate list has strictly decreased, unlike Theory R1.

## 4. Other actual endpoint applications

### 4.1 Triangle/nonagon W=4, two-nondisk residual

Use exactly the necessary residual in Bounds R9 §7.4: three (1,3) tip groups, two-flat tip-free mixed annulus A with one flat per cap and no crossing, one zero-flat disk X, one two-flat disk Y, one zero-flat nondisk Z. Both actual crosses are unit intervals incident to the long tip X; their two long flat endpoints belong to Y. The three long flats are genuine roots. By R7 TR-gap every triangle full side must have a true root, hence each has exactly one.

On the two sides incident to X the remaining intervals have length L-1. The third side has two noncrossing intervals of sum L. No other long intervals exist. The L-1 intervals must pair to each other, because if they paired with the two remaining intervals then 2(L-1)=L, whereas L>3. Thus the third side self-pairs its two intervals. Their endpoint component types are {Y,A} and {A,Z}. ETB forces Y=Z, contrary to the three distinct tip groups.

This eliminates the whole residual of R9 §7.4, with arbitrary reflections and without applying LOW2-HT incorrectly to two nondisks.

### 4.2 Triangle/nonagon remaining all-long W=4 profile

R9 §7.3 now supplies the only remaining W=4 regime: three tip groups (1,3), flats (2,2,0), all four long, one annulus and two disks, three unit crosses (one per triangle side), two singly split sides with residual L-1 paired, and one doubly split side with two residuals (L-1)/2 paired. Write X for the zero-flat group and Y,Z for the others. Both sides incident to X cross at X.

A further endpoint reduction:
- If the doubly split side is incident to X, call the other tip Y. Its cross is at X. Its two adjacent residuals cannot reverse order (R9's singleton half-turn exclusion); same order identifies both its flats and Y tip in one circuit. Both flats therefore belong to Y. The remaining two flats belong to Z. The third side Y--Z must cross at Y: otherwise the two L-1 residuals have types {Z,Z} and {Y,Z}, unequal.
- If the doubly split side is opposite X and its cross is at an end, the self-pair of adjacent residuals must again be same order, identifying both flats with the opposite tip, say Z. The remaining L-1 residuals on sides X--Y and X--Z would require one remaining flat in Z and one in Y by ETB, impossible since Z's flats are exhausted.
- Hence if the doubly split side is opposite X its cross is inner. Its two residuals have opposite tip endpoints Y,Z, so its two flats belong respectively to Z,Y. The two remaining flats on singly split sides belong respectively to Z,Y by the same ETB argument.

In both surviving patterns each tip group has exactly two crossing flags. In the first pattern, the paired L-1 residuals both end at the Z tip. They cannot pair that tip to itself: it would be a singleton actual circuit, impossible for a tip disk and forbidden by R9 ODD-ROT for the unique annulus. Thus their two other endpoints are linked through Z rather than forming a separate path and singleton. In both patterns the long vertices within each group form one open endpoint path (a singleton long tip for X, three long vertices for Y,Z). Restoring crosses, every long vertex in a group is in its mixed actual circuit. R9 ODD-ROT forces both annular circuits to have even size. The other annular circuit is therefore a pure circuit of exactly two short tips: X has 1 long+3 short vertices, Y,Z 3 long+3 short, and the mixed circuit must be even and contain an odd positive number of short tips. The pure two-tip circuit cannot have adjacent tips by ETB rule 4.

There is one further physical consequence in the first pattern (the doubly split side incident to X). The two singly split sides meet at Z, and the intervals incident to that tip both have length L-1. Their flat endpoints are true roots by TR-gap. If Z were unsplit, one physical piece would contain its tip and the two points at distance L-1 along the adjacent 60-degree rays: an equilateral triangle of side L-1. More generally an unsplit convex corner with angle theta<=pi/2 and two owned straight rays of length at least l forces the opposite parent's circumradius to be at least l/(2 cos(theta/2)), the circumradius/minimal enclosing radius of the triangle formed by the two equal rays. This uses only containment of three points, not convexity of the piece.

For the nonagon R0=1/(2 sin(pi/9)), and L-1>sqrt(3) R0: R7 TR-gap gives L>3.71 and 2R0<2.94, while sqrt(3)<7/4, so sqrt(3)R0<2.5725<2.71. Thus Z must be split. Its two genuine flat roots already consume two long-level resources; if Z were a disk, ANGLE/EULER would give p=2 (t=1,v=3,w=2,delta=0,chi=1), leaving no resource for splitting its tip. Hence Z is the annulus, and its p=3 is exhausted by those two simple open roots and the split tip. No internal triangle branch can lie in Z. This is an additional actual physical restriction, not just an artificial side-kernel constraint.

This is a common, narrower residual description; it does not exclude those nonadjacent short-tip circuits. No new minimum for (3,9) is claimed.

## 5. Boundary-local Witt theory (BWT)

This section answers the question whether a computation of the entire exterior Witt invariant can dispose of the low-rank octagon residual. The answer is negative, for a structural reason. It also gives a usable explicit formula when genuinely higher-rank complementary surfaces occur.

### 5.1 Additivity for surfaces with boundary

Let K be a real field, Y a compact surface, E a rank-two orthogonal K-local system with determinant equal to the orientation character. Equip H_par(Y;E)=im(H^1(Y,boundary;E)->H^1(Y;E)) with the symmetric determinant cup form Q_Y, normalized as in Theory R1 (diagonal evaluation is double area for exterior cap developments). This form is nonsingular by relative duality.

Suppose a collection C of disjoint two-sided circles in the interior cuts Y into surfaces Y_j. The CUT proof of Theory R1 extends to parabolic groups, giving

    [Q_Y]=sum_j [Q_(Y_j)] in W(K).                  (WCUT)

For completeness, use Mayer–Vietoris on Y cut along C, with collar thickenings. Its connecting image U from H^0(C;E) lies in H_par(Y) because its restriction to the external boundary is zero. Cup-product adjointness to restriction on the internal circles, using a relative lift on the external boundary, yields

    U^perp=ker(H_par(Y;E)->H^1(C;E)), U subset U^perp.

The pairings H^0(C;E) x H^1(C;E) are perfect since the circles are two-sided and carry the skew determinant coefficient pairing. Exactness now identifies U^perp/U with the direct sum of the parabolic groups on Y_j: any tuple with zero restrictions on all cut boundaries lifts by MV, and has zero restriction on the external boundary; the kernel is U. For the forms, lift one class to H^1(Y,boundary Y union C;E), split the relative orientation fundamental chain, and evaluate the cup product. The result is the sum of the relative evaluations on Y_j. Thus the reduction is an isometry. Removing a hyperbolic summand from a nonsingular symmetric form leaves its Witt class unchanged, proving WCUT.

This argument does not need the owner graph; OWL's actual Lagrangian is a separate and stronger piece of information.

### 5.2 Every closed orientation-compatible orthogonal rank-two form is hyperbolic

**BWT-closed.** For every closed connected surface Y with such a local system, Q_Y is hyperbolic over K.

Orientable Y: all holonomies are in SO(2,K), hence commute. Decompose into once-punctured tori and a genus-zero core by separating circles. Each cut circle is a product of commutators, so its linear holonomy is identity. The planar core has trivial holonomy and zero parabolic group (its loops are boundary loops). On a once-punctured torus the boundary holonomy is identity. By PDIM its parabolic dimension is 2d, with d=0 for a nontrivial rotation character, d=2 for the trivial character. In the first case it is zero. In the second case it is the tensor product of ordinary handle intersection and the fiber determinant form; choosing one ordinary handle generator tensored with all of K^2 gives a half-dimensional isotropic space, so it is hyperbolic. A closed torus can be treated by removing a disk; its parabolic form is unchanged. The sphere has zero form.

Nonorientable Y: cut off its crosscaps as Möbius bands, leaving a sphere with holes. The core of each Möbius band is reversing, hence its linear image is a reflection of square identity. The cut boundary holonomy is therefore identity. Each Möbius band has zero parabolic group (PDIM), and the remaining sphere with holes has trivial local system and zero parabolic group. Apply WCUT. This proves the theorem including arbitrary infinite image and arbitrary real coefficient fields; no assumption of an actual free quotient is needed.

More generally for a surface with boundary, cut off all handles (if orientable) or crosscaps (if nonorientable). All their cut boundary holonomies are identity, and their Witt contributions vanish. The Witt class is that of the orientable genus-zero core. For nonorientable surfaces the actual transporting signs from the original boundary charts to that core must be retained; an unordered list of rotation angles with arbitrary signs is not sufficient.

### 5.3 Explicit pair-of-pants block

Consider an oriented pair of pants P. Choose oriented based boundary loops a,b,c with abc=1 (the boundary orientation of P), and rotations A,B,C with ABC=I. If any is identity, PDIM gives zero parabolic group: if all identity, d=2 and sum boundary fixed dimensions is 6; otherwise exactly one is identity, d=0 and the boundary fixed sum is 2. Assume all three nonidentity.

Define, for R in SO(2,K) other than I,

    h(R)=sin(theta_R)/(1-cos(theta_R)),
    cos(theta_R)=R_11, sin(theta_R)=R_21.

This is a rational field expression, not a choice of an angle branch. The parabolic form has dimension two. It is explicitly

    Q_P(v) = lambda * (v_x^2+v_y^2),
    lambda=(1-B_11)*(h(AB)-h(B)).                   (PANTS)

Here is a derivation fixing the sign/normalization. A translation cocycle t of the free group on a,b is determined by t(a),t(b); all boundary restrictions are principal since their linear rotations are nonidentity. Modulo a common translation of the affine charts, uniquely put the center of a at 0. Then put the center of b at v, so t(a)=0, t(b)=(I-B)v. The center w of the affine product ab is

    w=(I-AB)^(-1) A(I-B)v.

The inverse c has the same center w. The chosen boundary loops bound the relative group bar chain [a|b]+[ab|c], whose boundary is [a]+[b]+[c]. It represents the relative fundamental class: its oriented boundary is the fundamental boundary chain, and absolute H_2 of the pants vanishes. The determinant cup cochain of the translation cocycle is [t(g),R_g t(h)]; on the two displayed bar simplices it is zero, since t(a)=0 and R_(ab)t(c)=-t(ab). For the relative lift, on a boundary with center p use the degree-zero primitive -p, whose differential is t(g)=p-R_gp. Its cup with t on the boundary loop is [-p,t(g)]=[p,R_gp]. The relative evaluation subtracts this boundary primitive evaluation from the interior cochain evaluation. Consequently

    Q_P(v)=-sin(theta_B)|v|^2+sin(theta_(AB))|w|^2.

The formula |(I-R)x|^2=2(1-R_11)|x|^2 for rotations gives PANTS. This is determinant cup evaluation with the indicated orientation convention; changing the fundamental orientation convention changes the common sign consistently. Lambda is nonzero: h(B)=h(AB) would imply B=AB since this Cayley parameter is injective on rotations other than I, forcing A=I. The map v to the parabolic class is an isomorphism (the unique gauge at a and free choices at b). Hence over K the Witt block is exactly <lambda,lambda>, including its square class, not just its signature. In particular at every real embedding the block is definite with sign sign(lambda).

For a planar core with more than three boundaries, decompose into oriented pants. Intermediate boundary rotations are products/inverses of the original rotations transported to the chosen planar orientation. Apply WCUT and PANTS. This computes the entire Witt class from finite field operations and oriented boundary holonomies. No side-pair matching enumeration or hidden translation computation is needed. The choice of pants decomposition does not change the Witt class, by WCUT. If one wants local Hasse invariants or determinant square classes of the full nonsingular form, use these explicit binary blocks and add hyperbolic planes to the known dimension; no extra arithmetic invariant of the whole form is left outside that calculation.

A useful rank-two table (chi=-1):
- orientable pair of pants: nonzero Witt block exactly when all three boundary rotations nonidentity;
- one-holed torus: Witt zero (boundary commutator identity);
- projective plane minus two disks: Witt zero (remove one Möbius band; the resulting pants has one identity boundary);
- one-holed Klein bottle: Witt zero (remove both crosscaps; planar boundary holonomies trivial).

The term rank-two here means free rank two of the complementary surface, not dimension two of its form. For the latter three surfaces a nonzero parabolic dimension is possible but the form is hyperbolic.

### 5.4 Consequence for finite-visible fields, octagon, and GI

Suppose N has its actual visible matrices in a real field K, with compatible orientation line. If the prescribed complements are only disks, annuli and Möbius bands, the visible system extends over them over K whenever the actual boundary rotation relations and orientation signs hold.

Indeed a disk boundary must have identity holonomy; a Möbius boundary also has identity and a K-valued reflection can be assigned to its core. An annulus requires that the two rotations be conjugate with the appropriate inverse and orientation convention; conjugation of a rotation by an orthogonal matrix is determined entirely by the determinant sign. In K choose identity for a preserving chart transport or diag(1,-1) for a reversing one. This satisfies the same conjugacy relation whenever it held over R. Choose the gluing transports separately at the boundary circles, retaining the determinant signs of the actual local-system gluing. This works also when the circles are on different components of N. It constructs a local system on the closed surface, not necessarily a representation of the actual owner free group. Apply BWT-closed and WCUT; the complementary forms have dimension zero. We conclude

    Q_N is hyperbolic over K.                        (LOW-WITT)

Therefore the full Witt class obstruction in the connected square/octagon W=2 disk-plus-annulus residual is automatic, once its actual boundary rotation matching is imposed. Its form has dimension eight over Q(sqrt(2)), and must have the Witt invariants of four hyperbolic planes, but there is no further independent determinant square-class or local Hasse obstruction of that entire form. The same observation applies to the disconnected W=2 and W=0 annulus regimes. It does NOT mean that the affine-period image REL is unconstrained: the constructed extension need not factor through the fixed owner graph or retain the actual affine periods. Nor does it mean that every abstract endpoint system satisfying these conditions has a dissection. It identifies precisely why a computation of the whole exterior Witt invariant alone cannot close these cases.

The formula PANTS does give new information for negative-Euler complements. Combine with FVG (which transports the exterior real conjugate to a real orthogonal system on the full owner surface preserving subgroup fixed-space dimensions). If every complement has Witt zero by BWT, then every real conjugate of Q_N is split. Thus the Theory R1 GI inequality

    rho+D_def+6-d0 <= 2k

extends to these complements, including all three rank-two non-pants types above and any complement with all boundary rotations identity. Nonnegative Euler is not necessary. In a profile with one rank-two pair-of-pants complement with three nonidentity rotations and all other complements Witt-zero, the conjugated complement form has signature +2 or -2, determined by PANTS. If the sign is the same as the dominant sign of the conjugated two-scale side subform (whose corresponding index is rho+2 in Theory R1 CONJ-INERTIA), the available exterior index is reduced by one relative to the split case. Hence the sharper necessary condition is

    rho+D_def+7-d0 <= 2k.                            (SGI)

If signs are opposite that index is increased by one instead; one must also check the other index rho+t. In general if h_N is the exterior dimension and the sum of complement signatures at an embedding is s_P, OWL gives positive and negative capacities (h_N-s_P)/2 and (h_N+s_P)/2 respectively. Compare each separately to CONJ-INERTIA, not just the total rank. For k=4, the condition in the same-sign pants case with d0=0 is rho+D_def<=1. The statement is conditional on the actual complementary topology/holonomy and the side-subform hypotheses of GI. We have not shown that a specified remaining four-piece pair has only such profiles.

No use of an arbitrary algebraic conjugate of the invisible affine translation equations is made. FVG is a linear-holonomy theorem; LOW-WITT above provides an alternative proof over the visible coefficient field in the low-topology case without any actual hidden field extension.

## 6. Weighted orbit Hall obstruction and the non-negative-conjugate pair (3,6)

### 6.1 Invariant mass tests from finite Hall sets

Let S,T be bounded polygon parents, or bounded regular closed parents with boundaries of measure zero. Their pieces can still have arbitrary positive-area Jordan boundaries. Fix f_1,...,f_k, and use the countable generated isometry group G in Theory R1 OHC. For each finite F subset G and generic x, apply left Hall to the finite set of source vertices in F:

    sum_(g in F) 1_intS(gx)
       <= sum_(h in union_i f_i F) 1_intT(hx).       (FH)

The generic set D avoiding parent boundary preimages and nonidentity fixed sets has full plane measure under the parent null-boundary hypothesis. This is why integration here is valid; no claim of measure-zero piece boundaries is required.

If phi is any nonnegative G-invariant measurable weight with finite integrals over S,T, integration and change of variables give

    |F| integral_S phi <= |union_i f_i F| integral_T phi.

The finitely generated group of Euclidean isometries is amenable: its translation subgroup is abelian and its linear image is virtually abelian, so it is solvable-by-finite; abelian groups, extensions and finite-index extensions are amenable. Use the finite Følner property with respect to the generators f_i and their inverses. There exist finite F with |union_i f_i F|/|F| approaching one (or take the entire group if finite). The symmetric Hall inequality on target vertices gives the reverse bound. Thus

    integral_S phi = integral_T phi.                (WOH)

For common-fixed-point groups only the elementary virtually abelian Følner fact is needed: after moving the fixed point to the origin, the group lies in O(2), its rotation subgroup is finitely generated abelian of index at most two, and boxes in a free-abelian basis, times the finite torsion subgroup and reflection coset if present, give the finite Følner sets. This also makes this application independent of any broad amenability theorem.

In particular the pushforward of area under any common invariant function must coincide. If the integrals differ for a weight, the finite inequalities prove there is a strict finite Hall deficiency on some generic orbit for sufficiently invariant F (otherwise integration contradicts the difference). This converts an invariant moment violation into an actual finite-orbit obstruction, without finding a particular orbit or assuming finite synchronization. In the general moving-parameter problem, the word identities in such a finite Hall witness must still be stable as in Theory R1. The moment test itself applies uniformly to all motion tuples preserving that weight.

This is related to earlier invariant-mean area rigidity; the new application here is to invariant weights as a fixed-motion and motion-family obstruction, not a claim that amenability or the constant-weight area theorem is new.

### 6.2 Triangle/hexagon: no common fixed point, for any k

Gauge one owner isometry to identity by an overall target isometry. Suppose the relative owner isometries all fix a common point o (not necessarily a center of either polygon, and no orientation restriction). Then phi(x)=|x-o|^2 and |x-o|^4 are invariant. WOH forces both moments to coincide.

Normalize common area to 1. For regular p-gon centered at c, let r be its inradius, t=tan(pi/p), so p r^2 t=1. Direct polar integration over its p congruent sectors gives the centered moments

    mu_2=(r^2/2)(1+t^2/3),
    mu_4=(r^4/3)(1+2t^2/3+t^4/5).

For example integrate radial limits r sec(theta) on [-pi/p,pi/p], using u=tan(theta). The central mean is zero and its covariance is (mu_2/2) I by rotational symmetry, for p>=3. Also integral |x-c|^2(x-c)=0 by the same rotation symmetry. Therefore with d=|o-c|,

    M_2=mu_2+d^2,
    M_4=mu_4+4 mu_2 d^2+d^4
        =M_2^2+2 mu_2 M_2+mu_4-3 mu_2^2.

For p=3 and6 the exact centered values are

    mu_2(3)=sqrt(3)/9,    mu_4(3)=8/135,
    mu_2(6)=5 sqrt(3)/54, mu_4(6)=14/405.

If both radial moments agree, subtraction of the two M_4 expressions with common M_2 gives

    2(mu_2(3)-mu_2(6)) M_2
       =3(mu_2(3)^2-mu_2(6)^2)-(mu_4(3)-mu_4(6))
       =1/108.

Hence M_2=sqrt(3)/12, strictly below mu_2(3)=sqrt(3)/9. But M_2=mu_2(3)+d_3^2>=mu_2(3). Contradiction.

This excludes an entire continuous motion family (all relative owner motions with a common affine fixed point), for all k, in a pair with scale-square ratio 6 and no negative real conjugate. The condition is on the complete relative affine owner group, not just one complementary holonomy subgroup. It is not an unrestricted four-piece exclusion. More generally the two moment formulas give a numerical/algebraic test for any pair of regular parents: if mu_2 differs, a common fixed point would force a unique candidate M_2, which must be at least both centered moments. No claim that this simple two-moment test rejects every pair is made here.

## 7. Verification, scope, and current classification

The new complete exclusion PD10 uses only the inherited finite exterior interface, disk-only DFA, the R9 already completed W=7 and four-group W=5 exclusions, and the new CF and elementary endpoint/length arguments. In particular it is not a finite matching enumeration. The W=1,3,5 residual proof was checked at the level of all split-side counts, cross parities and proper/whole lengths. The small arithmetic partition list was evaluated directly by exact integer arithmetic. The all-long W=5 r=3 proof explicitly treats the possibility of the annulus flat lying on a side incident to its tip but not adjacent in the refined order; it does not assume otherwise.

The updated candidate ledger is:

| Pair | Four-piece status after Theory R2 | Lower | Upper |
|---|---|---:|---:|
| (3,4) | inherited exact minimum | 4 | 4 |
| (3,5) | unresolved | 4 | 6 |
| (3,6) | common-fixed-point relative motion family excluded | 4 | 5 |
| (3,8) | unresolved | 4 | 7 |
| (3,9) | W=4 two-nondisk residual excluded; narrower all-long residual | 4 | 8 |
| (4,5) | unresolved | 4 | 6 |
| (4,6) | unresolved | 4 | 5 |
| (4,7) | unresolved | 4 | 7 |
| (4,8) | whole-form Witt test redundant in low-topology residuals | 4 | 5 |
| (4,10) | unresolved | 4 | 7 |
| (5,6) | unresolved | 4 | 7 |
| (5,10) | **complete four-piece exclusion PD10** | **5** | 9 |
| (6,8) | unresolved | 4 | 7 |

Upper entries inherited from R9; no new construction or minimum is asserted. The exact minimum question for square/octagon remains open. The (3,9) residual reduction is not a full exclusion.

Mathematical lessons:
- Cross-forest conservation is a genuinely effective new general resource bound. Its strength is that it uses the irrationality of the two scales without invoking a negative conjugate or controlling the linear group. CF's slack identity can be combined with angle/holonomy resources, rather than only counting total W.
- The full exterior Witt form for low-topology complements cannot supply an independent obstruction once the boundary linear holonomies are compatible. The promising algebraic target is the actual REL isotropic subspace and its dependence on invisible angles, not additional invariants of an already split ambient form. BWT/PANTS supplies an exact calculation for higher-rank cases and SGI supplies a corresponding signed index capacity.
- Weighted orbit Hall turns motion-family invariants into strict finite Hall obstructions. The radial moment calculation supplies a concrete non-negative-conjugate test. It does not yet constrain all actual owner tuples of the (3,6) problem, or give a uniform bound on witness size for arbitrary tuples.
- Further work should exploit the cross-forest equality slack with mixed disk inventories, and use ETB on the low-W profiles without confusing complementary components with individual circuits. For (3,9), the pure nonadjacent two-nonagon-tip circuit and the two remaining long order types are the precise next obstacle. For (4,8), a different affine/physical obstruction is necessary; no attempt should assume that an arbitrary subplane of a hyperbolic ambient form is hyperbolic.

No Lean run, no independent audit and no literature priority claim. Standard ingredients for the new proofs are finite graph length conservation, elementary integer angle arithmetic, local-coefficient Mayer–Vietoris and Poincaré duality, elementary Witt reduction, relative group cochains, Hall necessity, the Følner property and polar moment integration. The inherited geometric interface is the same one for arbitrary closed Jordan pieces with positive-area boundaries. Only the theory branch and this Round 02 manuscript are written; existing bounds, construction, Dudeney, equivalence, Lean branches and Context remain read-only.
