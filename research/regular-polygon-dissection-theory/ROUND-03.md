# Round 03 — Length-space rigidity, universal irrationality, doubled-family bounds, and orbit projection

2026-12-12 JST. Independent paper research. Same exact-cover model as Theory R1–R2: finite closed Jordan disks, disjoint ambient interiors in both placements, arbitrary individual Euclidean isometries including reflections, and no null-boundary-area, smoothness, rectifiability, polygonalization or simultaneous finite internal refinement assumption.

## 0. Results and boundaries

The main new general results are:

- **IRR:** Every pair of distinct regular polygons has irrational equal-area side-length ratio. The square of this ratio is rational only for the triangle/hexagon pair, where it is 6 (long side divided by short). Thus CF, ICG and the other irrational-ratio bounds of Theory R2 have universal applicability to distinct regular polygons.
- **LSD (length-slack dimension):** the CF slack is exactly the dimension of the linear length space of crossing edges and residual noncrossing segments, before same-cap matching. The zero-slack components have integer-linear scale lengths and pair in equal-inventory trees, provided the residual occurrences are not subdivided by erased noncrossing flats. The corresponding actual, uncompressed version always holds. Slack 1 and 2 have a precise defect and parameter budget; the result supplies a small-dimensional affine-period feasibility problem for REL.
- **EVEN-CF:** if the total refined flat count W is odd, the compressed cross count C_b is at most W-1. This improves the resource bound and eliminates entire profiles without choosing the return matching.
- **CAP:** an explicit two-cap tip-capacity lower bound for all m,n, incorporating the separate pure-tip costs, the number of mixed groups, and parity. It is at least as strong as the numerical ICG/WCG expressions, and strictly stronger for infinitely many cases is not claimed; actual examples of strict improvement over both named expressions are supplied.
- **DOUBLE3:** for the doubled family,
  
      d(m,2m) >= m/2+2       (even m>=8),
      d(m,2m) >= (m+5)/2     (odd m>=7).

  In particular d(7,14)>=6 and d(8,16)>=6: two new five-piece exclusions. The first inequality extends Theory R2's even result from m>=14 down to 8; the second strengthens its odd result by one for every odd m>=7. The proof uses only angle-group arithmetic, CF/ETB, and the inherited disk-only and unique-annulus obstructions. No exterior matching enumeration.
- **RAD:** no dissection between distinct regular polygons with any k has all relative owner motions fixing a common point. This upgrades R2's triangle/hexagon moment test to every pair.
- **LINE:** if both polygons have at least five sides, or the pair is (3,6), their relative motion group's translations must span the plane. In particular a motion family with translations confined to one line, even with reflections and arbitrary offsets, is impossible. The (3,6) proof uses exact projected slice distributions and is independent of negative algebraic conjugates.
- **DENSE:** if a realizing relative group has infinite linear image or contains a rotation of order outside {1,2,3,4,6}, its translation subgroup is dense in the plane. This gives a new necessary dynamical condition for the surviving triangle/nonagon and square/octagon regimes; ordinary invariant measurable weights cannot distinguish parents in those regimes.

**Classification status:** C12 is unchanged. The eleven unresolved non-Dudeney four-piece pairs remain. In particular no exact new minimum is proved. For (3,9) the two long-order patterns of R2 §4.2 have zero remaining scalar length freedom after their same-cap matching, and the actual relative group must contain dense translations; neither observation alone closes those patterns. For (4,8), the infinite linear group W=2 residual also necessarily has dense translations. The manuscript distinguishes these reductions from numerical exclusions.

All new claims are paper mathematics relative to the pinned arbitrary-Jordan interface; no Lean run, independent referee audit, or claim of literature priority.

## 1. Fixed inputs

The branch head before this round was the exact Theory R2 commit.

- [Theory R2](https://github.com/tara-sooo/math/blob/8dd9e4c5b2d1f7df8cd78f20f152780a4eec6500/research/regular-polygon-dissection-theory/ROUND-02.md), blob 7dbb9ba026aa6f8541039bec8b32b44e246d373b. §§2–4 CF, ICG, WCG, PD10, ETB and triangle/nonagon reductions; §§5–6 BWT/WOH.
- [Theory R1](https://github.com/tara-sooo/math/blob/4e15ef0f306bcb8f51d4325d851b29495db29c1e/research/regular-polygon-dissection-theory/ROUND-01.md), blob 0a009124a338fd5713dfaeb65f543f3b8befc6ab. In particular REL, the actual fixed-linear-part affine-period relation, and OHC.
- [Bounds R9](https://github.com/tara-sooo/math/blob/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds/ROUND-09.md), blob 19b6ece6036eee42c310271e043b4d0d9eba17cb. §§3,5,7,9,12: CIRANGLE, CORE-AB, ODD-ROT/LOW2-HT and current residuals.
- [Construction R3](https://github.com/tara-sooo/math/blob/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions/ROUND-03.md), blob c6b9cc0f556d9f65f2c9ccf6469e4e773a35370e. Fixed-motion MFPROP; no new minimum from that round.

The four fixed files were fetched at their immutable commits, with the displayed blob IDs. Earlier [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds) were consulted selectively: R1 ANGLE/EULER/GEN and exterior supply, R2 TF/TFL/DFA, R3 CB/CG, R5 CLASS3, R6 four-piece exclusions, R7 TR-gap/HSTAR and R9 LOW2-HT. The inherited proofs are not comprehensively re-audited. No assumption of general curved/polygonal equivalence or new polygonalization enters this manuscript.

Notation: m<n, the m-gon is the longer-side parent, unit short side, long side L. A=m+n is the total number of tips; R=4(k-1) is the combined original branch resource (twice the one-placement resource of Bounds R1). W is the total refined flat count; W_L,W_S denote its long and short portions. S_chi=sum chi(P) over complementary components. The finite exterior interface gives

    2 S_chi=A+W-R,
    2t/m-2v/n=delta in Z,
    w=t+v-delta (mod 2),
    S_chi<=g0<=G=max(gcd(m,n),gcd(m,2)+gcd(n,2)).

Every disk has tips; every tip-free complement has chi<=0 and even positive w>=2. A mixed-in-tips disk (both t,v positive) requires at least two crossing flags and hence contributes one unit to the compressed crossing count lower bound. Pure-in-tips need not mean pure-in-vertices; a disk with tips only on one cap but opposite-cap flats is counted as pure in our tip inequalities. ETB means every paired actual interval has the same unordered pair of complementary components at its endpoints. None of these ledgers equates a nondisk complement with a single boundary circuit.

## 2. IRR: universal irrationality

Let U_j=(j/4)cot(pi/j) be the area of the unit-side regular j-gon. It increases strictly for j>=3. Equal-area long/short scale square is L^2=U_n/U_m.

Suppose L^2 is rational. Then r=cot(pi/n)/cot(pi/m) is a nonzero rational number. Write z_j=exp(2pi i/j). The identity cot(pi/j)=i(z_j+1)/(z_j-1) shows that the ratio of the two rational Möbius expressions is rational, with the i cancelling. Solving the Möbius transformation gives both z_n in Q(z_m) and z_m in Q(z_n); no extra i need be adjoined. Therefore

    Q(z_m)=Q(z_n).

For completeness, put l=lcm(m,n). The compositum of these fields is Q(z_l), since the exponents l/m and l/n are relatively prime and Bézout gives z_l as a product of integer powers of z_m and z_n. The standard cyclotomic degree formula implies

    phi(l)=phi(m)=phi(n).

If a divides b, equality phi(a)=phi(b) can occur only when b=a or b=2a with a odd: every increased exponent of an existing prime multiplies phi by that prime; a new prime power p^e multiplies it by p^(e-1)(p-1), which equals 1 only for a new factor 2 of exponent one. Since m<n and l is divisible by both, this proves n=l=2m with m odd.

In that case

    L^2=2(1+sec(pi/m)).

If m=3, L^2=6. For odd m>=5, 2cos(pi/m) is an algebraic integer strictly between 1 and 2 (it is z+z^(-1) for a root of unity z), hence cannot be rational. Thus L^2 is irrational. In the sole rational-square case (3,6), L=sqrt(6) is irrational.

This proves IRR. It is stronger than the necessary irrationality in R2 CF; it does NOT say all squared scales have a negative real conjugate, nor that a ratio cannot belong to some particular direction field. For instance the (3,6) square ratio is positive rational. All CF-based numerical inequalities may now be stated without an exceptional regular-polygon pair.

## 3. CF slack as an exact dimension and near-equality rigidity

### 3.1 Actual and compressed length graphs

First use ALL actual exterior intervals, with all W refined flats. Build the bipartite multigraph of crossing pairs, vertices the full long and short sides incident to a cross, one edge per actual cross. Let C be its edge count. An active side is full if all its intervals cross, partial otherwise. For each active connected component H, put

    e_H = number of crossing edges,
    v_H = number of active full-side vertices,
    b_H = e_H-v_H+1,
    p_H = number of partial vertices,
    u_H = number of noncross occurrences on its partial vertices,
    z_H = u_H-p_H.

At each inactive full side s let z_s be its number of flats. Counting occurrences and subtracting one per full side gives

    W-C = sum_H (b_H+p_H-1+z_H) + sum_inactive z_s.    (ACT-SLACK)

By IRR each active component must have a partial vertex: if all its sides are fully crossed, length conservation says aL=b for positive integer counts a,b of long and short sides. Thus each summand is nonnegative.

The same argument works after R2's compression at regular flats (the two flats in a tip-free component with w=2). Segment the full sides at exceptional flats; a crossing segment is one compressed crossing block, while a noncross segment is the whole corresponding gap, even if actual noncross intervals subdivide it. The number of crossing blocks is C_b, exceptional flat count E_x. The identity is precisely CF-ID:

    D_c=E_x-C_b=sum_H (b_H+p_H-1+z_H)+sum_inactive z_s.

In this compressed version u_H counts noncross SEGMENTS, not actual intervals, and z_s counts exceptional flats. It is important not to silently match noncross segments if erased regular flats subdivide them.

Let r_c,r_n be the number of regular two-flat components with and without crosses. By TFL, in a crossing two-flat component both flats are on opposite caps, and both flags at each cross; the compression merges precisely one successive pair of blocks there. A noncrossing two-flat component merges no crosses. Each join reduces the count by one, and along a full side joins cannot form a cycle (genuine tips are retained). Consequently

    W=E_x+2(r_c+r_n),
    C=C_b+r_c,
    D_a:=W-C=D_c+r_c+2r_n.                           (SLACK-TRANSFER)

The actual version always controls actual refined lengths. The compressed version controls block lengths and aggregate gaps, not positions of erased flats.

### 3.2 Length-slack dimension theorem (LSD)

For either version, use as independent unknowns one length for each cross edge and one length for each noncross occurrence/segment. Impose only the full-side sums, with demands L or 1. At active H the system has e_H+u_H unknowns and v_H independent rows.

To verify row independence, sign the rows on one bipartition negatively. Each cross column becomes an oriented graph-incidence column. Its left annihilator is the space of constants on connected H. At least one noncross column is a coordinate vector at a partial vertex, killing this constant. This proves full row rank. At an inactive side its z_s+1 lengths have one independent sum row.

Therefore the exact affine dimension before same-cap matching is

    e_H+u_H-v_H=b_H+p_H-1+z_H
    on H, and z_s on an inactive side.

Summed over the graph it is exactly D_a or D_c, respectively. All row coefficients are integers and right hand sides are L or 1, so the affine solution space is defined over Q(L). Positivity of the lengths is an open set of inequalities and can only restrict it. This does not mean every point of the space has a valid geometric dissection.

For actual intervals, each subsequent same-cap pairing adds a linear equality of two residual lengths. Thus with any specified same-cap matching the remaining scalar length space has dimension at most D_a, again defined over Q(L). In the compressed version the analogous assertion about matching residuals is valid only when all regular noncross flats are absent, or when the matching of complete noncross segments has separately been justified.

A useful cut identity: delete an edge of a crossing tree and take the subtree away from the root; subtract short-side sums from long-side sums there. If every vertex in that subtree is fully crossed, all internal crossing edges cancel and the sole external edge has length, with its appropriate sign,

    a' L-b'

where a',b' are the integer counts of the two types of sides in the subtree. For a tree with one partial root, this proves every crossing length is in Z L+Z by leaf elimination. At the root the sole residual length is aL-b for a long root or b-aL for a short root. It is strictly between zero and the length of the root side. The result is exact, not a rational approximation.

### 3.3 Paired-tree rigidity and defects 0,1,2

Call a component good if its local slack is zero. It is a tree, has precisely one partial vertex (the root), and precisely one proper noncross occurrence/segment at that root. Every other vertex is full.

Work first with actual intervals (or compressed intervals with no erased noncross flats). An inactive unsplit side has a whole length L or 1; it cannot pair with the proper residual of a good tree because pairing is same-cap and strictly shorter than its full side. If two good residuals pair, their roots are on the same cap and their lengths agree. By irrationality, equality aL-b=a'L-b' or b-aL=b'-a'L forces

    a=a', b=b'.

Thus the two trees have identical long and short vertex counts and edge counts (they need not be isomorphic as ordered trees). At slack zero ALL good components must pair in distinct equal-inventory pairs, since a return cannot pair an interval to itself. In particular the total crossing count, total active long-side count and total active short-side count are all even. This is stronger than merely knowing each cross component is a tree.

At slack D>0 define defective active components as those of positive local slack; also regard each split inactive side as defective. There are at most D defective active components. For one with slack d_H>=1 its number of residuals is u_H=p_H+z_H<=1+d_H<=2d_H. An inactive side with z_s>=1 has z_s+1<=2z_s residual occurrences. Therefore the total number of residual occurrences in defective components/sides is at most 2D. Each can absorb at most one good root residual. After removing the defective components and at most 2D additional good trees, the remaining good trees pair in equal-inventory pairs. This proves a uniform bound of at most 3D exceptional active components, not depending on m,n or k.

For D=1 the only active defect types are

    (b_H,p_H-1,z_H) = (1,0,0), (0,1,0), (0,0,1),

or all active components good and one split inactive side of one flat. In the first case a cycle flow supplies the one free length parameter and the residual is fixed by total scale balance; in the second a tree has two partial vertices and one parameter; in the third a tree has one partial vertex with two residual segments and their sum is fixed. In the inactive case the two intervals sum to the full side. For D=2 there can be two independent defects of weight 1, or one active triple of nonnegative integers summing to 2, or an inactive side with two flats. This exhausts the ways the dimension is lost, by ACT-SLACK/CF-ID; it is not a list of external matchings. If a same-cap length equation is nonconstant on a one-dimensional affine family, it kills that parameter over Q(L). A cycle flow might instead remain invisible to all residual matches, so it is not legitimate to assert that every one-slack profile has zero remaining freedom.

For compressed D_c, the local dimension and structural classification are unconditional. Pairing the residual segments needs the proviso above; in general use D_a=D_c+r_c+2r_n and the actual residual pairing theorem. This is an explicit accounting of the compression loss.

### 3.4 Parity corollary (EVEN-CF)

If W is odd then

    C_b <= W-1.                                      (EVEN-CF)

Indeed C_b<=E_x<=W. Equality with W would force E_x=W, no regular flats, and D_a=D_c=0. But the paired-tree theorem says C=C_b is even, contradicting W odd. This needs no restriction on the number or topology of the complements. More generally if W odd and D_c=0 then either there is an erased noncross regular component, or the compressed paired-tree theorem itself gives a contradiction; in the former case C_b<=W-2.

This corollary also shortens parts of the preceding PD10 proof. In R2 §3.4's W=3 four-group case it immediately gives C<=2, ruling out the W_L=2, W_S=1, C=3 class without a full-side length calculation. In R2 §3.5's W=5 five-group case four mixed disks force C>=4 and EVEN-CF forces C=4, ruling out the W_L=4, W_S=1, C=5 class immediately. The rest of that proof remains unchanged; no additional claim about (5,10)'s five-piece status.

## 4. General lower bounds from separate tip capacities

Put

    e_m=gcd(m,2), e_n=gcd(n,2), E=e_m+e_n,
    a_m=m/e_m, a_n=n/e_n,
    G=max(gcd(m,n),E), epsilon=(m+n) mod 2.

The parity of W equals epsilon. Let p,q count disks with tips exclusively of the long or short cap, respectively (opposite-cap flats are allowed), and M count disks with both tip types. Then

    p<=e_m, q<=e_n,
    S_chi<=p+q+M,
    M<=C_b<=W-epsilon.

Pure disks consume at least a_m or a_n tips of the corresponding type. Define the explicit integer

    c_* = min {t+v : 1<=t<=m, 1<=v<=n,
                       2 n t-2 m v=0 mod (mn)}.

This is the same mixed-tip minimum as R2 WCG. It can be obtained by checking t=1..m and the three possible integer differences delta=-1,0,1. It always exists, e.g. the proportional pair (m/g,n/g) for g=gcd(m,n).

Separate tip inventories and the total number of corner groups yield

    M <= B(p,q):=min(
       G-p-q, m-a_m p, n-a_n q,
       floor((m+n-a_m p-a_n q)/c_*) ).

Combining with Euler,

    R=A+W-2S_chi
     >= A+epsilon-2(p+q)-M.

Therefore define

    J(m,n)=max_{0<=p<=e_m, 0<=q<=e_n} [2(p+q)+B(p,q)].

The desired explicit numerical theorem is

    d(m,n) >= 1+ceil((m+n+epsilon-J(m,n))/4).          (CAP)

It is valid for every distinct regular-polygon pair by IRR, even with positive-area boundaries and arbitrary reflections. The maximum has at most nine terms. Only the angle minimum c_* needs evaluating; no matching, motion, or geometric search is used. If desired, the last term B can be strengthened by optimizing the linear tip weights alpha,beta>=0 satisfying alpha t+beta v>=1 for every mixed type; then M<=floor(alpha(m-a_m p)+beta(n-a_n q)). That is a finite two-variable linear program and the preceding B already uses three simple admissible weights. No claim of a global optimum from this relaxation.

Comparison to R2: J<=G+E by the first term of B, so CAP implies ICG (indeed its numerator gains epsilon). By the last term,

    J <= A/c_* + e_m(2-a_m/c_*)_+ + e_n(2-a_n/c_*)_+,

so CAP also implies WCG after its rounding. For example the following values improve the maximum of these two named numerical expressions (not necessarily every bound in the older branches):

| Pair | max(ICG,WCG) | CAP |
|---|---:|---:|
| (5,25) | 7 | 8 |
| (7,28) | 8 | 9 |
| (9,36) | 10 | 11 |
| (14,21) | 8 | 9 |
| (17,68) | 18 | 19 |

The formula remains weaker than some special terminal exclusions for small pairs. A short exact reference implementation:

    from math import gcd
    def cap(m,n):
        A=m+n
        em,en=gcd(m,2),gcd(n,2)
        am,an=m//em,n//en
        G=max(gcd(m,n),em+en)
        c=min(t+v for t in range(1,m+1)
                  for v in range(1,n+1)
                  if (2*n*t-2*m*v)%(m*n)==0)
        J=max(2*(p+q)+min(G-p-q,m-am*p,n-an*q,
                          (A-am*p-an*q)//c)
              for p in range(em+1) for q in range(en+1))
        return 1+(A+A%2-J+3)//4

The comparison table was evaluated by exact integer arithmetic. We do not announce a new catalogue upper bound or an exact minimum for any listed pair.

### 4.1 Singleton-tip full-side obstruction (SING)

Call a tip on a cap singleton if its complementary component contains exactly one tip of that cap. Consider a whole long side whose endpoints are both singleton tips. Its partner cannot be on the short cap by length; it must be another whole long side by length. ETB would force the partner's endpoints to be the very same two physical tips, impossible in a simple polygon cap cycle with at least three tips. Therefore the side must contain a refined flat.

If s of the m long tips are singleton, at least m-2(m-s)=2s-m of the long sides have both ends singleton, whence

    W_L >= max(0,2s-m).                               (SING)

The bound concerns refined flats (not necessarily true physical roots). It applies even if a nondisk component contains several boundary circuits, because ETB still holds. When all long tip groups are singleton it forces every long side to be split.

A related useful fact: if exactly one group contains two long tips and all others are singleton, a whole long side could only pair to another side incident to the same singleton tip whose two neighbors are precisely the two double-group tips. For m>=5 at most one singleton tip has those two neighbors; a side between the two double-group tips has no other such side to pair with. Thus there are at most two whole long sides. This sharper observation is not needed for the final odd proof below, but is useful for near-saturated group partitions.

## 5. DOUBLE3: a uniform improvement for m versus 2m

For m>=5 the tip congruence is

    2t-v=0 mod m.

Every mixed group has at least three tips, attained by (1,2); the pure-tip minima are m/gcd(m,2) on the long cap and m on the short. The scale satisfies

    L^2=2(1+sec(pi/m)), 2<L<3.

The latter follows from 1/2<cos(pi/m)<1 for m>=4. IRR supplies irrationality. For even m take the cyclotomic root substitution q=m-1 in conductor 2m; for odd m>=5 take q=m-2. Both are odd and coprime to 2m, and send cos(pi/m) to a number in (-1,0). Thus L^2 has a negative real conjugate; the automorphism extends to the real cyclotomic direction field (or use the same odd exponent in conductor 4m). The inherited disk-only DFA applies to connected exterior systems with all complements disks. When m is odd, neither m nor 2m is divisible by four, so the connected unique-rank-one obstruction LOW2-HT of Bounds R9 §9 applies as well. In particular a sole two-flat tip-free rank-one complement is impossible, and an annular singleton flat boundary gives a forbidden half-turn. These are paper results from the fixed input; we do not re-prove them here.

### 5.1 Even m>=8

Suppose R<=2m, i.e. k<=m/2+1. Let p,q denote pure-tip disk counts on the long and short caps, and M the mixed-tip disks. CF, S_chi<=p+q+M and Euler yield

    S_chi>=3m-R-p-q>=m-p-q,
    M>=m-2(p+q).

Indeed W>=M>=S_chi-p-q and substitute in 2S_chi=3m+W-R. Tip consumption gives both

    (m/2-6)p+(m-6)q<=0,                             (TIP-EVEN)
    (m/2-2)p<=2q.                                  (LONG-EVEN)

The first follows from 3m>=3M+(m/2)p+m q, the second from m>=M+(m/2)p. Always p,q<=2.

For m>=14 the first already gives p=q=0, as in Theory R2. For m=10 or12 a positive q contradicts TIP-EVEN, since p<=2 and the negative coefficient of p is at worst -1 while m-6>=4. Thus q=0, and LONG-EVEN forces p=0.

For m=8 the two inequalities give q<=p and p<=q. Hence p=q. If positive, both inequalities are equalities and the disk tip inventories exhaust all tips: M=8-4p, each mixed disk is of the minimum type (1,2), the pure long disks have four tips and the pure short disks eight. All these disks have odd w, by the angle parity formula (for a long half group delta=1, for a short half group delta=-1). Thus their total w is at least the number of disks 8-2p. On the other hand S_chi<=8-2p and R<=16 imply

    W=2S_chi-24+R<=8-4p.

This contradicts p>0, including p=2 (when no mixed disk remains). Hence p=q=0 also for m=8.

Now W>=S_chi, S_chi<=G=m, and Euler imply R>=2m; under the supposition all equalities hold:

    R=2m, W=m, S_chi=m.

There are m tip disks, each using exactly three tips (1,2), and each has odd w. They consume all m flats; no tip-free complement remains. N is connected because the disks are mixed. Disk-only DFA with the above negative conjugate is a contradiction.

We have proved d(m,2m)>=m/2+2 for every even m>=8. In particular d(8,16)>=6, strengthening the four-piece exclusion in Bounds R6 and the previous ICG/WCG bounds.

### 5.2 Odd m>=11: the new parity step

Suppose k<=(m+3)/2, so R<=2m+2. Bounds of Theory R2 already exclude smaller k for m>=7; to simplify the ledger we can assume R=2m+2 (for a hypothetical dissection at that bound). Alternatively an exact k-piece dissection can be increased by splitting one Jordan disk by a Jordan crosscut and transporting both parts; each remains a closed Jordan disk by the Jordan theorem. No artificial increase is needed if we simply invoke R2 DOUBLE.

Here W is odd. Put P=p+q, the number of pure-tip disks. By EVEN-CF,

    S_chi<=P+W-1,
    S_chi>=3m-R-P+1>=m-1-P,
    M>=m-1-2P.

Since each pure group consumes at least m tips,

    3m>=3M+m P>=3m-3+(m-6)P.

For m>=11 this forces P=0. Thus S_chi>=m-1 and W>=m. There can be no pure TIP GROUP even if it is nondisk: if g0>=S_chi>=m-1 and one group consumed at least m tips, the others would need at least three each, giving at least m+3(m-2)=4m-6>3m for m>=7. This uses only minimum nonempty group sizes.

All groups are mixed, with g0>=m-1. Since each contains at least one long tip, any individual t<=2. In particular 2t-v<=3<m, so no positive nonzero angle difference is possible. Their differences sum to zero; therefore each difference is zero, v=2t. The only partitions are all m groups (1,2), or m-2 groups (1,2) and one (2,4), giving g0=m-1.

W<=R-3m+2G=m+2, so W=m or m+2. For W=m+2, S_chi=m; all m tip groups are disks, each consumes at least one flat. For W=m with g0=m-1, S_chi=m-1, so all tip groups are disks, and the minimum tip-flat count is m-2 (the double group is even). In either case at most two flats are outside the tip disks. If none, all complements disks; if any, exactly one two-flat tip-free component of chi=0, because S_chi=g0. N is connected by the mixed disks. DFA or LOW2-HT excludes both alternatives.

It remains W=m, g0=m, all singleton proportional groups, each with one flat. No tip-free complement; S_chi=m-1, so there is exactly one chi-zero complement, the other m-1 disks. By SING every long side has a flat; all W=m flats are long, one per side. Each long side has at most one cross since L>2. C=C_b>=m-1 by the mixed disks and <=m-1 by EVEN-CF. Therefore exactly one long side is noncrossed and all other sides have one unit cross and one residual of length L-1.

The two halves on the sole noncrossed side must self-pair. Otherwise they both pair with residuals of length L-1, forcing their sum L=2(L-1), impossible. If the self-pair reverses directed endpoint order, its middle flat becomes a singleton actual endpoint circuit. It cannot lie in a disk, since every disk has tips. If in the unique chi-zero complement, LOW2-HT rules out both the Möbius alternative and the annular half-turn (a singleton flat has rotation pi). If the self-pair preserves directed endpoint order, its two distinct long tips and common flat belong to one complementary component, impossible because every long tip group is singleton.

This closes every W for m>=11 odd.

### 5.3 Small odd endpoints m=7,9

Here we retain the same general argument once pure-tip groups are excluded, and use only a tiny exact angle-partition computation for the exceptional pure inventories. R2 DOUBLE gives k>=(m+3)/2, so at the trial equality R=2m+2,

    S_chi=(m+W-2)/2, W odd, 1<=W<=m+2.

For a partition of all (m,2m) tips into nonempty groups satisfying 2t-v=0 mod m, retain only if g0>=S_chi, the sum of minimum w parities is <=W, S_chi minus the number of pure-tip groups is <=W-1 (necessary by EVEN-CF), and SING gives 2s-m<=W. These are necessary conditions even if some pure groups are nondisks. The complete list of retained partitions containing a pure group is:

| m | W | S_chi | Groups (t,v) |
|---|---:|---:|---|
| 7 | 1 | 3 | (0,7),(0,7),(7,0) |
| 7 | 5 | 5 | (0,7),(1,2),(1,2),(1,2),(4,1) |
| 9 | any | — | none |

Exact reproducible enumeration (only integer inventories, not return matchings or isometry data):

    from functools import lru_cache
    for m in (7,9):
        types=[(t,v) for t in range(m+1) for v in range(2*m+1)
               if t+v and (2*t-v)%m==0]
        @lru_cache(None)
        def parts(t,v,j=0):
            if t==v==0:
                return ((),)
            return tuple(((a,b),)+p
                for i,(a,b) in enumerate(types[j:],j)
                if a<=t and b<=v
                for p in parts(t-a,v-b,i))
        for W in range(1,m+3,2):
            S=(m+W-2)//2
            for P in parts(m,2*m):
                pure=sum(t==0 or v==0 for t,v in P)
                if not pure or len(P)<S: continue
                if sum((t+v-(2*t-v)//m)%2 for t,v in P)>W: continue
                if S-pure>W-1: continue
                if 2*sum(t==1 for t,v in P)-m>W: continue
                print(m,W,S,P)

For (7,W=1), all three groups must be disks, no tip-free component, and EVEN-CF gives no crosses. Then the closed owner surface cannot be connected: all complementary disks meet only one of the two exterior components. For (7,W=5), all five tip groups must be disks and the three (1,2) groups require at least three flats. At most two flats are left outside the disks. Mixed disks make N connected. Again DFA if no tip-free complement, LOW2-HT if the unique two-flat chi-zero component exists. Both impossible.

Thus for m=7,9 no pure-tip group survives. Apply §5.2 starting at P=0 and g0>=m-1, now established using the exact table. The arguments for the proportional groups, W=m or m+2, and the singleton-flat obstruction are unchanged.

### 5.4 Numerical consequences

This proves

    d(m,2m) >= (m+5)/2 for every odd m>=7.

Some comparisons to the named R2 general/terminal results:

| Pair | Previous relevant bound | DOUBLE3 |
|---|---:|---:|
| (7,14) | 5 | 6 |
| (8,16) | 5 | 6 |
| (9,18) | 6 | 7 |
| (10,20) | 6 from WCG | 7 |
| (11,22) | 7 | 8 |
| (12,24) | 7 from WCG | 8 |
| (101,202) | 52 | 53 |

The even threshold m=8 is new; even m>=14 retains R2's stronger result, not an additional increment there. The previous values are the named bounds, not a new audit of every external catalogue. For (7,14),(8,16), the complete new five-piece exclusions are unconditional at the fixed paper-interface level. No new construction is supplied, so no exact minimum is inferred. This proof gives an infinite family of strict numerical improvements and demonstrates that the CF slack/parity theory can genuinely resolve a proposed minimum equality without matching enumeration.

## 6. REL and the triangle/nonagon test problem

### 6.1 Exact small-dimensional period restriction

Fix the actual finite exterior pair data, cap alignment, and the linear parts of the owner maps. For the actual cross graph, all exterior interval lengths after same-cap pairing are an affine family over Q(L) of dimension at most D_a=W-C by LSD. Choose coordinates lambda_1,...,lambda_d with d<=D_a. In an aligned cap frame the side directions are known. Every endpoint coordinate is a cap origin plus a partial sum of lengths times known directions; it is affine-linear in these parameters.

For any fixed owner word with fixed linear parts, its translation is linear in the owner translation variables (compose or invert isometries; the coefficients are the fixed matrices). The matched endpoint equations therefore form a finite affine-linear system in the owner translations, cap origins and the d scalar parameters. This is the direct finite realization of the R1 REL membership problem. If the complement parabolic groups vanish, the actual feasible exterior affine-period image is a maximal isotropic subspace of the exterior area space, as in R1 REL. More generally its projection is the specified coisotropic space. Intersect that image with the affine period family of dimension at most D_a.

This reduces continuous length freedom before testing owner motions, and works with reflections and arbitrary actual coefficient fields. If D_a=0 the period vector is prescribed, so only the membership of a fixed vector in the actual period subspace remains. If D_a=1 the intersection with a linear subspace is empty, a point or the whole affine line (unless the period map already collapses it). If D_a=2 the corresponding affine intersection is at most two-dimensional. None of these statements assumes the actual linear owner matrices are algebraic or permits replacing them by an unrelated Galois conjugate representation. Positivity and physical realization remain further requirements; the invisible owner linear parameters and word data are not supplied by the dimension count alone.

### 6.2 Application to the exact R2 residual of (3,9)

By Bounds R9 and Theory R2 §4, a four-piece dissection would have W=4, all flats long, three cross pairs of length 1, three mixed tip groups each (1,3), two disks and one annulus; long flat allocation (2,2,0). The long sides are split 2,1,1, and exactly one unit cross on each. The two singly split sides have residual L-1, and the two noncross intervals on the doubly split side pair, each of length (L-1)/2. The prior endpoint argument leaves exactly the two long-order patterns in R2 §4.2, including the physical split-tip requirement in the first pattern.

Here no regular flats occur, D_a=D_c=1. The crossing graph consists of three components each a single edge to a short whole side. Two are good, have identical one-long/one-short counts, and the third is the defect with one root and two residual segments. Its one scalar degree of freedom is exactly the splitting of L-1; the actual same-cap pair equality kills it. Thus after fixing the remaining finite order data the exterior period vector has no scalar length freedom. This recovers the residual length argument as a direct example of LSD rather than an unrelated norm calculation.

R2 proves that the annulus's other boundary is a pure circuit of two distinct nonadjacent nonagon tips. Its linear holonomy, by CIRANGLE, is rotation by plus or minus 2*(7pi/9)=14pi/9 modulo 2pi. Its order is 9. This entails a strong new dynamical necessary condition by DENSE below: the actual relative affine owner group must have a dense subgroup of translations. In particular neither a finite/discrete actual motion group, nor a bounded or line-confined translation group, can realize the residual. This is independent of which two nonagon tips occur in that pure circuit and of all return signs.

It is essential not to infer an impossibility from density alone: the finite exterior interface tolerates infinite internal orbits, and dense translation groups are not prohibited by the dissection definition. We have not proved that the specified period vector misses REL for every actual owner word and invisible angle, nor found an all-motion finite Hall witness. Hence (3,9) is not removed from C12.

The same dynamic conclusion applies to Bounds R9's connected square/octagon W=2 infinite-linear-group residual, since an infinite linear image suffices for DENSE. No extra whole-exterior Witt test is used (BWT already explained its redundancy). Its [4,5] interval remains unchanged.

## 7. Universal radial moment obstruction and relative group geometry

Use R2 WOH in the polygon-parent case: for every nonnegative measurable weight invariant under the group generated by the relative owner motions after gauging one motion to identity, the two parents have equal integrals (if finite). The proof uses finite orbit Hall, the Følner property of the Euclidean isometry group, and null boundaries of the PARENTS. It does not assume the pieces have null boundaries. In this round we apply it to bounded-on-parent radial powers and one-dimensional projection distributions.

### 7.1 RAD for all distinct regular polygons

Normalize common area to 1. For a regular p-gon let x=pi/p, t=tan x, r its inradius, so p r^2 t=1. Direct sector integration as in R2 gives its centered radial moments

    a_p=mu_2=(r^2/2)(1+t^2/3),
    c_p=mu_4=(r^4/3)(1+2t^2/3+t^4/5).

We need the following strict monotonicities as p decreases (equivalently x increases on (0,pi/3]):

    a_p increases,
    c_p-2 a_p^2 increases.                          (MON)

Here is an elementary analytic proof. Use the convergent Laurent series

    cot x=1/x - sum_{j>=1} b_j x^(2j-1)
    b_1=1/3, (2j+1)b_j=sum_{a+b=j} b_a b_b  (j>=2).

The recurrence follows by substituting into cot'=-1-cot^2, and gives all b_j>0. Convergence for |x|<pi follows from the analyticity of cot x-1/x there (its first other complex poles are at +/-pi). In the following use 2x<pi, so all differentiated/substituted series converge.

Since tan x=cot x-2 cot(2x),

    a_p=x/(2pi) ( (4/3)cot x - (2/3)cot(2x))
       =1/(2pi) [1+sum_{j>=2} ((2^(2j)-4)/3)b_j x^(2j)].

All displayed nonconstant coefficients are positive. For the second quantity direct algebra gives

    c_p-2a_p^2= -x^2/(90pi^2) (15 cot^2 x+10-tan^2 x).

Let H be the product x^2 times the parenthesized expression. Using sec^2 x=4 csc^2(2x)-csc^2 x,

    H=16 x^2 csc^2 x-4 x^2 csc^2(2x)-4 x^2
     =15+sum_{j>=3} (16-4*2^(2j-2))(2j-1)b_j x^(2j).

The j=1 term cancels the explicit -4x^2; the j=2 coefficient vanishes. All the remaining coefficients are negative, so H strictly decreases. This proves MON.

For m<n put a=a_m>b=a_n, c=c_m,d=c_n. MON gives

    c-d>2(a^2-b^2).

If all relative motions fixed a common point o, WOH would make both radial moments about o agree. For a regular polygon centered at z and with D=|z-o|, rotational symmetry gives central mean zero, isotropic second moment and vector integral of |x-z|^2(x-z) zero. Expanding yields

    M_2=a+D^2,
    M_4=c+4aD^2+D^4
       =M_2^2+2a M_2+c-3a^2.

At a common M_2>=a, the difference of the two fourth moments is

    (c-d)-3(a^2-b^2)+2(a-b)M_2
       > -(a^2-b^2)+2(a-b)a
       =(a-b)^2>0.

Contradiction. Thus no realizing relative group fixes a common point, for ANY k and distinct regular m,n. This generalizes R2's (3,6) computation without any arithmetic hypothesis on side lengths.

### 7.2 Translation subgroup and one-dimensional quotients

Let G_aff be the group generated by the relative owner isometries, and T its subgroup of translations, identified with translation vectors. If T is trivial, the linear map G_aff->O(2) is injective. If the image contains a nonidentity rotation, the orientation-preserving subgroup is abelian, and all its affine rotations commute. Commuting with one nonidentity rotation forces every such element to fix that rotation's unique center. Reversing elements conjugate the rotation to its inverse (injectivity), so fix the same center. If there are no nonidentity rotations, the linear image has at most two elements, and the affine group fixes a point as well (a reversing element of order two is a reflection). Thus RAD implies T is nontrivial.

Suppose the real span of T is a line V. Every linear part preserves V by normality of T. The orthogonal projection to V^perp induces an isometry group of a real line. It cannot contain a nonzero projected translation: an affine isometry with preserving projection has linear part identity or reflection in the perpendicular direction, and its square is a translation whose perpendicular component is twice the projected displacement. This violates span(T)=V unless the displacement is zero. Thus the projected group is trivial or generated by a single reflection about a point a (two distinct reflections would compose to a nonzero translation).

WOH now forces equality of projected area distributions if the projected group is trivial, or of distributions folded about a if it contains a reflection. Equivalently write the scalar projection coordinate relative to a as s, let w_P(s) be the length of the perpendicular polygon slice, and in the reflection case require

    w_S(s)+w_S(-s)=w_T(s)+w_T(-s) almost everywhere.   (FOLD)

This follows by integrating every bounded even measurable function of s; Fubini identifies the projected area density. The trivial case is impossible for every distinct regular pair: the projected means agree, hence their projected centered variances would agree, but these are a_p/2 and strictly different by MON.

### 7.3 LINE for m,n>=5

For any p>=5 the central one-dimensional moments in any unit direction have variance a_p/2, third moment zero, and fourth moment 3c_p/8. Indeed rotation by 2pi/p annihilates every nonconstant angular Fourier harmonic in a homogeneous polynomial of degree at most four (the possible nonzero orders have absolute value <=4); the surviving radial angular average of cos^4 is 3/8. This argument does not hold for the triangle's third or square's fourth moment, so those cases need separate treatment.

Put a=a_m/2>b=a_n/2 and c=3c_m/8, d=3c_n/8. By MON, c-d>3(a^2-b^2). If the projected reflection exists, invariance of s^2 and s^4 forces both moments about its center to coincide. If D is the signed offset of a polygon's projected centroid from the reflection center, the moments are

    M_2=a+D^2,
    M_4=c+6aD^2+D^4
       =M_2^2+4a M_2+c-5a^2.

At a common M_2>=a the difference is greater than

    -2(a^2-b^2)+4(a-b)a = 2(a-b)^2>0.

Contradiction. Therefore the translation subgroup spans the plane for every distinct regular m,n>=5. This is a motion-family exclusion; a full-rank discrete lattice is not excluded by it.

### 7.4 Triangle/hexagon: exact folded-slice exclusion

We now handle the main pair without a negative scale-square conjugate. Normalize hexagon side and circumradius to 1, triangle side sqrt(6), circumradius sqrt(2); the parents have the same area. RAD already excludes no translations, and §7.2 excludes a trivial projection group. It remains to prove no reflected projection distribution FOLD can agree, for arbitrary projection orientations and arbitrary reflection center.

A projection density of a triangle in a direction not normal to a side is a continuous piecewise-linear tent on its support with three distinct projected vertex positions alpha<beta<gamma. Its distributional second derivative has positive atoms at alpha,gamma, one negative atom at beta. Indeed it increases linearly from zero to its maximal slice then decreases linearly to zero, with slope jump at the middle vertex. The folded density has negative second-derivative atoms at at most one DISTINCT ABSOLUTE position, namely |beta| (zero allowed); positive atoms can cancel but cannot create more negative positions. If the direction is normal to a side, the density is a linear ramp with a jump of magnitude sqrt(6) at its base and zero at its opposite vertex. Folding gives two jumps of that magnitude at opposite positions, or no jumps if the base projection is zero (the opposite jumps cancel at zero). In the latter case the folded ramp is continuous and must also be treated below.

By hexagon symmetry choose the angle theta of projection direction from a vertex ray in [0,pi/6]. At theta strictly between 0 and pi/6 the centered projections are +/-a,+/-b,+/-c where a>b>c>0 and a=b+c. All six positions are distinct; convexity gives strictly negative slope jumps at +/-b,+/-c and positive jumps at +/-a. Let D>=0 be the absolute offset of the hexagon projected center from the reflection center. After folding the possible negative absolute positions include

    D+b, D+c, |D-c|   (D>0).

These are three distinct numbers since |D-c|<D+c. The only possible cancellation by a positive atom is at |D-a|, because D+a is larger than every negative absolute position. Hence at least two distinct absolute positions of strictly negative slope jump remain. At D=0 the negative positions b,c also remain distinct. This excludes the continuous triangle tent immediately.

It also excludes the continuous folded ramp when the triangle base projection is zero: if the projected base is 0 and the opposite tip at P>0 (or reflected), the folded density is a single symmetric tent, linear on each half of [-P,P], with its sole negative slope jump at zero. More directly the base jump cancels and the two opposite reflected linear ramps meet at zero. There is no second negative absolute position.

At theta=0, centered hexagon projections are +/-a with a=1 and +/-b with b=1/2 each twice. The density is a symmetric trapezoid, constant on [-b,b], then falling linearly to zero at +/-a. Its second-derivative atoms have equal magnitudes K>0, positive at +/-a and negative at +/-b. If D=0 folding gives one positive absolute position P=a and one negative Q=b. If D>0 the two negative absolute positions are D+b and |D-b|, distinct. At most one can cancel against |D-a|, and cancellation is necessary to leave at most one. Solving the two absolute-value equalities gives precisely D=b/2 or D=3b/2. The weights cancel exactly there because the four unshifted atom magnitudes are equal. The resulting (P,Q) values are

    (1,1/2), (5/4,1/4), (7/4,5/4).

Each has Q>0, so cannot match a continuous folded ramp whose sole negative position is 0. A discontinuous folded triangle is also impossible here, since the hexagon density is continuous.

For a continuous triangle tent to have exactly one positive absolute position P and exactly one negative position Q, the middle vertex must have |beta|=Q. Each extreme must have absolute position P or Q; otherwise its positive atom has no negative cancellation partner. At least one extreme is at P. With distinct projections this means either alpha,gamma are opposite values +/-P and beta=+/-Q, or the middle vertex and one extreme are opposite +/-Q and the other extreme is +/-P. The sum of squared pairwise projection differences is therefore either 6P^2+2Q^2 or 6Q^2+2P^2. For the triangle of circumradius sqrt(2), that sum is exactly 9 in every direction: its three centered projections have sum zero and sum of squares 3 by rotational symmetry. But the displayed hexagon cases give respectively

    (13/2,7/2), (19/2,7/2), (43/2,31/2),

none equal to 9. This excludes theta=0.

Finally theta=pi/6 is the hexagon side-normal direction. Its support endpoints are +/-a, a=sqrt(3)/2, and the slice length jumps from zero to 1 at each extremal side. For D=0 the folded density has jumps of magnitude 2 at +/-a. For D>0 it has four nonzero jumps at opposite pairs D+a and |D-a| unless D=a, when the inner pair at zero cancels and only the two outer jumps of magnitude 1 remain. (Signs at negative positions are opposite the positive-side signs.) A continuous folded triangle cannot match these jumps; a triangle projected normal to a side has at most two nonzero jumps, each of magnitude sqrt(6), which equals neither 1 nor 2. All cases excluded. Equality almost everywhere of these piecewise-linear densities would imply equality of their distributional jumps, so the comparison is unaffected by values at isolated endpoints.

Thus (3,6) admits no relative motion group with translations spanning a line. Together with RAD it requires translations spanning the plane, regardless of the number of pieces and reflection choices. This is a uniform continuous-family obstruction, substantially stronger than the common-fixed-point case of R2; it does not exclude full-rank translations and hence does not prove d(3,6)=5.

### 7.5 DENSE and the boundary of invariant-weight methods

Let T be nonzero and let its closure in R^2 be H. It is a closed additive subgroup invariant under the linear image. If that image contains a rotation not of order 1,2,3,4,6, H cannot be a line or a closed subgroup with identity component a line, since such a rotation preserves no line. It also cannot be a full-rank discrete lattice: a rotation preserving a lattice has an integer matrix in a lattice basis with trace 2cos(theta) in Z, forcing order 1,2,3,4 or6. A rank-one discrete group is likewise impossible. Hence H=R^2. This uses the elementary classification of closed additive subgroups of Euclidean space; equivalently a nondiscrete subgroup containing arbitrarily small nonzero vectors and invariant under a fixed rotation of angle not 0 or pi is dense, by using each small vector and its rotated copy as a small parallelogram lattice. For an infinite linear image of a finitely generated plane isometry group, the rotation subgroup is a finitely generated abelian group of index at most two, hence infinite only if it has an infinite-order rotation. Such a rotation is covered by the same argument. Alternatively an infinite rotation subgroup itself supplies arbitrarily fine directions.

By RAD the translation kernel is nontrivial for any realizing distinct regular pair. We conclude DENSE as asserted in §0. In particular it applies to the (3,9) annular order-nine residual and to the infinite-group (4,8) W=2 residual.

There is an important limitation. If T is dense, any bounded measurable T-invariant weight is constant almost everywhere: convolve with compactly supported smooth approximate identities, obtaining continuous functions invariant under T, hence under all translations and therefore constant; take the local L^1 limit. Nonnegative general weights can be truncated to bounded ones. Thus ordinary invariant measurable weights in WOH cannot improve the equal-area condition in these dense residuals. This does not invalidate OHC's finite Hall constraints, which are not merely invariant integrals. It specifies why the next dynamical obstruction must involve local finite word/ownership information, rather than a new scalar moment. We have not obtained a uniform finite Hall witness over those dense motion parameter families.

## 8. Current classification and verification boundary

The candidate set inherited from Theory R2 remains

    C12 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(6,8)}.

The inherited exact Dudeney minimum is 4. The eleven others remain unresolved:

| Pair | Current lower | Inherited upper | New restriction this round |
|---|---:|---:|---|
| (3,5) | 4 | 6 | IRR, LSD, RAD |
| (3,6) | 4 | 5 | LINE: translations span plane |
| (3,8) | 4 | 7 | IRR, LSD, RAD |
| (3,9) | 4 | 8 | unique scalar length vector per remaining order; dense translations |
| (4,5) | 4 | 6 | IRR, LSD, RAD |
| (4,6) | 4 | 5 | IRR, LSD, RAD |
| (4,7) | 4 | 7 | IRR, LSD, RAD |
| (4,8) | 4 | 5 | infinite-linear W=2 residual has dense translations |
| (4,10) | 4 | 7 | IRR, LSD, RAD |
| (5,6) | 4 | 7 | LINE |
| (6,8) | 4 | 7 | LINE |

IRR and LSD apply to all rows, RAD to all distinct regular pairs, and LINE to both-side-count>=5 and (3,6). The upper numbers are inherited, not newly constructed. The fact that new five-piece exclusions lie outside C12 is not a four-piece classification improvement. No new exact minimum is asserted. The prior d(5,10)>=5 remains unchanged.

Principal next mathematical test: LSD/REL makes the (3,9) residual a prescribed exterior period problem with hidden actual owner matrices and words; DENSE shows that neither finite/discrete group reduction nor scalar invariant weights can close it. One needs an additional constraint linking actual free-group periods to long-interval physical ownership, or a finite Hall obstruction valid on the remaining affine families. Other low-slack profiles can use the same paired-tree defect accounting, SING and EVEN-CF. No large matching enumeration is proposed as a proof.

Verification: the small integer partition computation in §5.3 was actually executed with exact integers, giving exactly the displayed pure-group cases. The CAP examples were evaluated with integer arithmetic; the folded-slice exceptional comparisons are rational exact values. The monotonicity proof uses convergent Laurent series and explicit positive coefficients, not numerical sampling. The rest is paper proof using the fixed exterior interface and elementary graph/angle arithmetic, standard cyclotomic degree, and the inherited WOH/REL and DFA/LOW2-HT results. No Lean run, independent referee audit, or exhaustive prior-proof audit.

Only this new manuscript on the existing theory branch is written. All other research branches, Round 01/02, construction and Lean artifacts, and Context are read-only.
