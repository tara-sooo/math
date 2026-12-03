# B — round 7: resource profiles and a small hexagon obstruction

2026-12-03 JST. Continue research/dudeney-reflections-B. Independent mathematics (including independent audit of integrator's proposed bound), exact finite necessary count checks, and reusable reductions for arbitrary bends. NOT a full three-piece lower bound for hexagon, pentagon or octagon; no Lean verification this round.

## Sources and scope

Assignment [S7]  b7b3bb8680e8c9b56df13f61608e89aa24d8c309, round-07-synthesis.md. Pinned inputs in tara-sooo/math, paths below relative to research/dudeney-reflections:
- A d3d7692a8df7eeca4dc578bfd78153637173f043 route-a-round-06.md, A23/A24/A25.
- B d616ad9f6e94c6564bc81a89598aa66b9d21c03c B/round-06/README.md, B6.1 tree routes, B6.4 length/mark bounds.
- C 0e1ef786ef92cd2f27480cf1d53c1fdcb52c92f1 C-round-06.md, C31/C32 (general field and corner conditions).
- D 8e2bafd2982e3c5fd25a639828ef8d5af4862df6 D-round-06.md, D28–32 (affine boundary invariants, scope of finite rotation conditions).
- E 83613d0b28be403fa960e604fd70c66f5a04d339 E/round-06.md, E6.1–4 (orbit charge, no two pieces). Its verified dedicated CI is reported in S7; no new CI claim here.
- F 9fc9c14ad2ca11df087162596f5e0ad584f4112f F-round6.md, F18 general resource/packing.
- Integrator f1d2bce8c8b1f5a30c3821cfe8f036bdd585e56b a110312-next-targets.md §§2–3 (general lower bound).
- Earlier F2/F3 c1234a36aac1367c8f3e234751876c47e3e0ea09; A1 d630d12c32388abfd3f3ff0b891ece289ca64f68; A19 bf157035bd7d183e99c4a660e52381512dbefe93; B4 actual length graph 79f966fe42acc91be7f24c758d918c9e95c4931f; E4.2 c4d79e9d92d10aa3742b158e1cc9d8184375ef17.

Retrieved relevant sections of all six round-6 notes and scouting note at exact pins. No claim of full cross-audit of algebraic C/D proofs. External context is known through S7/scouting ledger: kanicoro0 public triangle theorem and Kish's hexagon result with at most eight reflex corners. The new proofs below do not invoke either result, external forcing search, or any assumed reflex/bend cutoff. No new external-source research, code import, or claim of literature priority. In particular the results below are about arbitrary finite simple polygon disks, not a rerun of the external reflex-count enumeration.

Normalize S side 1, P regular n-gon equal area. Assume the actual OMA simple-polygon-disk bridge F2: regular closed finite unions of triangles, connected interiors and complements, disjoint piece interiors, finite isometry correspondence, positive area. The local one-sector and connected-boundary argument extends to arbitrary k. Keep every physical target corner once even if split. No claim for disconnected/holey pieces in resource theorems (angle congruence alone has broader scope). Use P/S consistently rather than triangle-specific vertex ownership.

## B7.1. Independent audit and concise proof of the integrator general lower bound

Let R=2(k-1), with k>=2. A24 gives R units of cut resource in each placement: inward boundary valences plus interior excess d-2. Let B_X count open-side boundary roots, C_X all-convex interior junctions, F_X interior flats, and I_X total interior excess (not number of junctions at high valence). Each arrangement has at least two distinct boundary roots J_X: otherwise the closed owner of the connected boundary minus at most one point contains the entire target boundary, separating an interior point of another piece from the unbounded complement by the polygon Jordan curve. Hence I_X<=R-2.

For n>=5, source circumradius rho satisfies rho²=2/(n sin(2pi/n))<1/2, so no piece can own opposite S corners. In particular distinct whole S sides require distinct owners, and if c_S square corners are split, 4+c_S<=2 J_S. The latter counts closed cyclic boundary intervals between roots, each containing at most two adjacent square corners. This uses actual ownership, not just an angle count.

By A24,
    n-4=B_S+2C_S+F_S-(B_P+2C_P+F_P)
        <= (R-I_S)+2I_S <=2R-2.
Thus k>=ceil((n+2)/4). For 4|n this is already 1+ceil(n/4).

For each connected true-corner VD component Z with t physical P corners and s S corners, let p,q be its P/S integer resources, m=B_Z+F_Z+2 beta_Z (beta cycle rank). A24.1–3 gives
    p+2t/n=q+s/2,   m=p+q+2-t-s >=0,
    4t+n*s=0 mod 2n.
Each corner-free component has all true degrees >=2, so beta>=1 and p=q; it need not be a single pure ordinary cycle.

Odd n: all n P corners are in Y; s is even. Eliminate q to get m=2p+4-n-3s/2, p<=R-2+s/2. Hence n+s/2+m<=2R and k>=1+ceil(n/4).

n=2 mod4: the only possible gap in k>=ceil((n+2)/4) is equality n=4k-2. It forces B_P=C_P=F_P=0, B_S=2, I_S=R-2, F_S=0, all interior S junctions trivalent all-convex (2C_S+F_S=2I_S), both boundary roots simple noncorner. The sum of all VD degree excesses is 2R-n-4-B_P-B_S-F_P-F_S=-8. Corner-free components contribute >=0, and the full congruence gives at most four corner-bearing components (t multiple n/2, s even). All four must be trees: two P-only with t=n/2=2k-1, two S-only with s=2. For a P-only tree q=p+1 and B_Z=2(p+2-k), hence p>=k-2. For an S-only tree q=p-1 and B_Z=2p-1, hence p>=1. The four p values sum at least 2(k-2)+2=R, so equality holds everywhere. Each S-only tree has p=1,q=0,B_Z=1. But B_P=0, so its noncorner root lies in S and consumes q>=1. Contradiction. This proves k>=1+ceil(n/4) also in this class.

n=4j+3>=7: try the least k=j+2, R=2j+2. Odd n yields the single source component Y above. If s=4, m<=-1 impossible. If s=0, m>=0 forces p=R-2,q=R,m=1; all S roots are in Y, none at S corners, so B_Y>=J_S>=2, impossible. If s=2, forces p=R-1,q=R,m=0. All S roots lie in Y and B_Y=0, so J_S=c_S=2, contradicting 4+c_S<=2J_S. Thus k>=2+ceil(n/4) in this class.

The integrator proof survives this audit, including its equalities and disk hypotheses. No external lower-bound theorem is needed, no new priority claim. For every n>=5 the first bound holds, and for n>=7 congruent 3 mod4 the second stronger bound holds. The only remaining n>=5 possible three-piece orders are 5,6,8. This is not a kernel verification. The triangle external theorem, if used to state a combined bound, must be attributed separately.

## B7.2. Two reusable terminal lemmas

(a) Whole-square-side resource parity. Source side b=sqrt((4/n)tan(pi/n))<1 for n>=5 (tan(pi/n)<=tan(pi/5)<1, 4/n<1). Every full ED path matches two distinct terminals at equal length. A whole S side (length 1) cannot mate any P exterior interval or a proper S subinterval. Thus it mates another whole S side or a partial-sharing terminal of length 1. There are at most F=F_P+F_S such partial terminals: charge a virtual long to a flat in its interior and a genuine short to its opposing long; two disjoint length-1 shorts cannot fit on a material side of length <=diam(P)<sqrt(2)<2, and a length-1 long has only strictly shorter shorts. This is A19.1's argument at the relevant scale; it also applies when flats interact. If W is the number of whole S sides, the number w of their partial-terminal mates satisfies 0<=w<=min(W,F), w=W mod2. In particular flat-free W must be even. For k=3, W<=3 by owner packing, so W=0 or2 in the flat-free case. W counts sides without open-side roots; split target corners do not cut the side interval.

(b) General full ED endpoint trace capacity, extending B6.1. Construct full maximal material side graph ED including long-side virtual terminals and complete short terminals at unequal shared intervals. At every true material corner there are two adjacent side flags. A material corner correspondence transports both flags; at an endpoint of a FULL shared interval the two adjacent owners' flags pair. Otherwise the flag is an endpoint of a terminal full side. Thus the flag transport graph consists of paths and cycles. A path of ED transports both terminal endpoints along two actual nonbacktracking VD walks; each true-corner correspondence provides two flag traversals TOTAL over all walks, including closed walks from pure ED cycles. Nonbacktracking follows because a shared-side transition changes actual sector occurrence; it cannot immediately undo the same material link. If a pure ED cycle exchanges endpoints its two flag traces may concatenate to one closed walk; the capacity statement still holds. Mark every terminal endpoint, retaining coincident marks as incidences. After suppressing other ordinary degree-two vertices a marked compressed edge still has exactly two total flag traversals. The compression only suppresses ordinary vertices at which both shared rays have full pairs; any exceptional or terminal-marked vertex is retained.

Given proposed paired terminal endpoints, each open trace contributes one endpoint demand between their marked nodes. For any vertex subset U within the same marked VD component,
    # demands crossing (U,complement) <= 2 |delta(U)|
and the left side is even (closed walks cross evenly, and path crossing parity equals its endpoint separation). This holds with arbitrary cycles and without an original-word cutoff. It is merely necessary. In a tree all demands have unique simple routes, and each edge must be used by exactly two routes because a nonbacktracking closed walk in a tree is impossible. This exact saturation applies also to a bridge with an acyclic component on one side, since no closed nonbacktracking walk can enter a finite tree through that bridge and exit it. Do NOT assert saturation for a bridge between two cyclic sides. This is a new safe cut pruning rule for cyclic models, and avoids enumerating independent flag exchanges in a tree. Actual endpoint parity and local sector order still matter; capacity is not sufficiency. Coincident endpoints cannot give a nontrivial closed trace inside a tree, even if their side flags differ. These lemmas require only the actual full ED incidence and local disk sectors; high-valence flat vertices do not become artificial equal-length nodes.

## B7.3. Main independent hexagon result: all six corners in one VD component force two source flats

Let n=6,k=3. Normalize S=[0,1]^2, P regular hexagon with side b=circumradius rho, rho²=2/(3sqrt(3)). Thus 0<b<1, diameter 2b<sqrt(2). Let Y be a component containing all six P corners. This is a real case restriction: for hexagon the congruence also allows two distinct source components with three corners each. We do not assume the latter absent.

Write s for number of S corners in Y. Then
    s=0,2,4;  q=p+2-s/2;
    m=B_Y+F_Y+2 beta_Y=2p-2-3s/2.
Each resource <=4. S has at least one open-side root B_S>=1 (four whole sides would require four owners).

### s=4: impossible

m>=0 forces p=q=4,m=0. All resources are in Y, hence B_S=0, contradiction. This works with arbitrary flats and bends.

### s=2: impossible, including its one-flat case

The equations force p=3,q=4,m=1. All S roots lie in Y. B_S>=1 forces B_S=1, beta_Y=0, no other open-side root or flat in Y. Since only two S corners in Y, J_S<=3. J_S=2 would force no split S corners (arc packing 4+c_S<=2J_S), incompatible with one open-side root. Thus J_S=3, exactly two split corners, and one noncorner root. The three cyclic open boundary intervals have distinct owners. Their closed corner sets have total count 6, at most two adjacent per owner; hence each has exactly two adjacent corners. The split corners c0,c1 must be adjacent (opposite split corners would bound a forbidden interval without another root), and the open root r lies on the opposite side c2c3. From the convex-minus-reflex difference 2=B_S+2C_S+F_S-(B_P+2C_P+F_P), B_S=1,F_S=0 gives C_S>=1. Euler with J_S=3 then forces precisely one all-convex S triple and all roots simple. The later argument does not need the triple's position.

The other two S corners are in one component Q, with t=0,s=2,q=0. Its p=1,m=1 forces beta_Q=0 and one noncorner root or flat in P. No remaining resources. Thus Q is a path with both S corner leaves and one P divide, by A23 (tree with only square target corners has every true angle pi/2 or3pi/2, no split S corner, no boundary fork or nonflat triple). This path includes arbitrary ordinary bends. If its P divide is a noncorner root, F=0 and W=3, contradicting B7.2(a).

If its P divide is a flat f, B_P=0,F_P=1. The sole flat splits a long material side into two complete shorts, since a shorter truncated or longer extending side would create another flat (A19/B6.1). The whole S side c0c1 has endpoint colors (Y,Y); the whole sides c1c2 and c3c0 have (Y,Q) (unordered). Full ED paired paths preserve endpoint component colors. The YY whole side cannot mate another whole S side or a proper exterior subinterval, so mates a partial terminal of length 1. A short terminal has f in Q at one endpoint, so the mate must be the long itself, with both endpoints in Y, length 1. B7.2(a) now forces c1c2 paired with c3c0 (only one length-1 partial terminal allowed). Their companion endpoint trace from c2 to c3 traverses Q through f. Its through transition at f uses the actual full shared ray between its two true sectors. Both true angles at f are pi/2 by A23, since their sum is pi. Therefore the long line carries a perpendicular cut-side arm of length 1 at f, lying entirely in P.

Disk obstruction (exact): any disk of radius rho containing a segment of length 1 and an arm of length 1 perpendicular to it from a point on the segment must have rho>=5/8. In coordinates along the segment line, the distance d from disk center to that line satisfies |d|<=sqrt(rho²-1/4) by the two segment ends. The arm tip at distance 1 from the line requires 1<=rho+|d|. If rho<5/8 then rho+sqrt(rho²-1/4)<5/8+3/8=1 (rho<1/2 would already exclude the segment). Our hexagon circumradius obeys rho²<25/64 because 128²<3*75². Contradiction. No unknown angles, affine words, or position of f along the long side needed.

### s=0: all cases with at most one flat are impossible

For s=0, p<=2 and m=2p-2>=0. If p=1 then q=3,m=0; S resources in Y (no S corners) would have to be all interior junctions, since B_Y=0, but I_S<=2. Thus p=2,q=4,m=2. All S resources in Y, none at square corners. All S roots are noncorner, J_S>=2 implies B_Y>=2. Hence exactly two noncorner S roots, beta_Y=0, F_Y=0, no P noncorner roots in Y. The two S roots lie on opposite sides by corner packing: otherwise the closed interval of the boundary between them along the longer arc contains opposite S corners. Their valences need not both be one. All S corners unsplit and outside Y. There are two whole S sides on opposite sides and four proper exterior subintervals, each with one endpoint in Y.

The four S corners outside Y cannot all be in one component: then t=0,s=4,q=0 gives p=2,m=0, a tree with four leaves and all degrees <=2 by A23. Therefore they are in two components Q1,Q2, each t=0,s=2,q=0,p=1,m=1. Each is a simple path with one P divide (a noncorner root or flat), no other exceptional vertices. All P open-side roots and flats are these two divides, and no S flats exist. There are no resources in any remaining components. Thus F can be 0,1,2.

If F<=1 then the two whole S sides must mate each other: by B7.2(a) the number of partial mates is even and <=1. Each whole side has one endpoint in Q1 and the other in Q2, since both sides' endpoint colors must agree, the four corners are distinct, and each Q_i contains just two S corners. Every Q_i now has exactly two remaining S exterior terminals with colors Y,Q_i, from the rooted sides. The two whole S sides are used and removed from further pairing.

F=0: both P divides are noncorner roots, u_i in Q_i. If u1,u2 on same P side, the middle exterior subinterval has colors Q1,Q2 with no remaining terminal mate. If on distinct sides, the two P intervals adjacent to u_i have colors Y,Q_i, sum b, and cannot mate one another because their companion endpoint trace would start and end at u_i in the tree Q_i. Hence each of them mates one of the two remaining S terminals of that color. The four S intervals have total length 2, the four P intervals total 2b; b<1 contradicts. This excludes all flat-free all-six-source-corner components, independent of which source corners are split, and of S interior topology.

F=1: one P divide u in Q1 is an open-side root, the other f in Q2 a flat. There are five whole P exterior sides of length b with colors YY, and two P intervals adjacent to u of colors Y,Q1. Among unused terminals only the flat long could mate a YY whole P side (shorts include f in Q2; S proper intervals Y,Q_i). The five whole P sides cannot pair only among themselves, hence long endpoints both Y, length b. Both short terminals have colors Y,Q2. For Q1, the two P intervals at u cannot pair with each other (u to u in tree), so both mate the two S intervals of this color, sum b. For Q2, the two shorts cannot mate with each other (f to f in tree); both mate its two S intervals, of total length 2-b. Their sum is long length b, hence b=1 contradiction. No assumption on actual lengths of long/short beyond the equality for a single flat.

**Result.** An actual three-piece common dissection of regular hexagon and square with all six P corners in one component must have s=0, exactly two P flats, no S flat, two S-only paths each containing one of those flats, and no P noncorner roots. The two P resources in Y are two simple split target corners (since two flat interior triples already use two resources, J_P>=2); both S roots on opposite sides. In S the convex-minus-reflex relation gives C_S=1, and Euler allows either one convex and one reflex interior triple with two simple roots, or one convex triple with one simple root and one double root. These are two exact inventory types, not physical existence claims.

### Further geometric reduction in the two-flat residual when whole S sides pair

If both whole S sides pair with each other, Q1,Q2 each have one through trace along a length-1 full ray at their flat. The flat has two right angles by A23. The disk argument above implies EVERY long side containing either flat has length strictly less than 1. In this case no two remaining S exterior subintervals can mate each other: if colors agree they would have to use the entire Q_i between its two S corners, passing through the flat by the sole shared full-ray flag pair; that pair is already consumed by the whole-side trace. The other two flags there are partial terminal endpoints. Hence all four S exterior subintervals must mate P partial terminals of colors Y,Q_i (P exterior all YY).

Each long side has at most two partial terminal occurrences with colors Y,Q_i: all its internal flat marks are outside Y, so each genuine short with a Y endpoint uses a long endpoint, and the long itself has colors Y,Q_i only when exactly one endpoint is in Y. This remains an upper bound with overlapping longs or multiple flats on the same side. Thus there must be two distinct long sides, each with exactly one flat, and each supplying two such terminals. In particular a same-long two-flat case is impossible: if both whole sides did not pair, they would need two length-1 partial mates charged to two distinct long sides, also impossible.

If both longs have both endpoints Y, the four matched short lengths sum to L1+L2<2, whereas the S proper intervals total 2. If only one long has both endpoints Y, there are seven YY terminals (six P exterior and that long), odd, and no other YY mate. Therefore each long has exactly one Y endpoint and one outside endpoint. Each contributes its long and its short adjacent to Y to the four S mates. The remaining short on each long, away from Y, either is a full short terminal or spans an overlap with the other long. A short cannot truncate before the long endpoint without another flat on that same long; if it extends beyond, that endpoint must be the other flat and the extending side is the other long. In that overlap case both nonY short intervals are spanned by both longs (one long starts at the other flat, and conversely), the longs are collinear on opposite material sides. The perpendicular arms from the flats then point in opposite directions, so their tips are separated by at least 2, exceeding diam(P). Thus both nonY shorts are complete terminals. They have to mate one another, forcing their common length t>0 and the nonY endpoint of each long to lie in the OTHER Q_i. The four matched lengths give 2(L1+L2)-2t=2, hence L1+L2=1+t with each L_i<1. This residual has not been excluded. Also unresolved: two distinct longs and two length-1 partial mates of the whole S sides instead of their pairing to each other. No assumption that interacting flats are always elementary. The main F<=1 exclusions above do not depend on this further residual reduction.

No proof here that the two t=3 source components cannot occur; that is the larger remaining hexagon branch.

## B7.4. Exact small resource-profile generator for n=5,6,8 (arbitrary bends)

The proof entry point profiles.py is standard-library only. It enumerates bounded EXCEPTIONAL INVENTORIES, not geometric partitions. All actual three-piece common dissections produce a record by the following map:
1. Each corner-bearing VD component contributes (t,s), positive total, summing to (n,4) across components. Enforce exact congruence. For each, choose integer p,q<=4 satisfying charge balance and compute m=p+q+2-t-s.
2. For each placement in that component a seven-entry local inventory records counts of split target corners with inward valence 1,2; noncorner roots with valence 1,2; interior convex, reflex, flat triples. The weights (1,2,1,2,1,1,1) give resource, at most t/s split corners. No other exceptional types exist for k=3 by local one-sector lemma. Set beta=(m-B-F)/2; require nonnegative integer. Unsplit corners are implicit. Ordinary bends entirely unbounded. If tree and t=0, A23 excludes split S corners, forks and nonflat triples (all true angles pi/2 or3pi/2). If n=6,s=0 and tree, all angles are nonzero multiples pi/3: at a tree edge the cut equation for 1-alpha/pi is an integer plus a multiple of 1/3 and absolute value<1, hence alpha>=pi/3. A 120-degree source corner cannot have three such sectors. This is only a necessary filter. Other rational-angle constraints not applied.
3. Sum inventories over corner-bearing components, retain <=4 resources per placement. Aggregate all corner-free components into ONE remaining inventory per placement with equal remaining p=q; this is a relaxation (does not assume they are connected). Require total J>=2 for each arrangement and cc difference n-4. The recursion prunes only when remaining minimum resources would exceed 4, and orders identical (t,s) component labels to remove equivalent records.
4. Enumerate possible S boundary root locations as cyclic ordered positions at four corners and four open sides, permitting repeated open-side index as distinct ordered roots. Assign valences and one of three owner labels to each cyclic boundary interval, with different adjacent owners, and the third distinct owner at valence-two split corner. Reject if an owner contains opposite corners or more than two. This includes every actual owner arrangement (may include unphysical combinations); no arbitrary source corner distinct-owner assumption. Calculate possible W=4-number of occupied open sides, apply B7.2(a) parity if F=0. F>0 kept even if other length tests would reject.
5. Count canonical abstract inventories only. No claim they are all realizable, or that these are distinct physical graphs. The graph edges, local material flags, exact lengths, geometry and affine words must be added for further rejection. All exceptional counts are bounded by Euler, not a limit on actual corners. Pure ordinary VD and ED cycles can occur unboundedly; they are not banned by the generator. No normal-field or external proof forcing used.

Executed result (each row corner-bearing component multiset; counts by F=0,1,2,3,4):
 n=5:
   ((0,2),(0,2),(5,0))     32 49 21  2 0
   ((0,2),(5,2))           40 42  6  0 0
   total 192 profiles, 128 global inventory pairs.
 n=6:
   ((0,2),(0,2),(3,0),(3,0))  81 89 77 20 2
   ((0,2),(0,2),(6,0))         8  5  2  0 0
   ((0,2),(3,0),(3,2))       145 196 47  0 0
   ((0,2),(6,2))              0  3  0  0 0
   ((3,0),(3,4))             68 17  0  0 0
   ((3,2),(3,2))             80 19  0  0 0
   total 859 profiles, 183 global inventory pairs.
 n=8:
   ((0,2),(0,2),(4,0),(4,0))  3  2  1 0 0
   ((0,2),(2,1),(2,1),(4,0)) 12 25  9 0 0
   ((2,1),(2,1),(2,1),(2,1))  9 14 10 0 0
   ((2,1),(2,1),(4,2))       23  0  0 0 0
   ((2,1),(2,3),(4,0))       56  0  0 0 0
   total 164 profiles, 43 global inventory pairs.

Consequences: no n=5 profile has all four S corners in the source-bearing component; no n=8 profile has six or eight source corners in a single component. The proof of the latter restrictions is the exact bounded integer/ownership coverage above (not exclusion of every 3-piece candidate). For n=6 eighteen profiles have all six source corners in one component; B7.3 removes sixteen, leaving only the two explicit F=2 inventories. The script confirms counts and their P-flat allocation. 843 profiles remain in the full hexagon relaxation, including 841 with two source-bearing components; do not equate profile count with research completion. The code does not decide whether the residual F=2 geometries exist.

## B7.5. Tighter reusable finite bounds from the actual inventories

B6.4/A24 give finite exceptional/path/length bounds; this round apply them to each retained inventory. For k=3 and total interior junction count I (both placements), B total open-side roots, F total flats, the exceptional degree sum is D=n+4+8+B+2I-F. Unmarked compressed paths incident to exceptional vertices <=D/2, with pure unmarked ordinary cycles set aside. Mark at most two additional ordinary vertices per flat (ends of the long sides; short terminal endpoints elsewhere are exceptional or another long endpoint); thus marked path count <=D/2+2F. Full ED terminal count <=n+4+B+3F, rounded down to an even integer; charge virtual long terminals to flats and genuine short terminals to their at most two collinear elementary rays. This is a bound, not automatic long/short equality. Raw signed length graph L nonpure variables <=floor((n+4+B+3F)/2), rows <=n+4+F, by suppression of degree-two opposite-sign equality rows, at most F branch rows. Pure length cycles independent and may be omitted ONLY for raw outer-length feasibility, never assumed absent for closure/holonomy. E4.2 row certificates can be applied with actual algebraic source side; do not substitute triangle-specific 5/4.

bounds.py computes maximum of each bound across retained inventories (including B7.3 pruning for hexagon). Actual output:
 n | F | unmarked paths | marked paths | full ED terminals | nonpure length variables | raw rows
 5 | 3 | 14 | 18 | 20 | 10 | 12
 6 | 4 | 15 | 20 | 24 | 12 | 14
 8 | 2 | 16 | 18 | 20 | 10 | 14

These are necessary upper bounds conditional only on an actual hypothetical 3-piece disk dissection, not counts of all words. Maxima may occur in different abstract inventories. In particular pure ordinary cycles remain unrestricted in number; they cannot be removed from field/owner constraints merely because terminal paths are bounded. Marked paths and B7.2(b) give a finite terminal-demand capacity model; for high-valence graphs in general k use actual cyclic incidences and not trivalent slot substitution unless B6.5 hypotheses hold. This is a concrete smaller interface for next-round E/F/A/C/D use.

## B7.6. Reproduction, exact provenance, residuals

In B/round-07:
    python3 profiles.py > profiles.log
    python3 bounds.py > bounds.log
    grep MAXIMA bounds.log
Both scripts executed locally with assertions enabled; optimized resource-minimum recursion finished, identical profile counts to original unoptimized run. The unoptimized repeat with redundant hexagon run timed out; replaced by resource pruning, final scripts completed. No numerical optimization or floating arithmetic; exact integer counts and geometry inequalities in paper proof. Source readback equal and matched executed local git hash-object:
- profiles.py 28b3d08107595d3aa7a9eb2bd0c99bead297741a, blob 558aa109496ee494f665d2c9668181c4e6daa83c.
- bounds.py 9e1819fb144878c8c3cf1ac2e9747c5d768043, blob 68eaf5d0f00c0dddb7922d58227a09d8dcfa5115.
Regenerable logs git hash-object profiles.log 6894ff1dfb585ec11bc8f4e0bcfa6799702ba13c, bounds.log 5adb0cfbd3e77b64ee319e1de52925040bf34ad4 (local digests, not remote blob locators).
No Lean build or whole-generator formalization; independent audit of B7.3 requested as next integration step, especially actual flag transitions at flat and further two-long residual. No external source import, shared branch/CI changes, or priority/lease/public submission.

Remaining arbitrary-angle three-piece problem: n=5 two corner-multisets above; n=6 mostly two source components with t=3 each, plus exact two-flat residual for single source component; n=8 five corner-multisets above. Next use terminal-color and degree capacity tests on the remaining flat-free t3+t3 hexagon profiles, or finish the two-flat residual with actual partial overlaps and endpoint marks. A/C/D affine restrictions are independent alternative paths, not required to be jointly solved. General lower bounds audited here, but full independent proof of a(n)>=4 for every n>=5 still not obtained. Independent triangle proof still unfinished outside B's earlier closed fork. All new mathematical results above independent of the externally published triangle and restricted-reflex hexagon results.
