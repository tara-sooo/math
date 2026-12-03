# B — round 5: reflex transfer elimination closes the flat-free triangle boundary-fork family

2026-12-03 JST. Continue research/dudeney-reflections-B. Paper-level coverage proof and executed exact finite checks. Not a Lean kernel proof or the general three-piece lower bound.

Inputs at immutable commits (paths relative to research/dudeney-reflections/ in tara-sooo/math):
- [S5] 6741d656cd8cb8b5cc9268e0d4219824e407a599, round-05-synthesis.md.
- [B4] 585cecf2c080c21a7316bdaa8c8743a6cf82f63d, B/round-04/README.md and verify.py; [B3] 59c2ce34b24dcb22da0f38c4427db08d773b4448, B/round-03/README.md.
- [A4th] a8c475e84f8b236c3c5444092dbee849413428f4, route-a-round-04.md (A17.2); [C4th] bb0d22821961c41806197a05593ee24b64f17953, C-round-04.md; [D4th] 21f2661d8a717a38bcd8b6093cbbd635fbb7fdaa, D-round-04.md; [F4th] 63af48a684d28c4c6b332dddded2ff400a95c8d2, F-round4.md; [E4.2] c4d79e9d92d10aa3742b158e1cc9d8184375ef17, E/round-04-row-certificates.md.
- Earlier F1–F3, B2, D1, A1, A11.3, C13/F10, and E2.1 at their pins in S5/S4/S3. In particular F-round1.md c1234a36aac1367c8f3e234751876c47e3e0ea09, C-round-03.md 7786ee14dcf4a598bfa995a4220368495cd82260, F-round3.md 274266c3acd8eb6dd58926305d5ace66a6a92439, route-a-round-03.md aa5d56fa435b58d9aecb69e3df61191275777413.
Relevant pinned statements inspected; not a full re-audit of all roles. No dependency on the new C18–C22 R=I proof (pending F audit), no use of J2 rows on abstract owner-free paths, no claim of literature priority. E's actual kernel-checked B3 list certificates are distinct from the coverage and computation here.

## B5.1. Main result and correction of previous residual count

Theorem. In a hypothetical three-piece common dissection of equilateral T of side 2 and square S of side a=3^(1/4), suppose neither arrangement has an internal flat material sector. If T's cut forest is the boundary fork (one valence-two root and two valence-one roots, no internal junction), no such dissection exists. Arbitrary finite bends and either determinant are allowed. This closes the WHOLE stated flat-free T-fork family by combining B3.1/B4.1 (S no interior junction) with the following proof (S has interior junctions). It does not close other T forests or the flat case.

First correct the last paragraph of B4: F2 proves that I_S=2 forces BOTH S roots to be noncorner, hence B_S=2. F3's count identity with B_T=3, C_T=F_T=F_S=0 reads B_S+2C_S=2. If I_S=2 then C_S=0. If I_S=1 and C_S=1, B_S=0 and the Euler total root valence is 3, all at original square corners. There would be 4+3=7 material piece/corner incidences, exceeding 3*2 by F1. Thus every internal S junction is reflex type (exactly one material sector >pi). No convex/reflex mixed-two-junction residual is possible. This is a direct consequence of F2/F3, not an extra graph search.

Remaining physical layouts when I_S>0:
* I_S=1, total boundary root valence 3, B_S=2. Either three simple roots (one split corner and two open-side roots) or two roots of valences 2 and 1 (both noncorner).
* I_S=2, total boundary root valence 2, B_S=2. Two simple open-side roots.
In each case there are six physical boundary vertices (four corners plus two open-side roots). T likewise has six (three corners plus one root per side).

For three simple roots, rotate square so the split corner c0 has position 0. Index corners 0,2,4,6 and side interiors 1,3,5,7 in CCW order. Three cyclic intervals between roots have distinct owners (successive owners differ at each simple root, including cyclic wrap). Each owner may contain at most two adjacent square corners. Of the ten multisets of open-side positions, only (1,5),(3,5),(3,7) pass this test. Code layouts5.py enumerates all ten, counting each endpoint corner in the closed interval; repeated side positions would mean distinct roots, and none of those survive. In the two-root cases the two boundary interval owners are distinct (at a simple root the owner changes). They cover all original corners, each at most two adjacent. Therefore the two roots must be on opposite sides: same/adjacent sides leave one interval containing opposite corners. Rotate to positions 1,5; for the valence-two fork case put the fork at 1. This yields five physical layouts total. No extra geometric premise on the cut-only arcs is needed below; A11.3 and the degree counts do give the usual star, fork-to-interior double-arc plus tail, and double-interior double-arc plus two tails. The algorithm only requires the actual local sector incidence.

## B5.2. New reflex-transfer contraction lemma: same-placement links eliminated exactly at the necessary-model level

This is the key shortening, and applies more generally than this forest pair. Suppose flat-free arrangements with all exceptional true sectors of T strictly convex, and the S exception vertices either all-convex or trivalent with one reflex sector. Keep exceptional physical vertices; compress ordinary degree-two VD paths. Angles in pi/6 units. Across an odd number of original material links, the two exceptional endpoint angles are equal and placements opposite. Across an even number, they sum to 12 and placements equal. This follows from each ordinary paired vertex replacing the angle by its full-turn complement, and each material isometry preserving the angle. Pure ordinary components without an exceptional endpoint can be set aside for the terminal necessary model only; no assumption about their existence, owner rows or geometry.

Every same-placement compressed edge must join one reflex sector to one convex sector, since both angles strictly between 0 and 12, neither equal 6. All such edges are S-S. Conversely every S reflex sector must be on such an edge (no T reflex sector). Let J be a reflex junction with angle alpha>6. Its two convex angles beta,gamma>0 satisfy
    beta+gamma=12-alpha.
The convex sector matched to alpha at another S vertex has exactly that angle beta+gamma. Direct the S-S edge from the reflex sector's physical vertex J to the physical vertex of this convex sector. Each reflex junction has exactly one outgoing transfer. There is no directed cycle: if J transfers to a convex sector at a second reflex junction J', then the sum of J' two convex angles strictly exceeds beta+gamma, because the other convex angle at J' is positive. This also excludes self-loops. A finite outdegree-one chain therefore ends at an all-convex exception vertex. In our family every such sink is on S's boundary. No upper bound on original path length is needed.

**Flag contraction.** At a trivalent J its reflex sector has two incident flags; each pairs locally across one shared ray with one of the two convex sectors' adjacent flags. The remaining two convex flags pair locally across the third shared ray. The compressed S-S edge transports the two flags of the matched convex sector at the parent to the two reflex flags at J by a single bijection, using the actual sequence of material transports and ordinary shared-ray pairings. Replace that parent convex sector by the two convex sectors of J in the order determined by these two flag identifications. Relabel incoming/outgoing flags of the inserted sectors as needed. The outer two flags of the replaced sector still attach to exactly the same adjacent local cut/terminal flags at the parent; the two inserted sectors share one new local paired flag (the actual third ray at J). This is substitution of a two-port chain into a two-port slot. It preserves the exact terminal-to-terminal traces of the flag graph after suppressing the traversed S-S links and their two adjacent local transitions. The inserted local pair is called a virtual ray at the parent; it is NOT a physical cut at that vertex.

Repeat from the leaves of the directed transfer forest towards its sinks. For two transfers entering distinct convex sectors at the same parent, the two substitutions affect disjoint sectors and can both be made; for a chain, first expand the incoming convex sector, then substitute the ordered list at the next parent, retaining internal paired flags. At termination each S boundary vertex has its original angle budget (90 or 180 degrees), and each removed reflex junction increases its eventual sink's effective sector count by one. Each original boundary cut ray and boundary terminal flag is still present and in the original relative order. All new paired rays are virtual. The unexpanded T sectors are unchanged. All remaining matched compressed edges go T-S and have odd original link count, with equal positive endpoint angles. An arbitrary actual common endpoint permutation through a compressed path is still represented by one shared two-flag exchange; independent flags are NOT chosen.

For rigor on parity and length: terminal flag walks in the old full-side model trace the endpoints of an actual full ED path, with the same original number N of material links on both tracks and a single common length. Substitution replaces only even-length S-S compressed steps by local identifications; it never deletes an original T-S compressed step. Thus the parity of the effective flag walk equals N mod 2. Terminal endpoints and their start/end roles on the actual boundary sides are unchanged, as are the terminal pair matching and association of each REAL boundary cut ray with any terminal-bearing ED path. Effective walks may be interpreted only as these traces, not as actual new piece boundary curves. All ordinary cycles and purely virtual cycles may be ignored only for this particular necessary endpoint/length model. Angle owner-turn equations, actual lengths of omitted pure cycles, and geometry at virtual rays are not claimed captured.

We have reduced all same-placement compressed links without supposing the original VD bipartite. In this family T has ten exceptional sectors. After removing I_S reflex transfers, S has exactly ten effective sectors: original exceptional count 10+2I_S minus two per transfer. Hence all new models have exactly ten compressed matched edges. Apply B4's positive-angle Hall test and flag enumeration to this effective model (same boundary angle budgets). This avoids enumerating every same-placement graph and every original sequence of words. The lemma also works with all-convex internal sink vertices if the ordered list is substituted in their local cyclic sector order, but the present checker is for boundary sinks only.

### Coverage of effective layouts

For each of the five physical layouts in B5.1, distribute I_S extra sector slots among its six S boundary vertices, allowing multiple transfers to the same sink. For one transfer there are six choices; for two there are C(7,2)=21 multiset choices. Total 4*6+21=45 effective records. Rotate square to lexicographically least sorted (position,sector count) record, yielding 18 distinct effective layouts. Do not enforce F1 corner packing on the EFFECTIVE sectors (some corners have artificial sectors and nonphysical owners). All rotations achieving this minimum are retained in the origin mapping, to handle symmetries. Geometry mask: for a vertex with original sector count p and effective d, choose any d-p of the d-1 paired rays as virtual. Every actual substitution has one such mask; extra masks need not be realizable. The remaining rays are physical, and their prefix angle sums are identical to the corresponding true prefix sums, because every substitution preserves the sum of its slot. We do not use a virtual ray as an actual direction, an actual boundary root, or a physical point. This is a necessary relaxation; no reconstruction of the expanded arrangements is required.

## B5.3. Computation: exact angle, endpoint, length, and actual-ray tests

check5.cpp is the B4 enumerator with E4.2's shorter all-positive row test. For each effective layout:
1. Enumerate every multiset assignment of S boundary vertices to the ordered T sectors. For each nonempty subset U of T vertices, require sum of S angle budgets at neighbors >= sum at U, strictly greater if some outside T sector connects to that neighbor set. This follows directly from positive angle flows. Expand every bijection to the ordered S sector occurrences.
2. Enumerate 2^10 common endpoint swaps; use actual local paired-ray flags (including virtual flag identifications from the contraction). Each terminal has two flags that must reach the two flags of the same distinct other terminal, with equal traversal parity. At most twenty compressed flag traversals in total, as in B4. Pure cycles do not invalidate this coverage. Terminal pairs are length equalities because all original sides full.
3. Twelve terminals give six pair variables in seven target-side budget rows. Use E4.2: for an independent row set P, with neighbor set Q, set y=+1 on P, -1 on Q, zero elsewhere. Each column has y-sum <=0. If y dot b>0, or y dot b=0 with at least one negative column coefficient, then positive lengths are impossible. Enumerate at most 127 nonempty P, rather than doubled 14-vertex cuts. Use [8,8,8,5,5,5,5] only to decide sign (E2.1 no root of 2p+a q in (1,4/3) for |p|<=3, |q|<=4 except identically zero). Verify every printed row witness with the actual a using exact polynomial reduction and rational interval sign; no numerical solver. No sufficiency of this test needed for elimination.
4. In verify5.py call B4's exact constraint construction on the effective record, then DELETE all tip inequalities and tip points of its possible virtual rays before checking geometry; use original physical sector counts when checking whether a tip on exterior is a genuine root. Keep actual lengths from radical row equations, forced integer pi/6 prefix directions, and actual boundary coordinates. Thus only real boundary rays in terminal ED paths are tested. Check B4's halfplane and root-identity inequalities, including equality cases, with SymPy rational row reduction / Q(a) arithmetic. If a free length dimension exceeds one, leave the record; likewise skip any direction not forced to an integer pi/6 multiple. No rejection based on arbitrary choices of free parameters, or on any artificial ray. Enumerate every possible physical origin and virtual-ray mask; combine identical rotated physical sector tuples as equivalent for these tests.

Executed counts (layout ID corresponds to output of python3 layouts5.py):
 id | angle-compatible ordered bijections | swap assignments | paired endpoints | distinct length pairings | length-unrejected full records | actual-origin/mask rejects | survivors
 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0
 1 | 111456 | 114130944 | 316 | 172 | 28 | 130 | 10
 2 | 59904 | 61341696 | 384 | 200 | 24 | 36 | 36
 3 | 59904 | 61341696 | 168 | 100 | 24 | 72 | 0
 4 | 111456 | 114130944 | 418 | 202 | 38 | 182 | 8
 5 | 59904 | 61341696 | 0 | 0 | 0 | 0 | 0
 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0
 7 | 59904 | 61341696 | 238 | 120 | 26 | 20 | 6
 8 | 111456 | 114130944 | 354 | 246 | 16 | 32 | 0
 9 | 59904 | 61341696 | 208 | 104 | 0 | 0 | 0
 10 | 111456 | 114130944 | 354 | 246 | 16 | 32 | 0
 11 | 59904 | 61341696 | 238 | 120 | 26 | 20 | 6
 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0
 13 | 111456 | 114130944 | 418 | 202 | 38 | 182 | 8
 14 | 59904 | 61341696 | 168 | 100 | 24 | 72 | 0
 15 | 111456 | 114130944 | 316 | 172 | 28 | 130 | 10
 16 | 10368 | 10616832 | 156 | 16 | 0 | 0 | 0
 17 | 162432 | 166330368 | 608 | 256 | 40 | 320 | 0
 Total 3,124,800 multiset assignments, 58,800 coarse Hall passes, 1,260,864 ordered bijections, 1,291,124,736 swap assignments, 4,344 paired endpoints, 2,256 distinct matchings counted per layout, 2,040 row cut certificates independently checked against actual a, 328 full records retained before origin/mask expansion. Across these records 1,312 actual-origin/mask cases tested, 1,228 rejected, 84 remain. Counts are not distinct physical dissections, and cases can represent multiple identical physical-origin labels; use the mask/sector tuple, not a claim of distinct geometries. In particular the S one-reflex-plus-boundary-fork case has zero survivors even before normal tests (292 origin/mask cases associated to that physical layout, all rejected). Other physical layout labels Y_1_5, Y_3_5, Y_3_7 and double_reflex retain 20,12,20,32 respectively.

## B5.4. Close the final 84 by A17's direction law, without a word-length bound

All 84 have at least one T-S terminal path (36 have two cross paths, 48 have four). We exploit the actual determinant of the ENTIRE ED transport on a path; a chosen flag swap is not itself a determinant. For a full terminal path of N material links let H be the ordered product of the relative linear maps and their inverses along the actual path. By A1/D5,
    n_end = (-1)^(N-1) H n_start
    endpoint role sign = (-1)^(N-1) det H.
Here the n are outward unit normals, with the first sign + for different placements and - for same. The endpoint role sign is + if the CCW exterior start maps to the CCW exterior start, else -. Both endpoints use one common permutation. The contraction leaves terminal roles and N parity intact. Hence compute d=det H exactly from the traced start flag and whether the terminal placements agree; no independently selected determinants. normals5.py reconstructs that role from the actual finite flags (with both flags sharing each compressed swap).

Normalize mixed signs L1=I,L2=R,L3=M as before. Let H0 be the actual transport of one T-S path with determinant d0. View S normal directions after applying H0^(-1) (this is only a normalization of normal-direction comparisons, not a new dissection). The three T outward normal angles in pi/6 units are n_i=4i-3 mod12 for rows i=0,1,2. If the anchor starts on T row i0 and ends on S row j0 (3..6), transformed S normals are n_j=n_i0+3*d0*(j-j0) mod12. Thus all relevant endpoint normals are rational-angle directions.

For T-T paths the relevant group element is H; for S-S paths it is H0^(-1) H H0; for T-S paths it is H0^(-1) H. Each belongs to G=<R,M>. Its determinant is d (same placement) or d*d0 (cross). It maps n_i to -n_j for same placements and to n_j for cross, in these normalized angle coordinates. Three exhaustive regimes:
- Same determinant maps: normalized relative maps are preserving; necessarily all d=+1 (included in the uniform test below).
- Mixed signs, nonidentity R of finite order: if any relevant group element reverses, its axis is rational-angle in triangle coordinates (maps one rational direction to another). Every reversing element is R^k M. Finite order R has rational rotation angle, so M has rational-angle axis. K0=Q(sqrt3, entries R,M) is then contained in a real cyclotomic field, totally real. C13/F10 (R!=I) gives sqrt3 a sum of squares in K0, impossible under the real embedding reversing sqrt3. Therefore all same-placement path determinants must be +1 and all cross determinants equal d0. This necessary uniform law is the general A17.2 argument, not restricted to its original forest. No universal all-angle-rational assertion.
- Mixed signs, R infinite order OR R=I: D1 guarantees H_* in G a reflection parallel to a T side. For infinite order it is the only rational-axis reflection (product of two would be rational-angle nonidentity rotation, impossible); I is the only rational-angle preserving element. For R=I this follows directly from G={I,H_*}. Thus every relevant preserving map is I and every relevant reversing map is the SAME H_* with axis angle in {0,2,4} mod6. This last case does not rely on C18–C22.
Check the uniform law and the three possible axes by modular integer operations. For axis k, a reversing map takes angle n to 2k-n mod12. No actual owner-word reconstruction, glide assumption or rationalization of the actual unknown square angle is used.

Results: every one of 84 violates the uniform law (in fact every record has at least one reversing same-placement path AND unequal signs on two cross paths). Every record also fails all three common-axis choices. Output normal_summary {('',): 84}; no unanchored case, no remaining normal survivor. This completes B5.1.

**Small exact certificate list for E.** normal_signatures.json stores 32 distinct sorted lists of six triples (first target-side row, second row, determinant) with multiplicities summing to 84; rows 0..2 T, 3..6 S. Endpoint-role extraction is from the finite graph; verify_signatures.py compares the file against extraction from all geometrical survivors, then checks independently on row triples alone. Choose the first cross triple in sorted order as anchor (different choice from normals5.py allowed); 76 records require a nonidentity preserving rational-angle transport, and the remaining 8 have incompatible reflection-axis equations (more than one required doubled axis angle, or outside {0,4,8}). This compact test needs only modular integers and sign constraints; E can formalize it separately from coverage/extraction. The 32-signature data is committed, not merely a hash. It does not by itself certify that every actual dissection yields one of these signatures; B5.1–3 and the enumerator establish that necessary coverage.

## B5.5. Remaining T-fork branch with flats reduced to one physical topology (paper reduction)

If the T boundary fork has any flat in a common dissection, it cannot be in T (no T interior junction), and F3's two-flat classification would require I_T=1. Thus exactly one S flat. Now F3 gives B_S+2 C_S=1, hence B_S=1,C_S=0. Since I_S=2 would force B_S=2, I_S=1 and the sole interior triple is flat. Total boundary root valence 3. Two roots with valences 2 and1 would include a split corner (B_S=1). The two boundary interval owners are distinct at the simple root; collectively they contain all four corners and both contain the split corner, hence at least five incidences, contrary to F1's bound of four for two owners. Therefore three simple roots, two at square corners and one open-side. Three different boundary interval owners, each has exactly two adjacent corners by total incidence count 6. The split corners must be adjacent; otherwise an interval between consecutive split corners would contain opposite corners (at least one of the two arcs between them lacks the third root). With adjacent split corners c0,c1, each of the two remaining intervals must contain one unsplit corner, forcing the open root on opposite side c2c3. A11.3 gives three arms at the flat junction. Thus only this one-flat, two-split-corner, one-open-root topology remains for T fork. It involves partial shared sides; the reflex-transfer contraction does not turn a flat split into an equal-length full ED node. Need retain actual long/short interval constraints and remote endpoint marks from B2.3/F3. No exclusion of this last flat topology yet.

## B5.6. Reproduction and provenance

Run from B/round-05 in the branch (sibling round-04/verify.py required, verified blob 537e1d48dd2cf631e8f092271966d12b8c733142; fallback b4 directory in local test environment):
    g++ -O3 -std=c++17 check5.cpp -o /tmp/b5-check
    for i in $(seq 0 17); do
      python3 layouts5.py "$i" | /tmp/b5-check > "core$i.log"
    done
    python3 verify5.py > geometry5.log
    python3 normals5.py > normals5.log
    python3 verify_signatures.py
    grep '^summary' core*.log
    grep '^TOTAL' geometry5.log
    tail -1 normals5.log

Use assertions enabled (no -DNDEBUG or Python -O); SymPy 1.14.0, Python 3.13.5 and g++ C++17 used. All commands run locally (the 18 enumeration runs parallelized in two batches, both completed); no skipped layout, sign separation failure or assertion failure. Sources committed and full remote content readback matches, each blob equals git hash-object of actual executed local source:
- layouts5.py 0a3e34e76bad2baebcf3f6da58417d07186ab27b, blob 2e5756040f70aaf9a311574e526c451615a30ac2.
- check5.cpp 47ce0a7bdfaa96c40c4cfc47c3bd73734310f224, blob 13aa1ca032512d332b7c9bbd9dd6e9b26f654443.
- verify5.py 9d9da8bf5dca21a78d8ef9269bebb6ced19e4929, blob 9f6527ce49aeb4602d85ea1b4ccf09940a83a12c.
- normals5.py 2bd0386cc8bc920b863b3431de49c9c2b751d830, blob 32d5a49acbd0af1a6b045fd0f33dba94928939d3.
- normal_signatures.json 6f345e33845f4b200b020f13672a43bb475d45be, blob f39a84f47f761bc16a27b54b3568a2a1cdef3ee3.
- verify_signatures.py 3a80489f2fe3670dba0beaf0667b5595f346f8c2, blob 72d048f62d0f48de2f35b7ca7ac66b54757d80c4.
Regenerable logs, git hash-object digests (not remote blob locators):
 core0.log 831070e4db8167a834e492f1a3a66fa45950e792
 core1.log 0c318872490bebfdf97564b435ff434593b403df
 core2.log 82675382ad8432c5931bb0d5d3db4c3b063e762f
 core3.log 8ad40c2ff67cbf03036c93c3c551633b4302b7fc
 core4.log 89814e2015cf675443e2618ff3cf43903ca46820
 core5.log e99cf7543da3eecea12eec8a214acfbfb4f0a42f
 core6.log 74e22f8c8bdb51710958f22f5db78c24f2d99d1c
 core7.log 959c05955c01b886f25ee043f636a4671cea7578
 core8.log d1435a85568741796a4db4710b67b50453ac52f1
 core9.log a63b5ef9ee26a822579287bfb05b814014e94985
 core10.log 3a865e8f2668378e764c0eb20c84a9e1b74e694d
 core11.log cf46d7646666ad5001d2440e2053e12640b8eb21
 core12.log 56a2c3e93f3b3d9d5313fe8fcec8309ad9811b0d
 core13.log 8651ae5cbc252aea95cb3229905d8f1273dceeca
 core14.log d7c6567ce224f95c06bace3fc7bcfcf58ee4030e
 core15.log 964a6dd4eccee74aab33b1594a3c19438e6d1cd5
 core16.log 84bb82ae32158da278c2c32f4bd5112c5be545c2
 core17.log bd523552b399df58fd40000e4f33a308b0be409b
 geometry5.log 9869732cf088326c0256285e7f5f7f3b0512ec57
 normals5.log a98e60653ed63b41389aadd2d71163699e9bc60a

The actual checks verify all reported row/geometry/normal rejections, not independent machine formalization of the physical coverage or the entire enumerator. No Lean changes, build, source import, shared branch edits or public submission. Send E the 32 short signed-normal signatures as a candidate small certificate checker, and F the transfer/virtual-ray parity coverage for independent audit. Next priority: the single remaining flat T-fork topology (B5.5), then split-corner T two-arc and nonflat Y families. The reflex contraction can also simplify flat-free T two-arcs when S has only reflex triples; do not impose a physical owner assignment on effective slots. General a(3)=4 remains open within this project.
