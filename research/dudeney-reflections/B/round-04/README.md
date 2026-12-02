# B — round 4: close the flat-free boundary-junction / boundary-only family

2026-12-03 JST. Existing branch research/dudeney-reflections-B. Mathematical coverage argument plus executed exact finite rejection; not a kernel-checked proof or a complete lower bound.

Inputs, immutable commits in tara-sooo/math, paths under research/dudeney-reflections:
- [S4] dace6bc7dde0e4a58d646078647d4e1ee368990e, round-04-synthesis.md (B assignment and J1/J2).
- [A3] aa5d56fa435b58d9aecb69e3df61191275777413, route-a-round-03.md, especially A11.3 (constant owner-pair on cut-only arcs, no self-return to a fork).
- [B3] 59c2ce34b24dcb22da0f38c4427db08d773b4448, B/round-03/README.md, B3.1 and paired flags/cut proof.
- [C3] 7786ee14dcf4a598bfa995a4220368495cd82260, C-round-03.md (C13, C16–C17); [D3] 86ecb35fb56036570aa88def14c1dc4d942b6cfd, D-round-03.md (D9–D12, D14); [E3] 92717455d68013b14a4f005ca4a526c4baa47738, E/round-03.md (support closure); [F3rd] 274266c3acd8eb6dd58926305d5ace66a6a92439, F-round3.md (F10, F11, audit).
- [E2] 22da9535db2153e90124cb32e4fe0319893edb4a, E/round-02.md, E2.1 length-only sign stability; first-round F1–F3 and B1–B4 at pins in earlier syntheses. F3 below denotes the first-round flat/convex-reflex count, not F's third-round note.

Reviewed relevant third-round statements/scope; no claim of full independent cross-audit of all roles. D11/J2 require actual owner/affine words. This round excludes the family in a strictly weaker necessary relaxation without using those tests; no inference from arbitrary flag permutations to actual affine words, and no redundant B3.1 enumeration. Upstream definition/license retrieval now reported recovered by S4/E; no source copied here or Lean build performed.

## B4.1. Theorem and exhaustive physical layout reduction

In an actual three-piece common dissection of T of side 2 and square S of side a=3^(1/4), assume both placements flat-free and T has no interior junction, three noncorner boundary roots (one with two cut rays). If S has no interior junction either, there is no such dissection. Arbitrary finite ordinary bends and both determinants are allowed. Proof combines B3.1 for four simple S roots with the new exhaustive rejection below for three or two S roots.

Use F1/F2 (every piece has a simple polygon boundary, each T corner has one distinct owner, no piece contains opposite S corners) and F3. Since B_T=3, C_T=C_S=F_T=F_S=0, the convex-reflex count identity yields B_S=2. Euler gives total internal cut valence at boundary roots 4; each root has valence 1 or 2 by one-sector lemma. Thus there are exactly these possibilities:
- 4 roots, all valence 1, two at S corners: B3.1 already rejects.
- 3 roots, one valence 2, two valence 1, one at S corner.
- 2 roots, both valence 2, both noncorner.

In T one root lies in each side interior (otherwise one piece contains both T corners); after cyclic labeling the double root lies between t0,t1, then u and v are simple roots on the next two sides. In a finite cut-only graph with no interior junction, no isolated ordinary cycle can occur since full graph connected. By A11.3, an arc between exceptional roots with only ordinary intervening bends separates a constant unordered pair of owners and cannot return to a different ray of the same root. Thus the three-root forest is a fork: both arms connect the double root to a different simple root. Its three cyclic boundary intervals have three distinct owners, with the middle sector at the fork belonging to the owner of the opposite boundary interval. The two-root case consists of two arcs between the two double roots; the two outer boundary intervals have distinct owners and the middle owner touches both roots but no open exterior side. Both outside owners contain all corners on their boundary interval; each can have at most two adjacent S corners. The two roots must therefore be on opposite sides, since distinct roots on the same or adjacent sides leave a boundary interval containing opposite corners. Rotate to sides 0,2.

For the three-root case rotate the single split corner to c0. Use cyclic positions 0,2,4,6 for square corners, 1,3,5,7 for interiors of sides 0,1,2,3. Enumerate all ten multisets of two open-side indices and each of three choices for fork occurrence. Repeated side index denotes distinct roots in cyclic order. Label the three cyclic intervals with distinct owners; count each corner in the closed interval of its owner. If the fork lies at c0, also include c0 for the opposite-interval owner (middle sector). Reject if any owner would contain opposite corners. The executable layout generator yields exactly six layouts:
    fork_1_5_1, fork_1_5_2, fork_3_5_1, fork_3_5_2, fork_3_7_1, fork_3_7_2.
Notation: two open-side positions and fork index in ordered list (c0,r,s). In each survivor the fork is noncorner. The lens case has opposite-side fork roots, records [(0,1),(1,3),(2,1),(4,1),(5,3),(6,1)] (position, sector count).
The coverage does not require fixing the assignment of S owners to T labels, since all sector matches and endpoint exchanges are allowed below. Reflection of layouts not factored out; all six are tested. Actual cut graph may bend arbitrarily. No other physical arrangement of these roots is needed for the necessary model.

## B4.2. Generalize the generator; avoid specialized angle-tree casework

Each placement has six exceptional exterior physical vertices and ten true material sectors. All sectors at those vertices are strictly convex. All interior vertices are ordinary bends; straight subdivisions can be suppressed. As in B3.1, compress maximal ordinary paths in VD. For a path between exceptional vertices, if its original link count is even, the endpoint angles sum to 2pi (odd number of ordinary complementary transitions), impossible for two convex sectors. Hence it has odd length, opposite placement endpoints and equal endpoint angles. Every exceptional sector has one matched compressed edge, so an actual common dissection induces a bijection of the ten ordered T sectors to the ten ordered S sectors. Pure ordinary cycles have no exceptional endpoint; we impose no restriction on their angles/lengths/owners. No path-length or vertex-count cutoff.

Instead of manually classifying every connected angle graph (the previous generator required that for B3.1), enumerate all multiset assignments of S physical vertex labels to the ten ordered T sectors. A T subset U has neighboring S vertices N(U). If each compressed edge carries a strictly positive angle, the sum of S angle budgets in N(U) is at least the sum of T budgets in U, and is strictly greater if there is an edge from any T vertex outside U into N(U). Otherwise no solution. Units pi/6: budget 2 at T corners, 3 at S corners, 6 at noncorner roots. check.cpp checks all 63 nonempty subsets with integers. This is merely necessity; no sufficiency or max-flow algorithm is invoked. Next enumerate all permutations among the distinct S sector occurrences at each vertex. This covers every actual bijection without assuming any prescribed owner words. The total number of ordered bijections would be 10! before Hall pruning. For each surviving bijection enumerate its 2^10 common flag-exchange assignments, allowing any actual compressed-path permutation and possibly more.

Local flags follow the cyclic order of each convex wedge, from backward incoming exterior ray to forward outgoing exterior ray (clockwise around the occupied wedge). Pair consecutive sectors' adjoining flags across their genuine shared cut ray. The two outer flags belong to the preceding/following exterior terminals. Flat-free means all shared sides are full: no unequal maximal sides are identified by the graph. A compressed VD edge has one two-element bijection on flags. The matching of corner flags and local cut pairing form a degree-one/two graph, with boundary flags as degree-one ends. Trace each boundary flag to its terminal at the other end; a component starting at a leaf cannot enter a cycle. There are at most 20 traversals across compressed edges in all disjoint flag paths (each of ten edges provides two flag matches), and at most 20 in any individual traversal. The checker bound is on compressed steps, not original words or bends. Both flags of one exterior terminal must reach the two flags of one different exterior terminal; their original material link counts agree, so their compressed-step parities agree (each compressed edge has odd link count). Involution of pairs is tested. The full ED path giving those traces preserves length and each of its actual local full cut sides has that same length.

There are exactly twelve exterior terminals in these cases. A passed flag assignment yields six paired lengths; the seven outer-side rows impose Ax=(2,2,2,a,a,a,a)^T, each column having two positive incidences. Use E2.1's cut necessity at 5/4 solely for this RAW length system. In the signed-row double cover, a closed-outgoing cut with positive supply, or zero supply and a positive incoming arc count, contradicts strictly positive flow. The required supply 2P+aQ, |P|<=3, |Q|<=4, has constant sign on 1<a<4/3. check.cpp caches a specific rejecting cut for each distinct length pairing. It prints all remaining flag assignments (not just one per length pairing), because their geometry differs. No claim that passing the cut test means a physical realization. For actual geometry always use a, never 5/4.

## B4.3. New necessary geometry: forced terminal-bearing ray containment and endpoint-root identity

The previous angle/length filter leaves candidates. Use actual cut rays, without reconstructing the whole material boundary or relative isometries.

For a recorded sector bijection, solve the integer linear equations for its ten angle values (angle sums at physical vertices). Angles constant on that affine solution space are rational. At each boundary root, every cut ray has direction given by rotating the backward incoming exterior ray clockwise by the sum of the preceding consecutive sectors. If that sum is forced and an integer multiple of pi/6, its unit vector is exactly one of twelve directions in Q(h)^2, h=sqrt(3)=a². Even if an angle component has unforced variables, we can use any forced prefix sum; unforced directions are skipped rather than approximated. The position p of a root is the sum of preceding exterior segments in their actual cyclic order, starting at (0,0). A cut ray reached by a boundary flag trace has length ell of that same terminal ED path. Its tip p+ell*d must be in the appropriate target. This is the end of the first straight shared material side, not necessarily the end of the entire bent cut arc. Other cut rays in pure length cycles are not constrained by this test.

Normalize T=(0,0),(2,0),(1,h) and S=[0,a]^2 in separate coordinates. Exact containment of a tip (x,y):
    T: y>=0, h*x-y>=0, h*(2-x)-y>=0.
    S: x>=0, y>=0, a-x>=0, a-y>=0.
Moreover, if a tip is on the target exterior, then that point must be one of the actual marked boundary roots (not an ordinary point of a side or an unsplit corner). The open shared ray goes strictly inward from a genuine root, and its positive-length last part is a cut edge separating two pieces. If its endpoint is on the exterior, it has an incident internal cut ray there, by definition a root. No geometric generic-position assumption.

Solve Ax=b exactly over Q(a), not the surrogate 5/4. In all 204 records that pass paired flags and raw cut tests, the exterior lengths are either completely fixed or have one free real parameter. The code uses non-strict length positivity for the containment constraints (a relaxation). For fixed directions the tip inequalities are affine in that parameter. For c*t+d>=0 and e*t+f>=0 with c>0>e, their positive combination gives -e*d+c*f>=0. A negative value rejects. If zero, both original inequalities are equalities; t=-d/c is forced. At that value check every tip inequality and exterior root identity. This handles degeneracies without excluding valid boundary coincidences.

Exact arithmetic: SymPy rational row reduction, polynomial reduction modulo a^4-3, field inverse by polynomial extended Euclid. For sign of a reduced nonzero polynomial degree<=3, start with rational bounds 1316/1000<a<1317/1000 (fourth powers exact). Bound each monomial according to its coefficient sign. Bisect by exact fourth-power comparison until the sign separates. A zero remainder is exact equality; irreducibility of X^4-3 (Eisenstein at 3) ensures no other zero. A hard limit of 100 bisections raises failure rather than deciding a sign; no failure occurred. This is not floating point. Code skips unforced rays and permits extra unphysical candidates, so rejection implies actual nonexistence.

## B4.4. Results and direct paper proof of the last four equality cases

Executed both the C++ enumeration and the separate Python verifier, using g++ C++17 and SymPy 1.14.0. Counts by layout:
 layout | ordered angle-compatible permutations | flag assignments | paired endpoint | distinct tested pairings | uncut-rejected records | distinct surviving pairings | cut certificates
 fork_1_5_1 |111456|114130944|316|172|28|20|152
 fork_1_5_2 |111456|114130944|418|202|38|18|184
 fork_3_5_1 |111456|114130944|354|246|16|12|234
 fork_3_5_2 |111456|114130944|354|246|16|12|234
 fork_3_7_1 |111456|114130944|418|202|38|18|184
 fork_3_7_2 |111456|114130944|316|172|28|20|152
 lens |162432|166330368|608|256|40|32|224
 Total flag assignments 851116032; paired 2784; distinct pairings counted per layout 1496; 1364 rejected by cut; 132 distinct surviving pairings represented by 204 complete flag records. The verifier checked every cut against the actual a, and every one of the 204 records against exact geometric inequalities. All pass the rejection verification: 200 have fixed lengths and a negative halfplane polynomial; the remaining four have one free length parameter and fail exterior root identity. No candidate remains.

For a concise independent explanation of those four, up to mirror symmetry the triangle exterior terminal lengths in cyclic order are
    (2-t,t,1,1,2-t,t).
The relevant length-a ray leaves the base fork at (2-t,0) with direction (-h/2,1/2) (150 degrees from +x). The left triangle-side inequality at the ray tip says 2-t>=2a/h=2a³/3. On the square, the forced ray at the split corner has length 2-t and a 60-degree direction from the positive horizontal axis (mirror: 30 degrees); projecting onto the nearer corresponding axis gives (2-t)h/2<=a. Thus 2-t=2a/h and t=2-2a³/3. The triangle ray tip is exactly (a³/6,a/2), on the left side. Its distance from the left base corner along that side is a/h=a³/3, whereas the only actual root on that side has distance t from that corner. Equality would give a³=2, false since a^12=27>16=2^4. The tip is not a target corner (0<a/2<h). Therefore it is a nonroot boundary point, impossible. For the reflected orientation the variable is complemented, the base tip is (2-a³/6,a/2) and the corresponding right side gives the same contradiction. The four actual records (layout, mask) are fork_1_5_1/194, fork_1_5_1/631, fork_3_7_2/392, fork_3_7_2/829. The verifier logs the exact active inequalities forcing the parameter (it may use an equivalent constraint at a square fork rather than the split corner) and the tip.

This closes the three-root and two-root S cases. Together with B3.1's four-root result, it eliminates the entire flat-free T boundary-junction / S no-interior-junction branch, conditional on the paper-level topology lemmas and B3.1 exhaustive proof. No need to enumerate owners, signs, pure ordinary cycles or J2 rows in that branch. In particular the new geometry certificate is stronger than independent angle and length feasibility, and handles the equality cases where a non-strict width bound alone cannot reject.

## B4.5. Reproduction, artifact and status

From B/round-04 (all code in this directory):
    g++ -O3 -std=c++17 check.cpp -o /tmp/b4-check
    for layout in $(python3 layouts.py | cut -d' ' -f1); do
      python3 layouts.py "$layout" | /tmp/b4-check > "$layout.log"
    done
    python3 verify.py > geometry.log
    grep '^summary' *.log
    grep '^verified' geometry.log
    grep 'nonroot' geometry.log

Python dependency SymPy 1.14.0 (used only for rational algebra; no numerical solver). Do not run Python with -O or compile C++ with -DNDEBUG; assertions are checks. Source commits and blob hashes, compared against executed local git hash-object and full remote readback:
- layouts.py 69e08e181fd0f23336a260630b3fb4865c8bba07, blob 60d5b9c79469fb1ae41427f29e6edb5dd1e2723d.
- check.cpp da9b766aa9225ca27b139b77115722bc2ff4cf16, blob f8f2c1a907840a41fe1dcc58088497be8db81158.
- verify.py 0e61165a662b921f193dafb3b6020dcdf5d4febe, blob 537e1d48dd2cf631e8f092271966d12b8c733142.
Full certificate logs regenerable; observed git hash-object digests (log names, not remote blob locators):
- fork_1_5_1.log c63a4428403e1afd2ba62912418d7fb057984355
- fork_1_5_2.log 7aa6c106968e2b56e6863f742c016a4ab946de83
- fork_3_5_1.log a6aeb090e7a01cb26c4884d620a17ac589bc4c52
- fork_3_5_2.log 98d732a8213072be1576c4433691c43220fb65cf
- fork_3_7_1.log 269f80e3cd07cd6127a54b0cd04cf87b0cd4bc06
- fork_3_7_2.log 574d716d86bb7e57998bb6f21ee1408845deb695
- lens.log 186b32fea2d7f9b2d4f7109c2667aceedf0c4714
- geometry.log bc6246b86bd1edfb738197412dd84cdcafa86d8f
The log verifier checks witnesses, not independently all enumeration coverage; proof of coverage is sections B4.1–2. There is no formal proof checker or Lean run. E should consider finite cut checker for B3.1/B4 first, then exact geometry witness verification; no explicit obligation to build the complete enumerator in Lean before integrating mathematical reductions.

Remaining for B: T boundary-junction with S interior junction(s), then other forests and partial overlaps. By F3 in this T flat-free branch B_S+2C_S=2 if S flat-free; if C_S=1,B_S=0, corner incidence bound forces I_S=2 (one convex and one reflex) and exactly two simple corner roots. If C_S=0,B_S=2, S can have one or two reflex junctions. Compression no longer necessarily bipartite because a reflex exceptional sector can match a convex sector in the same placement; do not reuse this generator unmodified. Extend halfplane/tip-root tests to interior junction marks after proving actual incidence coverage. No claim on full mixed-sign impossibility, no public submission, no shared-branch/CI changes.
