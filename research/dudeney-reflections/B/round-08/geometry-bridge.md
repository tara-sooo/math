# B8 — finite refinement, parity boundary cycles, and actual resource interface (G1–G3)

2026-12-03 JST. Independent paper proof and exact finite regressions for E's Lean implementation. Not a Lean-checked extraction theorem. This replaces BOTH general planar Euler and F2's Jordan separation argument by finite refinement and cycle masks. It does not assume pieces are simple polygons.

## 1. Inputs and scope

S8 f5868d0a410458f5e3f9f893a97613f818738c1c round-08-synthesis.md, paths under research/dudeney-reflections/ in tara-sooo/math. Read actual E/ResourceBounds.lean and E/AreaBridge.lean at 4f58a2a2d71d9553eb0135f0c4e48c611dc44d5d, E's local model (not literal imported upstream); F21.1 at 2a918cdfec593ef58766a829172a2b86e77c8369 F-round7.md; A24 at d3d7692a8df7eeca4dc578bfd78153637173f043 route-a-round-06.md; B7 at 33aa3f90f4a9330615dbf92e7b59cf2b369c4ede; F2 c1234a36aac1367c8f3e234751876c47e3e0ea09 F-round1.md. Arithmetic E7.1 requires resource equations and component conditions, not a particular proof of Euler.

Model: K full-dimensional compact convex polygon in R² with finitely many genuine vertices, covered by finite closed pieces P_i, each finite union of closed possibly degenerate triangles, P_i=closure(int P_i), connected interior and connected complement, pairwise disjoint interiors. Second arrangement isometric images of same family with analogous cover, in particular square. Arbitrary reflections, no convexity of pieces or bound on bends. These are S8's stated OMA set hypotheses; the upstream pinned statement fad632af83f3720a53eeb3140142299ef4c8a61d was requested twice via GitHub this turn, both 429 queue timeout. Literal upstream Lean instantiation G0 is not asserted; use recovered source in E's provenance. This proof is for the explicit set hypotheses above.

Discard empty pieces simultaneously in both placements. Regular closure implies empty interior iff empty piece. Remaining count k<=original count; nonempty piece contains open ball and has positive area. Convex target positive area implies k>=1. For n>=5 vs square, k=1 impossible by isometric genuine corner counts, or strict diameter packing. No lower bound on Nat sInf of empty feasible set.

## 2. B8.1. Construct conforming finite triangular refinement

### Degeneracies and initial data

For regular closed P represented by a finite union of triangles, U union of nondegenerate ones is closed; D union of degenerate ones contained in finitely many straight lines (any containing line for singleton). Finite union of lines has empty interior: in any open disk choose a smaller disk avoiding the first line, repeat finitely. The open set int(P) minus U lies in D, hence empty. Thus P=closure(int P) subset U; reverse inclusion immediate. Degenerate triangles may be discarded; regular closure is essential. Nonempty pieces remain nonempty. Overlaps within one owner's input triangles allowed. Every triangle lies in K by cover.

### Refine by full support lines

Collect all support lines of nondegenerate input triangle edges, and K side lines, deduplicate. Start with K as one convex cell and its cyclic boundary edges and vertices. Maintain full-dimensional closed convex cells with disjoint interiors covering K, shared sides represented by SAME elementary interval lists on both incident cells. Collinear marked vertices permitted. Mesh vertices are actual points with equality, edges nonzero segments, distinct edges intersect only at shared endpoints.

For each line L:
1. Insert a mark in relative interior of every elementary mesh edge crossed by noncoincident L (at most one point per edge). Split in both incident cells, or one at target boundary. Each operation adds one vertex and one edge, no cell.
2. For each cell whose interior meets L, split into its two closed half-plane intersections. Common chord has distinct endpoints in the marked boundary, open chord in cell interior. Add one chord edge: +1 edge,+1 cell, no vertex. If L misses interior (touches a vertex or lies along side), no split. Chords in different cells have disjoint interiors. Coincident support lines require no infinite family of marks. Existing endpoint coincidences retained once.

This finite induction handles all noncollinear intersections, collinear overlaps and endpoints at which actual owner incidence can change. No generic-position assumption. Full line extension adds artificial edges, later discarded. Initially V=E=#genuine K vertices, C=1. Operations preserve connectedness and E+1=V+C.

Every open final cell has constant signs relative to input support lines, so either lies in interior of an input triangle or misses it (triangle intersection of three half-planes). Cover and disjoint interiors give exactly one owner of open cell; closedness includes boundary in that owner. Conversely interior points of P_i off the finite lines are dense in its interior and lie in i cells; finite closed union of those cells and regular closure imply equality P_i = union of closed i cells. This proves actual material extraction, not counting input triangles as independent pieces.

For each cell with m elementary boundary edges choose strict interior point (mean of all distinct boundary vertices works for full-dimensional convex cell), fan to all boundary vertices. The m triangles nondegenerate, meet face-to-face, cover cell. Adds +1 vertex,+m spokes,+m-1 net cells. Thus for final mesh,
    E+1=V+T,                                                  (1)
T number of refined triangles. Mesh connected; every edge incident to exactly two distinct triangles if interior, one if exterior. Add exterior symbol * as second face across exterior edges. Each triangle has three distinct edges forming a graph cycle. No planar graph embedding theorem used.

### Actual connectedness implies dual reachability

Dual adjacency on refined triangles plus * across elementary edges. Full dual connected. For each owner i:
(D-in) induced subgraph of i-labelled triangles connected.
(D-out) induced subgraph of non-i triangles plus * connected.

Proof: connected open U in plane polygonally path connected since equivalence classes of finite polygonal paths in U are open (small disks), and connectedness permits only one class. For endpoints in triangle interiors or outside K, take path in U. Compact trace in open U permits sufficiently small perturbation of intermediate vertices preserving containment (positive distance from closed complement, or finite disk cover). Subdivide first if no intermediate point. Choose intermediate points avoiding finitely many forbidden lines so no segment passes mesh vertex or lies in edge line; choose sequentially with additional finite constraints for final fixed endpoint, possible in any open ball. Thus crosses finitely many elementary edges transversely away from vertices. Gives finite dual walk, portions outside K denoted *. For full dual take whole plane. For D-in use int(P_i); cannot enter other owner triangle interiors. For D-out use open connected complement of closed P_i; every non-i triangle interior is outside P_i by exact closed triangle representation, and outside K lies there. Path avoids all i triangles and edges contained in P_i. Hence every non-i triangle reaches *. Merely connected union of closed triangles would not suffice: use connected interior AND complement. The perturbation changes auxiliary path, not actual input geometry.

## 3. B8.2. Finite parity theorem replaces Jordan and planar Euler

### Elementary connected graph lemma

For finite nonempty connected undirected graph with V vertices and E edge occurrences, distinct endpoints (parallel edges allowed), even masks = subsets of edges of even incident degree at every vertex. Exactly 2^(E+1-V) such masks. Grow spanning tree by adding edges from reached to unreached vertices until all reached (connectedness). Tree has V-1 edges, unique paths. Choose arbitrary bits on non-tree edges. For each chosen edge toggle it and unique tree path between its endpoints (symmetric difference), giving even mask with exactly those non-tree bits. Two even masks with same bits differ by even subset of tree, necessarily empty (nonempty edge forest has leaf). Bijection. Nonempty even graph contains a simple cycle subset: positive degrees >=2, extend path until repeated vertex (retain edge IDs; parallel case length2). This is elementary finite graph theory, no topology theorem.

### Unique triangle boundary sum

For Boolean label x:T->Bool extend x(*)=False. Define boundary mask d(x)(e)=xor of bits on the two incident faces. This is symmetric difference of selected triangle boundary masks, even since each triangle cycle contributes degree2 at its vertices. If d(x)=d(y), their xor is constant across full dual and zero at *, so x=y. Thus d injective. Domain has 2^T elements; by (1) and spanning-tree lemma the connected mesh even masks have 2^(E+1-V)=2^T elements. Hence bijection. In Lean may use finite Bool function equivalence and cardinalities, without homology library. Exterior bit must be fixed false.

### Owner boundary minimal even mask => one simple cycle and one sector

A_i=d(1_{label=i}) nonempty by injectivity and nonempty owner. If even Z subset A_i, write Z=d(x). At every edge outside A_i incident nodes both i or both non-i, so their x bits equal. D-in makes x constant on i, D-out makes x=False everywhere outside i. Thus Z=empty or A_i. Nonempty even graph A_i contains a simple cycle subset, which must be all A_i. Hence A_i is a single connected simple polygonal cycle.

To identify actual boundary: interior of refined triangle has membership according to label. Relative interior of elementary edge is owner i boundary exactly when one side i, other not i, including exterior. At mesh vertex choose sufficiently small disk avoiding all nonincident triangles (finiteness and compactness); incident triangles give cyclic wedges with disjoint open angles covering full turn in interior, or K wedge plus exterior wedge at boundary. Vertex is owner boundary iff some wedges i, some not. Incident A_i edges exactly transition rays of cyclic binary owner word. A_i degree2 gives exactly two transitions; a nonempty proper cyclic binary word with two transitions has exactly one contiguous occupied run. Thus actual local single-sector property, also at tangencies and split corners. No isolated boundary remnants, by closed triangle representation and regular closure. Cycle embedded because mesh segments meet only at common endpoints. No Jordan/Schoenflies theorem, no a priori simple polygon. Need not prove a homeomorphism to a disk or classify its topological face for resource counting. With D-out removed a ring owner can have two even cycles; D-in removed a disconnected owner can likewise violate minimality.

### Actual cut graph resource Euler identity

Kcut = elementary edges with distinct owner labels on sides (* exterior owner), and their incident vertices only. Union of all A_i, includes connected target boundary. Owner adjacency including * connected by quotient of full dual. Each A_i connected and adjacent owner cycles meet along common change edge. Every owner linked by such chain to exterior cycle. Thus Kcut connected.

Every even mask of Kcut extended by false to full mesh has unique triangle bits. They agree across same-owner adjacencies (edges outside Kcut); D-in implies constant per owner. Conversely arbitrary owner bits give even boundary mask supported in Kcut; unique by injectivity and nonempty owners. Even masks of Kcut therefore biject with Bool^k. By connected graph lemma and equality of cardinalities:
    E_cut+1=V_cut+k.                                        (2)
This is the required Euler count without assuming number of topological faces or invoking planar Euler.

Every boundary vertex has two exterior edges and r>=0 inward edges, cut degree r+2. Interior vertex lies on an owner cycle, cut degree d>=2. Degree2 bends and straight subdivisions cost zero. Handshake and (2) give
    sum_boundary r + sum_interior,d>=3 (d-2) = 2(k-1)=R.      (3)
No need to suppress artificial degree2 marks for this proof; owner-neutral edges already absent. If compress later, each degree2 subdivision removal decreases both V,E by1.

At least two boundary roots for k>=2: if at most one, cyclic list of target exterior edge labels changes at most once. Cannot change exactly once, so all exterior edges one owner i. Non-i triangles exist and cannot reach * in D-out, since final edge to * has inner owner i. Contradiction. Real root has different exterior adjacent owners: if equal, that owner would have two occupied runs separated by other interior owner and exterior wedge, contrary to one-sector. Each cyclic open arc between roots has one owner, closed arc belongs to it by closedness. This also replaces Jordan separation in two-root lemma and supplies G4 arc interface.

## 4. B8.3. Intrinsic corners and actual VD multigraph (G3)

Construct separate refinements in each placement, not assumed aligned. Intrinsic true material corners of owner i = its boundary points with single sector angle not pi; finite subset of mesh vertices, independent of artificial marks. Isometry g_i maps these sets bijectively, preserving angle and convex/reflex class, reflections only reverse order. Use edge type disjoint union over owners of their intrinsic corners in P. Edge (i,x) endpoints (P,x),(S,g_i(x)), carries same actual alpha/pi in (0,2) excluding1. Vertex type physical points in respective placements with >=1 true sector. KEEP all edge occurrences even if identical pair of endpoints (parallel edges). No correspondence of arbitrary triangulation vertices assumed.

For each retained VD vertex v, resource a_v=r at boundary (inward valence incl0), d-2 at interior junction d>=3, zero at ordinary bends. Indicators t_v genuine target corner, b_v noncorner boundary root, f_v interior flat sector at d>=3. All boundary sectors true convex except ordinary side subdivision (single pi omitted). Interior d>=3 has at most one sector >=pi (positive sectors sum2pi); flat omitted, reflex retained. Interior degree2 either true complementary nonflat angles, or both pi at straight subdivision (no VD vertex). Omitted vertices have zero resource and all indicators0.

With D_v true degree and A_v sum true angles/pi:
    type                    D_v       A_v            D_v-A_v
    target corner (r>=0)    r+1       1-2/n_X        r+2/n_X
    noncorner root (r>=1)   r+1       1              r
    internal ordinary bend  2         2              0
    interior junction       d-f_v     2-f_v          d-2
n_X target order. In particular non-subtracted Nat equality and real charge:
    D_v+t_v+b_v+f_v = a_v+2,                                (4)
    D_v-A_v = a_v+(2/n_X)t_v.                               (5)
Omitting flat changes both angle and degree together.

Convex-minus-reflex material count invariant across isometries. Local counts: target corner r+1, noncorner root r+1, ordinary bend0, interior d>=3 contributes d if all convex, d-2 if reflex, d-1 if flat. Sum with (3):
    cc_X=n_X+R+B_X+2 C_X+F_X,                               (6)
B_X=sum b_v, C_X count all-convex interior junctions, F_X=sum f_v. Thus
    n+B_P+2C_P+F_P=4+B_S+2C_S+F_S.
Use integer counts or cross-add convex and reflex counts to avoid Nat subtraction. I_X=sum interior excess d-2 (not junction number at high valence). B_X+I_X<=R, C_X+F_X<=I_X (disjoint types each costs>=1), I_X+2<=R for k>=2. These supply ResourceBounds.resource_basic exactly, arbitrary k.

Partition finite VD by reachability in incidence graph. For component Z, t,s count original physical corners P/S; p,q sum resources a_v by placement; B,F sum b_v,f_v across both. Component nonempty connected, E_Z+1>=V_Z by spanning tree. Define beta=E_Z+1-V_Z>=0, so E_Z+1=V_Z+beta. Sum (4) and handshake:
    2 beta+t+s+B+F=p+q+2.                                   (7)
Each edge contributes same angle and one incidence on each placement, so sums of D_v-A_v equal by placement. From (5):
    p+2t/n=q+s/2,
    2n p+4t=2n q+n s.                                      (8)
Last a Nat equality. Reducing mod 2n gives 4t+n s=0 mod2n. All sums t,s=n,4; p,q=R by (3); B,F global totals. All corner-free components have min true degree>=2 by local table, hence beta>=1; pure ordinary cycles NOT erased. If B_P=0, B_Z<=q_Z because every remaining open root in S costs at least1. These are E7.1 even saturation inputs. 

For odd stronger bound: if Y has all S resource q_Y=R, all S roots in Y by positive cost. If s_Y=0, all S roots noncorner, B_Y>=2. If s_Y=2,B_Y=0, all roots at two S corners, hence J_S=c_S=2 by >=2 roots. Equal-area n>=5 has diam(P)<square diagonal by G4 fan area and strict n sin(2pi/n)>4 (strict sine concavity on [0,pi/2]). No owner opposite square corners. Each root-bounded closed cyclic arc has <=2 corners; split counted twice, unsplit once. Thus 4+c_S<=2J_S, contradiction. These supply h0/h1 of odd_saturation_impossible. At split corner possible third sector owner; arc count counts outer two incidences, not all sectors.

## 5. Lean-ready finite interface and proof dependency map

Names below proposed, not claimed existing Mathlib APIs. Precise theorem decomposition for E, not a .lean file or postulate.
- Mesh V,E,T finite types with DecidableEq, tail/head:E->V (distinct), left/right:E->Option T (none exterior). Each triangle's incident edges exactly its three-edge cycle. Construct sets by induction over finite support-line list, using classical point equality; maintain elementary interval lists. Separate closed convex clipping and fan geometry from Finset split/insert cardinal identities (1).
- EvenMask: subtype of E->Bool with each v selected incident edge count even. Graph paths finite sequences of edge IDs and vertices. spanning_tree_evenMask_equiv: Equiv of EvenMask with Boolean functions on non-tree edge subtype via §3.1, cardinal corollary. No graph embedding or vector space API required.
- boundaryMask:(T->Bool)->EvenMask, xor of incident bits, none false; injective via dual reachability, bijective via cardinal equality. pieceMask_minimal_even: D-in and D-out, nonempty owner -> even submasks of its boundary exactly empty or full. minimal_even_cycle: nonempty even subgraph contains simple cycle by finite path extension, minimality gives degree2 and connectedness. Entirely finite after mesh/dual inputs. 
- actual_cut_connected: quotient adjacency including exterior, each owner cycle connected, target exterior cycle connected. cutMask_equiv_ownerBits: extend mask by false, inverse boundary mask, constancy on owner triangles, converse. Compare finite powers of two for (2), handshake for (3). two_boundary_roots: cyclic exterior labels and D-out, no Jordan theorem.
- Remaining geometry proofs: actual real-coordinate conforming convex clipping and cell ownership, generic polygonal paths in open sets and finite vertex avoidance, local angular wedges and isometry transport. Proved on paper in §§2–4, not yet Lean checked. Local angular wedge proof uses cyclic runs AFTER finite minimal even cycle. No imported planar Euler/Jordan theorem assumed. 
- VD: edge occurrences Sigma i, intrinsic true corners P_i; endpoint functions into Sum physical retained vertex types; all finite. Component partition via reachability equivalence, all edges stay in one component. Define beta by Nat card difference and connectedness inequality; (4) pointwise Nat, (5) pointwise Real, (6) counts, (7) finite summation, (8) multiply by 2n then cast Nat. For n=4j+2 congruence t=(2j+1)*a,s=2*b, sums a=b=2, beta>=1 when a=b=0, B<=q at saturation. Odd component contains all source corners by congruence and global sums. Supply h0/h1 as in §4. This exactly interfaces E7.1 non-subtracted integer proofs.
- End-to-end: actual upstream G0 statement and isometry equivalence, positive area, remove empties k'<=k, G4 regular fan area and trig/metric packing, G5 per-dissection then nonempty feasible set and Nat sInf. See existence.md for constructive paper nonempty proof independent of WBG. No new root configuration, imports or shared CI changes by B. 

Checked local environment: no lean/lake executable or pinned Mathlib build. No untested .lean module committed, no Lean CI triggered by B. E's last reported failed resource_minimum_bound is E's independent CI task, not claimed repaired here. Upstream 429 affects literal G0 instantiation, not explicit mathematical model. These are actual paper proofs and finite regressions, not kernel theorem declarations.

## 6. Actual regressions

Run python3 overlay.py (standard library, Fraction coordinates, assertions enabled). Constructs full support-line refinement of rational examples (overlap, collinear partial sharing, T junction, four-way junction, ordinary reflex L, redundant degenerate triangle inside owner, empty piece). Checks (1) after each line, rank of triangle boundary masks over GF(2) equals T, both dual reachability conditions, actual owner boundary degree2 and connectedness, (2),(3), J>=2, cc formula. Ring owner rejected by D-out and disconnected owner by D-in. Triangle with split original corner tests roots. Initial degenerate fixture extended outside its owner; corrected to redundant collinear triangle within owner and reran; output unchanged. Final fixture respects regular closure.

Exhaustive small regression: 8 fixed triangles, all 5,796 surjective 3-owner assignments. 336 pass dual tests, all conclusions hold; 5,460 rejected by disconnected-owner test. Not proof for arbitrary real meshes. Actual paired rectangular example three pieces, one reflected and two translated; one flat each placement. Reconstruct intrinsic corners and apply actual maps, check component charge and degree equations. Records (t,s,p,q,B,F,beta):
    (0,0,3,3,4,2,1), (0,2,1,0,1,0,0),
    (1,1,0,0,0,0,0) twice, (2,0,0,1,1,0,0).
Preserves resource-bearing corner-free component, not suppressed. Exact rational tests, no kernel proof.

Independent of external triangle-square proof or bounded-reflex hexagon work; no source import, novelty assertion, or shared branch changes.
