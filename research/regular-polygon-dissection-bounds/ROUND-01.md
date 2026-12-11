# Round 01 — General angle–Euler bounds for regular polygon dissections

Independent paper research. This branch starts at 9b6065aff58854e13cf928b84afca556cf1d1ceb, the fixed Round 04 of the direct Dudeney shortening project. It does not modify that project, the polygonal lower-bound project, the curved/polygonal equivalence project, or any Lean/formalization branch.

## 0. Results and proof status

Let d(m,n) be the minimum number of closed Jordan disks in a dissection between equal-area regular m- and n-gons, with exact closed covers, disjoint ambient interiors and arbitrary Euclidean isometries (including reflections). No length, smoothness, tangent, finite-turn, null-boundary-area, or polygonal-piece hypothesis is imposed.

This round proves at paper level:

1. **All-k exterior ledger.** The finite physical graph theorem for arbitrary finite Jordan partitions supplies a finite selected straight skeleton, finite exterior first-return bands, a directly glued compact owner-cylinder surface, and the local angle/Euler ledger. Owners not touching either exterior can have uncut whole annuli. Closed/infinite internal orbit components need not be refined or excluded. The added-cut/branch bound is local to each complement. In particular every tip-free complement has nonpositive Euler characteristic.
2. **Symmetric general lower bound.** Put G(m,n)=max(gcd(m,n),gcd(m,2)+gcd(n,2)). Then
       d(m,n) >= 1+ceil((m+n-2G(m,n))/4).
   A diameter/contiguous-corner bound strengthens this inequality, with an explicit formula in §3.2. Integer per-component resource bounds further strengthen equality cases.
3. **Square general bounds, curved version.** For every n>=5,
       d(4,n) >= 1+ceil(n/4).
   For n>=7 and n=3 mod4,
       d(4,n) >= 2+ceil(n/4).
   These extend the prior polygonal-disk results using the exterior ledger, not a count of the material pieces' true polygonal corners.
4. **Triangle general bounds.** For n>=4,
       d(3,n) >= 1+ceil((n+6-2G(3,n))/4).
   For 3 not dividing n and 4 dividing n, improve this to 2+ceil(n/4). In addition d(3,5)>=4. Thus d(3,n)>=4 for every n>=5 except n=6. In particular the earlier coprimality restriction for excluding three pieces for n>=9 is removed.
5. **Square-octagon.** d(4,8)>=4. The proof is a new short all-curved argument: resource parity puts *all* refined exterior vertices in disk complements, and a disk-only field-separation obstruction then applies. It does not use the unverified octagon 4B polygonal terminal argument or assume polygonalization.
6. **Three-piece global reduction.** No two different regular polygons admit a two-piece dissection. For m<n, the new results leave only (3,4),(3,6),(4,5),(4,6),(5,6) as possible three-piece pairs. The existing direct Dudeney paper route excludes (3,4), leaving four unresolved pairs in the combined research. This is a necessary candidate list, not an assertion that any of these four admits three pieces. The new proof independently excludes all other distinct pairs.
7. **Higher-dimensional exterior area theory.** With actual finite exterior bands now supplied at arbitrary k, identify the quotient with a finite local-coefficient H^1, prove nondegeneracy by duality, include disconnected and trivial-character corrections, and give a real rank formula that also handles reflecting returns. In the preserving connected nontrivial-character regime the piece bound dim_C H<=2k-4 holds without a separate finite-graph/strip-supply assumption. A higher-dimensional kernel-minor/rank formula strengthens KR (conditional on the stated scale and character assumptions).

The new paper arguments below are proved using standard Jordan–Schoenflies, finite embedded graph topology, and, only in §7, standard cohomology/duality. They are not independently refereed or Lean verified. No large matching enumeration, residual saturation, or full internal synchronization is a proof premise. There is no new construction or new nontrivial exact minimum established here; the inherited four-piece Dudeney result is distinguished from the new lower bounds. No literature-priority claim.

### Fixed mathematical inputs

- Dudeney direct shortening [R1–R4](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening), especially R1 §§2–4, R2 §§1–3 (local ledger, secant turn, HD, AQ), R3 (KR), R4 (EI, GAP/PAR, SAT, PIECE and triangle lower bound). We rederive the exterior supply and ledger for arbitrary k below; the earlier Dudeney terminal proof is not independently replayed.
- [Polygonal general bounds](https://github.com/tara-sooo/math/blob/f1d2bce8c8b1f5a30c3821cfe8f036bdd585e56b/research/dudeney-reflections/a110312-next-targets.md), §§2–3, and [independent F21 verification](https://github.com/tara-sooo/math/blob/2a918cdfec593ef58766a829172a2b86e77c8369/research/dudeney-reflections/F-round7.md). Both concern the polygonal disk model. Their use of true convex/reflex material sectors is not assumed for Jordan curves. The new argument proves the curved counterparts directly.
- [D-round-11](https://github.com/tara-sooo/math/blob/667dbc148a2b288342057c65ae8c211b84b7422d/research/dudeney-reflections/D-round-11.md), D62–67, octagon terminal 4B paper proposal, and its explicitly listed earlier prerequisites. The active reflection research lane recorded independent D11 review pending. We do not use the terminal proof as an unconditional fact. §6 instead avoids the 4B-specific affine transport and rank argument altogether.
- [Equivalence project fixed pin](https://github.com/tara-sooo/math/tree/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence), especially [FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md) §§2–3 (all-k finite physical incidence and selected carriers). Its general polygonal/Jordan minimum equality is not proved and is NOT used. Its two-piece polygonalization theorem is available but is not needed for the new two-piece regular-polygon exclusion.

## 1. Supply of finite exterior bands for every finite k

This section concerns any two convex polygons with genuine corner angles in (0,pi), not just regular ones. Use k>=2 nonempty Jordan-disk pieces. The k=1 case is immediate.

### 1.1 Finite physical graphs independently in each placement

On the sphere add the closed exterior disk to the k real pieces. The resulting N=k+1 closed Jordan disks cover the sphere with disjoint interiors. Each has a closed-disk parametrization by Jordan–Schoenflies. A multi-site belongs to at least three disks including the exterior.

For any finite subset of s multi-sites, draw the simple bipartite incidence graph whose other vertices are the disk centers, joining each site to the centers of its incident disks by images of radial segments in those disks. The edges meet only at their endpoints, since each radial interior is in its disk's interior. Planar bipartite counting gives

    sum_sites (number of incident disks - 2) <= 2N-4 = 2(k-1).

The bound is valid for every finite subset; thus there are finitely many multi-sites. At every boundary point another disk meets it (use the finite closed cover and approach from its complement); no other disk can contain the point in its interior. At a point where just two disks meet, a neighborhood avoids all other disks, and the two boundaries there coincide with opposite interior sides. On a boundary arc avoiding multi-sites the other owner is locally constant and hence constant.

Each disk has at least two multi-sites: if it had zero or one, its boundary with that point deleted would have a single other owner throughout. By closure the entire boundary circle lies in the other boundary circle, hence equals it. The two disks would be complementary on the sphere and leave no interior for a third disk. This contradicts k>=2.

Mark the multi-sites and every original target polygon tip on all incident boundaries. The marked finite circles give finitely many embedded proper arcs. Each open arc has exactly two disk occurrences, which coincide; at endpoints every occurrence incident to the physical site is marked. Thus the union of all boundaries is a finite embedded graph G at this level. Its complement consists exactly of the k+1 disk interiors. It is connected: the finite family of disks covers a connected sphere, so its intersection graph is connected; intersecting disks have intersecting boundaries, and each boundary is connected.

At a physical multi-site, each disk circle contributes two halfedges and each distinct physical halfedge belongs to exactly two disks, so the physical graph degree equals the number of incident disks. Its local link is the usual cyclic star in the sphere (chain of real owners at exterior sites). This uses the elementary local regular-neighborhood fact for a finite graph embedded in a surface: finitely many nonintersecting Jordan arc germs at a common vertex have a disk star neighborhood, obtained by straightening the star topologically using Jordan–Schoenflies. Equivalently the sides of the marked Jordan disks give the incident sectors in cyclic order. No Euclidean tangent is asserted. Euler with k+1 faces now gives the exact equality, not just the earlier inequality,

    sum_v (deg(v)-2) = 2(k-1) = R.                     (R)

A boundary root is a multi-site on the target exterior. Its inward cut valence is r_v=deg(v)-2>=1. An interior branch is a multi-site strictly inside the target; its resource is deg(v)-2>=1. A genuine polygon tip which is not split has degree two. Write J_X for the number of distinct boundary roots, s_X for the number of split polygon tips, B_X=J_X-s_X for the number of open-side roots, and I_X for the sum of internal branch resources. At a level X,

    sum_roots r_v + I_X=R.

In particular J_X<=R, and J_X>=2 by the exterior disk argument above. These counts allow arbitrary valence and pieces completely surrounded by others.

Area equality also follows if not imposed: off the finite multi-sites and null polygon exterior, a point is either in one real interior or on exactly two real boundaries. The sum of the isometry-invariant weights 1_int+1_boundary/2 equals the target indicator almost everywhere. Integration forces the two target areas equal. Positive-area boundaries cause no error in this argument.

### 1.2 Finite straight carriers and exterior-only returns

Use two copies of each intrinsic owner circle, one per placement. In intrinsic coordinates collect all marked occurrences from both levels. A maximal straight carrier is a nondegenerate maximal subarc that is a line segment. Such arcs have disjoint relative interiors on a fixed circle; at most two meet a point. Every finite-length threshold delta>0 leaves finitely many carriers of length >=delta: uniform continuity of the circle parametrization bounds below the parameter length of an arc of that diameter.

Take the finite list of lengths of all maximal carriers containing any of the original marked occurrences. Select on each owner circle ALL maximal carriers of those lengths. This selection is finite by packing. It includes every exterior interval between marks, and is invariant under ordinary local real-owner matches. Indeed if two maximal segments positively overlap and are not the same physical segment, an endpoint of one is interior to the other. At such an endpoint the physical site must be a mark: otherwise the two boundaries agree on a neighborhood and maximality is contradicted. Both carriers then contain a marked occurrence. If the segments coincide, their lengths agree. This proves local invariance and finiteness, regardless of how many unselected nonlinear or tiny straight arcs remain.

Let Omega be the disjoint union of OPEN selected carrier occurrences in both levels (tagged by owner). It has finite total ordinary one-dimensional length. C is the congruence involution changing level. At ordinary internal points I is the shared-real-owner involution. Where the exterior is encountered let E be the open exterior states; where an original multi-site lies in the interior of a carrier let B_thr be the singular through states. There are finitely many of the latter. At a convex exterior root no real owner can pass straight through: its local straight boundary would occupy a whole half-disk, excluding every other real owner in the polygon wedge or half-disk. Nor can a convex tip have a straight-through owner. At an internal multi-site at most one real owner has a straight-through carrier, since two local straight half-disks with disjoint interiors would exhaust a disk neighborhood and leave no germ for a third owner. Thus the number of through states is at most I_T+I_S, and the same bound holds site by site.

At every state outside E and B_thr, ordinary matching sends a carrier interior to a carrier interior because of local boundary coincidence and the selection rule. The graph with C and I edges has degree one at E and B_thr, degree two elsewhere (keep edge labels). Starting at E and alternating gives a unique path, either ending at another E, ending at B_thr, or infinite. It cannot enter a cycle, and distinct paths from degree-one starts cannot meet except by being the same finite path in reverse.

The set of exterior starts of infinite paths is measurable (finite-step domains are finite unions of intervals, hence countable path conditions are measurable). Its nth images have equal length measure because the steps are piecewise interval isometries and injective on this set. The images for all n are disjoint: an infinite path has only its one exterior start, and never repeats a state. Finite total length of Omega forces the infinite-start set to have measure zero. Exterior starts ending at through states are finite, by path reversal, at most #B_thr.

A regular finite exterior-to-exterior itinerary holds on an open interval. If an endpoint of its interval of validity is strictly inside the original open exterior interval, propagate that endpoint along the finite itinerary until failure. C maps interiors to interiors; I is locally open at ordinary states and preserves carrier interiors. The first failure therefore occurs at a through state. Consequently every such endpoint is one of the finitely many exterior starts ending at a through state. A.e. exterior start is regular, so there are only finitely many regular interval domains and their complement in each original open exterior interval is finite. Cut at their interior endpoints (K_X added exterior cuts on level X). Reversal pairs the open intervals freely, each pair by an isometry, extending to their closed endpoints. A return interval cannot be paired to itself: an interval isometry onto itself has a fixed point, contrary to the path from one degree-one state to a distinct degree-one state.

No finiteness of paths B_thr-to-B_thr, no finiteness of all interior straight orbits, and no synchronization of nonlinear arcs has been asserted.

### 1.3 The owner-cylinder surface, including uncut whole annuli

Take the intrinsic boundary circle of each of the k owners times [0,1]. Glue their two ends independently by the actual physical identifications of each level graph, and cap the two exterior polygon circles by disks. Call the result X. Finite graph local links yield disk neighborhoods at all level sites, with the exterior cap included at boundary sites. Away from those sites the statement follows directly from gluing two half-disk collars or from annulus interiors. The quotient is compact Hausdorff (finite closed-arc gluings), connected because the two level graphs are connected and the cylinders join them, and is a closed surface, not necessarily orientable.

The Euler count is

    chi(X) = (1-k)+(1-k)+2 = 4-2k.

Here each level graph has Euler characteristic 1-k; cylinders and their boundary circles have Euler characteristic zero, and the two caps contribute one each. This construction does not require corresponding level subdivisions of the same intrinsic circle to agree.

For every paired exterior return interval choose a closed nondegenerate middle subinterval strictly inside its regular domain and transport it along the finite itinerary. The transported closed subintervals are disjoint in the tagged circles except for the actual gluing along a path; distinct paths cannot intersect. Their full-height product rectangles form a band from one exterior cap attachment to the other, possibly both on the same cap. Use the caps as two vertex disks with the band attachments, giving an embedded compact subsurface N with e bands, where e is the number of exterior pairs. It has chi(N)=2-e. We do not assume that any pair crosses between the two polygons: N can have two connected components.

Let P range over closures of components of X minus the interior of N. Every P is a compact connected surface with nonempty boundary, because X is connected and N nonempty. Each boundary circuit alternates band sides and cap gaps; each contains at least one gap, and the gaps correspond exactly to the refined physical exterior vertices (original tips, open roots, added cuts). A disk complement has one boundary circuit, which contains all its exterior vertices. If N is disconnected, a disk complement cannot contain exterior vertices from both caps.

After deleting strip interiors, an owner annulus with any removed strip is a finite union of closed rectangles. An owner annulus with no removed strip is retained as one whole annulus. Such an owner is allowed: it can be entirely inside both polygons, or lie in a closed/internal return component. We never cut it by a hypothetical orbit of a new mark. The remaining level graphs are finite physical graphs cut only at finitely many strip ends. Rectangle horizontal boundary arcs attach to these graphs; whole annuli attach along their two boundary circles. Cap gap regions attach along single residual exterior arcs. This is a finite description of every complement, even if many internal orbits are infinite.

The added-cut bound is **local**: each added exterior cut follows its singular finite point path to a through state, using vertical segments of owner cylinders and actual level switches. That path is disjoint from every chosen regular band strip (distinct graph paths cannot meet), hence lies in the same P as the cut. Different cuts reach different through states. Since a through site is internal and contributes at least one branch resource,

    K(P) <= I_T(P)+I_S(P).                             (Klocal)

K(P) denotes the total added exterior cuts of both levels in P. This is essential for treating complements with no polygon tips.

### 1.4 Local Euler and turn ledger, with whole annuli

Fix a complement P and one level. Let r be the number of residual owner rectangles in P; the number is identical at both levels. Let i_X,e_X count internal and exterior degree-one endpoints created by removal of strip middles. The residual whole annuli contribute no rectangle endpoints. Counting horizontal rectangle endpoints gives

    2r=2i_X+e_X.

Let V_X be the number of refined exterior vertices in P at this level. Each cap gap between consecutive chosen strip attachments contains exactly one such vertex, so e_X=2V_X. Let p_X be the local integer resource, i.e. sum of deg(v)-2 at the original vertices (boundary roots and internal branches) in P. The residual physical graph G_X(P) then has

    2 chi(G_X(P)) = i_X+e_X-p_X,
    2 chi(G_X(P))-r = V_X-p_X.                         (L1)

This counts isolated graph circles if present by their Euler characteristic zero; degree-two auxiliary subdivisions do not change anything. The cap gaps contribute zero to Euler upon attaching along an arc, each rectangle contributes -1, each retained whole annulus contributes zero on attachment along its boundary circles. Therefore

    2 chi(P)=V_T+V_S-p_T-p_S.                         (L2)

For the turn coordinate use the R1/R2 secant construction. For an injective arc with straight nonzero endpoint collars lift its continuous normalized secant direction on the convex parameter triangle u<v to a real angle; the difference at initial and final collar pairs is its turn. It is unchanged by sufficiently small uniformly parametrized simple perturbations preserving collars: along one compact path of parameter pairs the chord norms have positive minimum, so straight interpolation of nearby chord vectors gives a direction homotopy with fixed endpoints. Reversal negates the turn and an isometry multiplies it by its determinant. Concatenation of simple arcs at straight collars adds the principal angle: near the joint, crossing secants are nonnegative combinations of incoming and outgoing forward directions, which cannot be antipodal since the arcs do not overlap.

For the finite physical graph at one level, choose disjoint small vertex disks avoiding nonincident arcs and compact middle parts of incident arcs. Replace each incident initial segment of its parametrized arc up to its last exit from the disk by the radius to that exit; at outer polygon vertices use their polygon wedge. Distinct exit points give disjoint radial germs, all remaining arc middles are unchanged, and the graph is arbitrarily uniformly close in edge parameters. Preserve every strip-end straight collar. The owner circles remain simple and retain their positive orientations (wind about a fixed original interior point away from the boundary). The signed sum of the owner circles is still the unchanged outer polygon circle, since seams cancel in opposite orders; their winding numbers imply that the new interiors partition the polygon. Thus their radial sectors sum to 2pi at internal vertices and to the polygon wedge at exterior vertices. The residual rectangle arcs' secant turns are unchanged by the small replacement. No common replacement between the two levels is required.

For a retained whole owner annulus count its positively traversed horizontal boundary circle's total turn as 2pi. More explicitly, after radial replacement its boundary is a finite concatenation of arcs with straight collars, and the sum of their secant turns and principal vertex turns is 2pi. This last fact follows from the ordinary polygonal Jordan turning theorem: approximate each arc by a simple polygonal path in a small neighborhood, preserving collars and parameter closeness. One construction subdivides its parameter interval into small-diameter pieces, uses disjoint small vertex disks and last exits, and joins the ends of the disjoint compact middles by simple polygonal paths in disjoint open corridors; deleting loops gives simple paths. This produces a simple polygonal approximation of that single circle with its orientation fixed by winding. Secant stability proves the asserted identity. Only this scalar whole-circle identity is needed; no synchronization or polygonalization of the dissection is used.

Sum the turns of all residual owner arcs and full horizontal circles, in their positive owner orders, and divide by pi; call the sum tau_X. Internal shared edge turns cancel in opposite traversals. Exterior edge turns are zero. At an internal degree d site the sum of owner corner turns is d*pi-2pi; at an exterior degree d site the sum is (d-1)*pi-theta, where theta is the target polygon angle there (pi at a flat). At strip endpoints there is no corner term. Hence

    tau_X = p_X + sum_(tips in P at X) (1-theta_tip/pi). (L3)

The two turns of each residual rectangle agree in positive owner order: a reflection reverses both the signed turn and the positive traversal, canceling signs. The two complete circles of every whole annulus each contribute 2. Consequently tau_T=tau_S.

For regular m- and n-gons write t,v for the tip counts in P at the two levels, p,q for their integer resources, and w(P)=B_T(P)+B_S(P)+K(P) for the combined count of open roots and added cuts (refined flat exterior vertices). Then the two exact identities are

    p+2t/m = q+2v/n,                                  (ANGLE)
    2 chi(P) = t+v+w(P)-p-q.                          (EULER)

Each polygon tip is counted once even if split. The sum of p and the sum of q over all P are separately R=2(k-1). These are the all-k generalizations of the earlier local ledger. They imply the congruence 2t/m-2v/n in Z, with no assumption on the signs of motions or of returns.

Finally if P has no tips, all its original exterior roots are open roots. Its p+q is at least B_T(P)+B_S(P)+I_T(P)+I_S(P). By Klocal, p+q>=w(P), hence chi(P)<=0. For every other P, chi(P)<=1 because it has boundary. This closes the arbitrary-k geometric supply gap in R4 §9.1/9.2. In particular no tip-free disk can consume Euler budget.

## 2. General angle arithmetic and resource inequalities

Let g0 denote the number of complements containing at least one polygon tip. Sum EULER over all complements and use the preceding chi bound:

    m+n+B+K = 4(k-1)+2 sum_P chi(P)
             <=4(k-1)+2g0,                            (GLOBAL)

where B=B_T+B_S, K=K_T+K_S. In particular the earlier branch-budget inequality follows by subtracting J_T+J_S and writing B=J_T+J_S-s_T-s_S; the new formula includes the extra nonnegative K term.

For each component put delta=q-p=2t/m-2v/n, an integer. Since chi<=1, p,q>=0,

    p >= max(0,-delta, ceil((t+v+w-2-delta)/2)),
    q = p+delta.                                     (RES)

The inequalities for the sum of these minima over corner groups are useful even when the aggregate GLOBAL inequality is weak. Equality in GLOBAL requires every corner-bearing P to be a disk and every tip-free P to have Euler characteristic zero. Equality with w=B+K=0 also means all exterior sides are single full intervals.

### 2.1 A sharp bound on the number of possible corner groups

Let g=gcd(m,n), e_m=gcd(m,2), e_n=gcd(n,2), and

    G(m,n)=max(g,e_m+e_n).

Then g0<=G. This is the maximum for nonnegative integer tip partitions satisfying only ANGLE (not all such partitions are realizable).

Proof.
- Both odd: the congruence forces t=(m/g)i, v=(n/g)j, and i-j=0 mod g. Both unit totals are g. If g=1 each polygon's tips are indivisible, giving at most two groups. If g>=3, every nonempty group uses at least two units i+j (a pure group needs at least g units), so at most g groups.
- Both even: the same unit representation follows by writing t/(m/2)-v/(n/2) integer and reducing the denominators. Now i-j=0 mod (g/2). For g=2 each pure half-polygon is one unit, at most four groups. For g>=4 every nonempty group uses at least two units, at most g groups.
- Opposite parity: take m odd, n even. Here g odd. Write t=(m/g)i, v=(n/(2g))j, so 2i-j=0 mod g. Unit totals are g and 2g. If g=1, at most three groups. If g>=3, a nonempty pure group uses at least g units and a mixed group at least three (i=j=1 is impossible). Thus at most g groups.

The bounds are attained arithmetically by pure groups (one per odd polygon, two per even polygon), or by g proportional mixed groups (i=j=1 in same parity, i=1,j=2 in mixed parity).

We obtain the unconditional symmetric theorem

    d(m,n) >= 1+ceil((m+n-2G(m,n))/4).                 (GEN)

For distinct polygons k=1 is impossible by congruence. The theorem is not an assertion of feasibility at its lower bound.

### 2.2 Diameter and open-root strengthening

At equal area A the circumradius of a regular p-gon is rho_p=sqrt(2A/(p sin(2pi/p))); its diameter is D_p=2rho_p sin(pi floor(p/2)/p). For the p-gon placed opposite the q-gon, define a_p to be the smallest r in {1,...,floor(p/2)} such that the chord 2rho_p sin(pi r/p)>D_q, or p if no such r exists. No piece can contain r+1 consecutive p-tips for this first r, since the first and last chord would exceed the diameter of the other target. Thus an exterior arc between roots contains at most a_p consecutive tips. If a_p=p the statement is trivial.

For J_p>=2, each closed arc between consecutive roots is owned by one piece. Count the tips on all such closed arcs: each split tip counts twice, each unsplit tip once. This gives

    p+s_p<=a_p J_p,
    B_p=J_p-s_p >= p-(a_p-1)J_p
                  >= p-(a_p-1) R.

An independent owner-count bound is k>=ceil(p/C_p), where C_p is any valid upper bound on the number of p-vertices with pairwise distances <=D_q (in particular the clique number of the corresponding finite chord graph). This uses vertices that need not be consecutive and does not assume arcs have distinct owners.

Combining the nonnegative open-root lower bounds in both directions with GLOBAL yields the explicit symmetric formula

    d(m,n) >= 1+ ceil( max over U subset of {two levels}
            (m+n-2G + sum_(p in U) p)
              / (2(2+sum_(p in U)(a_p-1))) ).          (DIAM)

When m=n the two levels are still separately indexed. Take the maximum with 2 for distinct polygons and with any valid owner-count bounds. DIAM follows by choosing each subset of the positive terms in max(0,p-(a_p-1)R) and rearranging. The empty subset is GEN. All quantities are explicit functions of m,n and elementary trigonometry, independent of the shape of any piece.

### 2.3 A useful no-cross equality obstruction

For different regular polygons their equal-area side lengths differ: unit-side area A_p=(p/4)cot(pi/p) is strictly increasing with p>=3. If B+K=0, all exterior intervals are full sides, so no pair crosses between the two targets. More generally if B+K=1 and the two side lengths have ratio other than 2, no cross is possible: only one side is split in two. A split short side cannot match a full longer side. If a long split side has one cross, the other proper interval must also match a full short side (all other long sides are full), forcing ratio 2. In particular for n=2m the side ratio is sqrt(2(1+sec(pi/m)))>2.

If there is no cross, N has two components. A complement meeting both caps cannot be a disk (its boundary cannot connect the two components). Thus any corner-bearing disk contains tips from just one target. The pure-angle congruences allow at most e_m+e_n such disks. Tip-free complements have chi<=0, hence

    sum chi(P) <= e_m+e_n   if no cross.              (NC)

This is stronger than just counting all possible corner groups in no-cross equality cases.

## 3. A110312: both polygonal improvement bounds hold for Jordan pieces

Normalize a regular n-gon and a square to equal area, n>=5. The n-gon diameter is strictly less than the square diagonal: n sin(2pi/n)>4 by strict concavity of sine on [0,pi/2]. Consequently no piece contains opposite square corners, and at most two adjacent square corners can belong to one owner. The square arc bound is

    4+s_S <= 2 J_S.                                   (SQARC)

In particular J_S=2 implies no split square corners and the two roots lie on opposite open sides (the closed exterior arcs between the roots each contain two corners). Distinct whole square sides have distinct owners, since any two such sides together contain opposite corners. Thus B_S>=max(0,4-k). These observations use diameter only, not a polygonal corner count.

Use t for n-gon tips, v for square tips, p for n-gon resource, q for square resource. Then delta=q-p=2t/n-v/2.

### 3.1 Odd n

All n-gon tips are in one complement Y; each complement has an even number of square tips (ANGLE). Let v in {0,2,4} be the number in Y. By EULER and q=p+2-v/2,

    q >= ceil(n/2+v/4+w(Y)/2) >= ceil(n/2).

Since q<=R=2(k-1), this implies k>=1+ceil(n/4) for every odd n>=5.

If n=4j+3>=7 and equality k=j+2 held, R=2j+2.
- v=4 is impossible by the displayed lower bound.
- v=0 forces q=R,p=R-2, and w(Y)<=1. All square resources are in Y, which has no square tip. Every square root would be an open-side root there. J_S>=2 requires w(Y)>=2, contradiction.
- v=2 forces q=R,p=R-1, and w(Y)=0. All square roots must be at the two square tips in Y. Since J_S>=2 both are roots, s_S=J_S=2, contradicting SQARC.

Hence k>=j+3=2+ceil(n/4).

### 3.2 n=4j+2

The n-gon tips in a complement number 0,n/2,n; the square tip count is even. If all n tips are together, the previous bound q>=ceil(n/2) gives R>=2j+1, hence k>=j+2.

Otherwise there are two n-tip components with t=n/2=2j+1. In each, RES gives

    q >= j+ceil(v/4+w/2).

If k<=j+1 then R<=2j, so each q=j, v=0, w=0 and p=j-1. All square resources are in these two components with no square tips and no open roots. Thus no square root could exist (in other components q=0), contrary to J_S>=2. This proves k>=j+2=1+ceil(n/4).

### 3.3 n=4j, n>=8

GEN gives k>=j. Suppose k=j. GLOBAL forces exactly four corner-bearing complements, all disks, with B+K=0. Use units t=(n/4)i, v=j' (square tips), with i-j' even. Total units are 4+4, so the four groups each have unit sum two. The possible types are (i,j')=(2,0),(0,2),(1,1).

A square-only group of type (0,2) is impossible: EULER gives p+q=0 (two tips, no flats, disk), whereas q-p=-1. Since total i and j' agree, a pure n-group (2,0) would require a pure square group. Therefore all four groups are mixed (1,1).

But B+K=0 implies no cross, and no mixed disk complement is possible. Contradiction. This also closes the divisible-by-four gap without the polygonal convex-minus-reflex count. Thus k>=j+1.

Combining §§3.1–3.3 proves, in the original Jordan model,

    d(4,n) >= 1+ceil(n/4) for n>=5;
    d(4,n) >= 2+ceil(n/4) for n>=7, n=3 mod4.          (SQUARE)

These exactly extend the two earlier polygonal improvements. They leave n=5,6,8 as the only possible square partners with three pieces, before §6's new octagon exclusion.

## 4. A110000: general bounds and the small pentagon

Normalize triangle side 2, area sqrt(3). For n>=4 the regular target circumradius is <1 because (n/2) sin(2pi/n)>=2>sqrt(3). Thus its diameter is <2, and a piece contains at most one triangle tip, at any k. The triangle boundary arc bound gives B_T>=3, regardless of split tips. With three pieces there are exactly three distinct tip owners, one per tip exclusively (a piece containing an extra tip would contain two), so no triangle tip is split.

From GLOBAL and g0<=G we obtain for n>=4

    d(3,n) >= 1+ceil((n+6-2G(3,n))/4).                (TRI)

More explicitly G=2 when n odd and 3 does not divide n, and G=3 otherwise. Thus the basic lower bounds are 1+ceil((n+2)/4) in the former regime and 1+ceil(n/4) in the latter. In particular all n>=9 are excluded for k<=3, including multiples of 3 and even n; n=7 is also excluded.

### 4.1 Strengthen n divisible by 4 but not 3

Let n=4j with 3 not dividing n, and suppose k=j+1 (the lower equality of TRI). Then R=2j. GLOBAL and B_T>=3 force g0=3, B_T=3, B_S=K=0 and the three corner-bearing components disks. ANGLE implies the triangle tips are together in a triangle-only group, and the other two groups contain n/2=2j target tips each, with no triangle tips (the only way to have three groups when gcd(3,n)=1 and n even).

In each target-only group, q-p=-1 and p+q>=2j-2, so p>=j. Hence all triangle resources are in these two groups, p=j,q=j-1 each; the triangle-tip group has p=0, q=2. EULER in each target-only group gives w=1. Thus at most two triangle open roots can occur there, while all triangle open roots must be there, because all p outside is zero. This contradicts B_T>=3. Therefore

    d(3,n) >= 2+ceil(n/4) if 4 divides n and 3 does not. (TRI4)

This includes d(3,8)>=4. For n=4 it only gives 3; the existing stronger Dudeney theorem is separate.

### 4.2 A new small pentagon argument: d(3,5)>=4

Suppose k=3, R=4. All triangle tips together and all pentagon tips together by ANGLE. GLOBAL with B_T>=3 forces two distinct corner groups Y (three triangle tips) and Z (five pentagon tips). Indeed one group would require 8+3-2<=8, false.

For Z, p-q=2, RES gives p>=3. If p=3,q=1, then w(Z)<=1 by EULER, and all triangle resources outside Z sum to one. Consequently B_T<=2, contradiction. Thus p(Z)=4,q(Z)=2: all triangle resource lies there. Necessarily all three triangle open roots are there. EULER gives w(Z)<=3, so w(Z)=B_T=3 and Z is a disk.

For Y, p=0,q=2, so 2chi(Y)=1+w(Y); hence w(Y)=1 and Y is a disk. All p and q are now exhausted. By Klocal and nonnegative root resources every tip-free complement has w=0. The triangle tips are unsplit and there is exactly one original root on each triangle side.

We use only actual endpoint classes of these two disks and positive lengths. There is exactly one extra exterior flat besides the three triangle roots in Z, namely the one in Y.
- If that flat lies on the triangle, it is an added cut (p(Y)=0). Every triangle interval then touches Y, and every pentagon exterior vertex belongs to Z. No cross is possible. Yet Z is a disk containing both pentagon tips and triangle roots, impossible when N has two components.
- If the flat lies on the pentagon, the triangle has exactly two intervals on each side, with endpoint types Y-Z or Z-Y. Precisely two pentagon intervals touch Y, adjacent at that flat. If they pair to each other, their endpoint order must reverse to match classes, and the flat is a singleton endpoint circuit, contrary to the disk Y containing the three triangle tips. Thus both cross to the triangle, and there are no other crosses. Their total length is at most the pentagon side length (<2), so they occur on different triangle sides. Let their lengths be x,y. The unused intervals on those two sides have lengths 2-x,2-y. Of the four remaining triangle intervals, either those two pair with the two intervals on the third side (forcing (2-x)+(2-y)=2, i.e. x+y=2, impossible), or they pair with each other and the two intervals on the third side self-pair. In the latter case preserving endpoint classes forces reversed endpoint order on that self-pair, isolating its middle flat as a singleton circuit in Z, contrary to Z being a disk containing five pentagon tips.

This proof is independent of the determinant signs of the exterior returns. No cross-pair existence theorem from Dudeney is required. Hence d(3,5)>=4.

Together TRI, TRI4 and this result give d(3,n)>=4 for every n>=5 except n=6. The n=6 lower bound here is 3, not a three-piece construction.

## 5. Systematic three-piece candidate reduction for arbitrary m,n

First, no two-piece dissection exists between different regular polygons. For m=3 use the exclusive-tip diameter bound, for m=4<n use SQUARE. For m,n>=5 distinct, GEN has m+n-2G>=5: if G=e_m+e_n this follows by the parity minima (odd/odd sum>=12, mixed sum>=11, even/even sum>=14). If G=g>e_m+e_n, write m=ga,n=gb with a<b coprime. If g>=5 then g(a+b-2)>=5; if g<5 and m>=5 then a>=2,b>=3, so g(a+b-2)>=9. Hence k>=3. This does not require the two-piece polygonalization theorem or any external two-piece impossibility result.

Now assume k=3, R=4, and order m<n. By GEN, m+n-2G<=8. If G=e_m+e_n, this bounds m+n by 12,14,16 according to the parity type. If g>e_m+e_n, then g(a+b-2)<=8; g>=3 forces a=1 (otherwise a+b-2>=3 and product>=9), so m=g<=8 and n a small multiple. Thus the finite candidate list follows by elementary integer inequalities, not a matching enumeration. Using TRI, TRI4, the pentagon argument, and SQUARE leaves (3,4),(3,6),(4,5),(4,6),(4,8), and for m>=5 only

    (5,6),(5,7),(5,8),(5,10),
    (6,7),(6,8),(6,10),(6,12),(7,14),(8,16).

The following short resource exclusions close all but (5,6) of the latter list. In this section p is m-resource, q is n-resource, w=B+K for a component; total W=B+K. EULER globally says 2 sum chi=m+n+W-8, hence m+n+W even. No-cross exclusions use NC and §2.3.

### 5.1 Coprime and small-gcd pairs

**(5,7).** G=2, so exactly two pure tip groups, W=0 and both disks. In the 5-only group p+q=3 by EULER, q-p=2 by ANGLE, impossible parity.

**(5,8).** G=3, and GLOBAL forces three groups, necessarily a 5-only group and two 4-only groups. RES on the 5-only group gives q>=3, and on each 4-only group q>=1 (p=q+1). Total q>=5>4.

**(6,7).** Again exactly three pure groups (two 3-only, one 7-only). The 7-only group has p=q+2 and p+q>=5, hence p>=4,q>=2. Therefore all m-resource is there, p=4,q=2 (the two m-only groups require q>=1 each). EULER gives w<=1 in the 7-only group. All m-boundary roots must be there and are open roots because it has no m-tip; at least two are required, contradiction.

**(6,10).** G=4, m+n=16 forces four groups, W=0, all disks, necessarily two 3-only groups and two 5-only groups. In each 3-only group q-p=1 and p+q=1, so p=0. All m-boundary roots must be at m-tips because B=0, but all those groups have p=0. Contradiction.

**(6,8).** G=4; tip units are halves (3,4), four units in total. Need g0>=3.
- g0=3: W=0 and three disks, no cross. Hence all three groups pure, either a 6-only and two 4-only groups or two 3-only and one 8-only group. In the first case the p minima are 1,2,2, exceeding 4. In the second the 3-only groups have p=0,q=1, so m-root resource at m-tips is absent with B=0, impossible.
- g0=4: four pure half-groups. The 3-only groups have p>=0,q>=1; the 4-only groups have p>=2,q>=1. Both total budgets force p=0,q=1 in the former and p=2,q=1 in the latter. EULER forces w=0 in the former and w=1 in the latter (both disks). No resources remain outside. All m-roots are in the latter two groups, which have no m-tips, so B_m>=2. This uses both flats, making them exactly two open m-roots and no other flats or cuts anywhere. The n-polygon has eight full exterior side intervals. Any cross partner in the m-polygon can touch no m-tip (m-tip classes and n-tip classes are distinct disks), and two open roots provide at most one such inner interval. But the number of crosses is even because the eight n-intervals not crossed are paired in twos. Thus no cross. Each 4-only disk contains an m-root as well as n-tips, impossible when N is disconnected.

### 5.2 The remaining multiple pairs

**(5,10).** G=5; g0>=4. If g0=4, W<=1 and parity forces W=1. No cross by side ratio >2, but sum chi=4>e_m+e_n=3, contradicting NC. If g0=5, use mixed-parity units i=t,j=v, total 5+10. Each group uses >=3 units, so every group uses exactly three; congruence 2i-j=0 mod5 leaves only (1,2). Then p=q and p+q>=1, each p>=1, total p>=5>4.

**(6,12).** G=6, W<=2 and even. If W=0, no cross and sum chi=5>e_m+e_n=4. If W=2, sum chi=6 and g0=6, all corner-bearing components disks. Same-parity units t=i,v=2j' give total 6+6, every group uses at least two, hence each uses exactly two. A pure group needs three units, so each is (t,v)=(1,2). Then p=q and EULER gives p+q=1+w, forcing w odd >=1 at each of the six groups, contrary to W=2.

**(7,14).** G=7, W<=1 and odd, hence W=1. No cross by side ratio >2, but sum chi=7>3, contradiction.

**(8,16).** G=8, W=0. No cross, but sum chi=8>4, contradiction.

This proves the stated reduction except for the square-octagon case, handled next. Each exclusion is an evaluation of the common angle/Euler resource system and, in two cases, the no-cross or endpoint order constraint. No finite list of geometric matchings is generated.

## 6. New disk-only obstruction and square-octagon exclusion

### 6.1 General disk-only field separation

Theorem (DFA). Suppose a dissection between two regular polygons has the exterior band neighborhood from §1 and **every** complementary component is a disk. Normalize one polygon side to 1 and let b>0 be the other side. If b^2 has a negative real algebraic conjugate, the dissection is impossible.

Proof. X is connected; capping N with disks cannot join distinct N components, so N is connected and there is a cross band. Align the second placement by postcomposing with the inverse of the cross return (then choose convenient origins); choose an initial horizontal side of the first polygon. All exterior directions in the two charts now have rational angles. The linear part of each return, preserving or reversing, maps its known side direction to one of the two signed partner directions. Thus its matrix has rational-angle sine/cosine entries and belongs to a finite totally real field.

Let Theta be the graph with two vertices (levels) and k edges (owners); the map X->Theta collapses level graphs and caps to vertices and takes annulus height to its owner edge parameter. The induced map on fundamental groups is onto, since one may traverse an owner edge and return along a reference owner using connected level graphs to join the ends. Because all complements are disks, inclusion N->X surjects on fundamental groups. The band core words together with the cap paths therefore generate the relative owner group, and with one cross path generate its groupoid. In the aligned chart the cross return has identity linear map; consequently each actual owner linear matrix is a product of the rational-angle return matrices and their inverses. All lie in a single finite totally real field K, enlarged to contain the unit polygon vertex coordinates/directions. This works also if some owners reverse orientation, because the linear reflection determined by two rational-angle directions has rational-angle coefficients. No rotation-group finiteness classification is used.

The finite system of unknown refined exterior vertex coordinates, owner translations (fixed actual linear matrices), signed interval lengths, endpoint equations along each return word, side collinearity and prescribed polygon-tip coordinates has coefficients in K and right-hand side b0+b b1 over K. Its actual data are a real solution. Since b^2 has a negative conjugate, b cannot lie in any totally real algebraic field containing b^2: extend the negative embedding and a real square would be negative. Thus b notin K. Rational-field row reduction / left nullspace separation gives a solution to the b0-only system: the first polygon is fixed and all tips of the second collapse to its origin. Formal interval lengths need not be positive.

We must justify area equality for this formal solution; arbitrary formal internal vertices were not introduced. Use the finite height-defect identity HD of Dudeney R2 §2, in its general word form. For completeness, a unimodular affine map g(x)=Ax+t, det A=delta, lifts to (x,z)->(g(x),delta z+[t,Ax]+c_g), where [x,y]=det(x,y). Such lifts form a group, and

    [g(x),g(y)] = delta [x,y]+f_g(y)-f_g(x),
    f_g(x)=[t,Ax]+c_g.

Choose a lift of every directed owner edge and its inverse on the reverse edge. The two endpoint flag weights for a paired directed interval cancel its cap area contribution except for the telescoping lift displacements around the endpoint circuits. The required endpoint-order sign is -delta: each congruence step switches level (the cap orders are first positive and second negative) and changes positive owner direction by its determinant; each ordinary seam step reverses positive owner traversal. An exterior-to-exterior path has one more congruence step than seam steps, giving -delta. Thus the R2 HD cancellation applies including reversing pairs. More explicitly the weight at a flag is delta times its start/end sign times f_g(x); along the circuit successive signs change by the determinant, so the sum is the signed height displacement of the circuit word. Each endpoint circuit bounds a complementary disk in X, so its word in the free graph Theta is trivial. Its formal affine lift is therefore identity for EVERY assignment of owner translations and lift constants. Every displacement is zero. This proves equality of directed cap double areas for all formal endpoint solutions, without extending a section across the wild internal boundaries.

Along a full side, all formal steps are collinear, so the determinant sum telescopes to the determinant of the endpoints of that full side. Thus the formal first polygon retains its positive double area, while the formal second has zero area. This contradicts HD. QED.

DFA is a conditional obstruction on the complement topology, valid for arbitrary finite k and allowing all signs; its next application proves that topology from the real dissection, not as an assumption.

### 6.2 d(4,8)>=4 in the curved model

Suppose octagon to square with three pieces. Use octagon side1, square side b=sqrt(2(1+sqrt(2))), R=4, t=#octagon tips, v=#square tips in a complement. By ANGLE,

    t=2i, v=j, i-j even; total i=4,total j=4.

Every nonempty corner group uses a positive even number of units i+j, at least two, so g0<=4. Square opposite tips cannot be in the same piece, as in §3; four whole square sides would require four different owners. Thus at least one open square root exists, B_S>=1. Set W=B+K. GLOBAL is

    2 sum chi(P) = 4+W, W>=1, W even.

Therefore g0=3 or 4.

If g0=3 then W=2 and sum chi=3. All three corner groups are disks. The unit total eight forces exactly two small groups (i+j=2) and one large (i+j=4). For a small group the only possibilities are

    (t,v)=(2,1),(4,0),(0,2).

Their q-p values are respectively 0,1,-1. In every case the parity equation t+v+w-p-q=0 mod2 forces w odd, at least one. Hence the two small groups consume all W=2. Every refined exterior vertex (tip or flat) lies in one of the three disk groups. Since every complementary boundary circuit contains a cap gap, there can be no additional complementary component without exterior vertices. Thus all complements are disks.

If g0=4 all four groups have i+j=2 and are precisely the same three possible small types. RES gives p>=1 for each type: for (2,1) use p=q and p+q>=1; for (4,0) use q=p+1 and p+q>=2; for (0,2) use q=p-1>=0. Since total p=4, each p=1, exhausting the octagon resource. By ANGLE summed over all four groups the q total is also 4, so no resources remain outside them. For each of these types with p=1, EULER becomes

    2 chi(P)=1+w(P).

Hence chi=1 and w=1. A tip-free component with zero resources has w=0 by Klocal; hence every exterior vertex belongs to the four disks. Again no other complementary components exist. All complements are disks.

Apply DFA: b^2=2(1+sqrt(2)) has conjugate 2(1-sqrt(2))<0. Contradiction.

This closes all octagon three-piece cases in one curvature-parity argument, followed by one field-separation obstruction. It does not require the polygonal material sector graph VD, the octagon 4B virtual interval construction, or the D11 terminal rank proof. It does not even require the endpoint orientation-preserving restriction of the Hermitian method. This is a different proof of the desired curved lower bound; no four-piece witness or four-piece exclusion has been obtained.

### 6.3 Combined three-piece status

The unconditional new arguments of §§3–6 leave only (3,4),(3,6),(4,5),(4,6),(5,6) as possible distinct three-piece pairs. Retain the earlier direct-shortening lower-bound route for (3,4) (paper proof, not independently reverified in this round), and only four pairs remain:

    (3,6), (4,5), (4,6), (5,6).

This is a necessary list, not an equality characterization of the set d<=3. Same-polygon pairs have d=1; no distinct pair has d=2. No member of this residual list is declared feasible. In particular square–pentagon and square–hexagon three-piece exclusions have NOT been completed. For the square–dodecagon the present lower bound is 4, not 5.

## 7. Higher-dimensional area theory

The supply of finite exterior bands is now unconditional for finite k Jordan dissections of convex polygons. The following algebraic formulas make their hypotheses explicit. They are not a claim that all returns preserve orientation.

### 7.1 Real dimension for reflecting returns, and character corrections

Use f cap polygons (f=2 in our problem), e paired exterior intervals, c endpoint flag circuits. In each cap's chosen directed order a paired vector x has partner -delta A x, A an orthogonal 2x2 linear transport and delta=det A. Let Z be the real space of compatible independent paired vectors closing on every cap. At an endpoint class coherent potentials transport by A between flags; a nonidentity local linear holonomy is a rotation (its determinant is +1 around the contractible vertex link). Its only fixed vector is zero. For an identity class allow an arbitrary two-vector. Let P0 be the image of their directed differences. Put r=#nonidentity classes. Let d0 be the dimension of the global parallel sections of the linear transport system on the face adjacency graph, summed over its connected components.

Closure rank is 2f-d0. Indeed a left annihilator of the closure map assigns covectors to cap charts satisfying the relations for delta A across paired edges. Identify covectors by the Euclidean inner product. This is the determinant-twisted transport system; conjugating by the constant quarter-turn J maps A to delta A, so its parallel-section dimension is d0. This proves the rank, including loops and disconnected graphs. The potential map has kernel of dimension d0: zero edge differences mean one constant vector on each cap, coherent across pairs. Such a global parallel section automatically vanishes at nonidentity classes. Thus

    dim_R (Z/P0)=2e-2f-2(c-r)+2d0.                    (RDIM)

AQ's pairwise determinant cancellation from R2 §3.1 applies unchanged: for a coherent potential u at the vertices, its own area cancels on paired intervals, and the mixed determinant sum with any compatible x is sum_i [u_start+u_end,x_i], canceling on a partner because its second argument is -delta A x_i and det A=delta. Hence the directed area is a real quadratic form on H_R=Z/P0 even with reflecting return words.

For actual two-polygon k-piece dissections chi(X)=4-2k, chi(N)=2-e. The complement sum is e-2k+2. Every disk complement contributes one trivial local boundary word, and every nondisk has chi<=0. Therefore c-r>=e-2k+2, and

    dim_R H_R <=4k-8+2d0.                             (RPIECE)

This statement includes disconnected exterior systems; d0 is not silently set to zero.

If all exterior transports preserve, use complex coordinates over a conjugation-stable field L containing the rotations. Let epsilon be the number of connected face components having trivial rotation character (then each contributes one complex constant). The complex form and dimension are

    dim_L H=e-f-c+r+2epsilon;
    dim_L H <=2k-4+2epsilon (f=2).                    (CPIECE)

For connected nontrivial character epsilon=0 and this is the earlier PIECE bound, now supplied at every finite k by §1. If trivial or disconnected, the correction is essential. In the connected orientable exterior polygon quotient with genus g, e-f-c=2g-2, giving 2g-2+r+2epsilon.

### 7.2 Identify the quotient with local-coefficient cohomology; nondegeneracy

This also explains precisely the connection to Thurston/Veech rather than claiming their area form as new.

Glue the abstract directed cap polygons along paired intervals with the actual endpoint order. The links are the degree-two flag cycles, so the result Sigma is a finite closed surface, possibly disconnected and nonorientable when reflecting return orders occur. Across each paired edge place the actual orthogonal linear transport A, obtaining a flat real rank-two local system E on the complement of the finitely many vertices. The determinant character of E is the orientation character of Sigma: the cap reference orientations transport consistently across an edge when the directed order reverses (delta=+1), and change when it agrees (delta=-1). At identity vertices the local system extends; fill them back in. Remove small open disks at the r nonidentity vertices to form a compact surface U with boundary (per component). The local system on each remaining boundary circle is a nonidentity rotation, so its cohomology in degrees 0 and 1 vanishes: the cellular circle differential is A-I, invertible over R (or L for unitary complex rank one).

Here is an explicit identification H_R=H^1(U;E). Truncate all vertices initially into small polygons. A cap becomes a polygon with long original edges and short link edges. A compatible edge-vector assignment is a local-system cellular 1-cochain; cap closure is the cocycle condition. At each link, a cocycle can be made zero on all short edges by a vertex coboundary: for nonidentity holonomy the circle differential is invertible up to subdivision, and for an identity link the original vertex is filled by a disk, so the restriction is exact. The remaining gauge freedom consists precisely of transported constants at identity classes and zero at nonidentity classes. With the short edges zero, the cap closure and long-edge relations are exactly Z, and the remaining coboundaries exactly P0. Filling the identity link disks with zero cochains makes this equivalent to the stated cohomology. Subdivisions/triangulations do not change the cohomology. This gives an isomorphism, not just a dimension analogy.

The determinant pairing E tensor E -> orientation local system is nondegenerate and skew. The cup pairing of two degree-one cohomology classes is therefore symmetric with the determinant coefficient pairing (the degree-one sign and skew pairing sign cancel). Evaluate on the relative orientation fundamental class. By the boundary acyclicity above, H^1(U,boundary U;E)->H^1(U;E) is an isomorphism; if there is no boundary this is immediate. Poincare–Lefschetz duality for local coefficients makes the resulting pairing nondegenerate (E is canonically isomorphic to E^* tensor the orientation line by determinant). This applies componentwise, including trivial holonomy cases.

This is exactly the exterior area quadratic form, up to the fixed harmless convention for double area: triangulate the truncated caps, set the short edge vectors zero, and extend a closed cap assignment to diagonals by partial sums. The determinant cup evaluation on each oriented triangle uses its two successive vector differences; their determinant is its directed double area. Interior triangle-edge contributions telescope to the cap determinant sum. Thus the pairing is the polarization of the exterior area, not an unrelated intersection form. In the preserving case it is the real part/polarization of the usual Hermitian form obtained from the unitary rank-one twisted cup product (imaginary part of the conjugate cup evaluation). Nondegeneracy of the real form implies that of the Hermitian form.

This shows that the radical of the compatible vector-space area form on Z is exactly the potential image P0, under the stated exterior local-system conventions. In the finite rank-one unitary case it gives the parabolic twisted-cohomology model (with trivial-monodromy vertices filled). It is consistent with the known signed triangle area form of Thurston and the twisted period area form of Veech. It applies to our formal signed cap developments; it does NOT assert that these developments give a positive flat cone metric. In particular a signature formula for a positive metric with prescribed positive cone angles cannot be transferred without checking its hypotheses.

### 7.3 Higher-dimensional KR and necessary rank

Now restrict to preserving returns, connected nontrivial rotation character, and two polygon side scales as in R3. Take a conjugation-stable field L containing the aligned directions and the real reference double areas A0,B0>0. Assume there are rational solutions Mu=b_first, Mv=b_second for unit/reference side demands (e.g. actual independent side scales over Q), and assume A0/B0 is not a square in Q. For regular polygons these hypotheses must be checked for the particular pair; they are not asserted for every pair.

Let N_Q=ker_Q M and V_Q=span_Q(u,v)+N_Q. For a complex side coefficient vector z with Mz=x b_first+y b_second the directed area is

    Q(z)=A0 |x|^2 - B0 |y|^2 + (1/(2i)) z* Omega z,   (SCALE)

where Omega is the integral skew form of the within-side pair order, counted on all occurrences (as in R3). The chord terms are the two whole reference polygons; the skew term is the sum of determinants of the internal ordered steps on each side. Every such assignment closes and obeys the paired linear vector relations, so the restriction's rank is at most dim_L H<=2k-4.

Set rank_Q(Omega restricted to N_Q)=2s. Split N_Q over Q into its skew radical N_0 and a rational symplectic part of dimension 2s. Shift u,v by rational kernel vectors to make them Omega-orthogonal to the symplectic part; this preserves side demands. On the symplectic part the Hermitian form is a purely imaginary nondegenerate skew matrix, with signature (s,s). The remaining block has two scale coordinates and the radical N_0. Let

    t = rank_Q (N_0 -> Q^2, k -> (Omega(u,k),Omega(v,k))),

so t=0,1,2. The rank t is independent of the chosen scale lifts and the symplectic complement.

The exact rank of the remaining block at the actual real embedding is:
- t=0: rank 2, since its 2-by-2 scale block has determinant -A0 B0-D^2/4<0.
- t=1: rank 3. Choose rational scale directions so one is paired nontrivially with a radical vector k and the other, (x,y) not zero, annihilates all radical vectors. The first direction and k form a nonsingular hyperbolic 2-by-2 block (k has zero diagonal). Eliminating its cross term with the second direction leaves the second diagonal A0 x^2-B0 y^2 unchanged: it has no pairing with k, and the first diagonal of the inverse hyperbolic block is zero. This rational direction's diagonal is nonzero by the nonsquare assumption.
- t=2: rank 4, since the two scale directions pair invertibly with two independent radical vectors, giving a block [[G,C],[C*,0]] with C invertible.

Hence

    rank_L Q|V = 2s+2+t,
    2s+2+t <=2k-4,
    k >= 3+s+ceil(t/2).                               (HKR)

The rank statement is over L (all nonsingular minors remain nonzero under field extension), and the signature statements are at the specified real embedding. For t=0 the signature is (s+1,s+1); for t=2 it is (s+2,s+2); for t=1 it has one additional positive or negative direction besides (s+1,s+1), as determined by A0 x^2-B0 y^2. These are genuine necessary inertia bounds for the full exterior Hermitian form. At an embedding commuting with conjugation, use the conjugated diagonal and skew matrix; the restriction's inertia cannot exceed that of the conjugated full form. The rank minors are algebraic identities and therefore survive such embeddings.

For k=3 this forces s=t=0, exactly KR: Omega(N_Q,V_Q)=0. For k>=4 it quantifies what is lost: a nonzero skew kernel, or a nonzero pairing of its radical with the scale coordinates, consumes dimension. For example t>0 already forces k>=4; s>=2 forces k>=5, and s=1,t>0 forces k>=5. It is not legitimate to assume the entire side kernel radical vanishes once k>=4.

The general finite endpoint incidence EI remains available for preserving returns: rank of signed side incidence = number of full sides minus number of side-graph components, bounded by endpoint graph cycle rank plus dimension of tip differences. Thus HKR, CPIECE and EI constrain different aspects of the same actual exterior data. With reflecting returns the real formula RPIECE still holds, but a common complex scalar on the two paired occurrences does not in general respect an antilinear reflection; the complex SCALE/HKR argument is not asserted in that regime without passing to an appropriate orientation cover and treating its independent variables.

We have not derived a uniform bound on s,t from m,n for all possible preserving-return diagrams, nor a global high-dimensional norm contradiction. The arithmetic norm of the determinant of a two-dimensional *split* Hermitian plane does not automatically constrain a particular two-scale subplane of a higher-dimensional form: the ambient isotropic vectors can lie outside that subplane. A separate signature, lattice, or full endpoint restriction is needed. R4 SAT's integral potential saturation continues to hold whenever each connected endpoint component has a nonidentity vertex and unitary integral transports; this does not imply unimodularity of the entire integral cohomology lattice. No unproved lattice discriminant or primitivity is used here.

## 8. External literature and sequence status

Sources inspected in this turn; exact minima, conjectured entries and construction upper bounds are separate. The internal paper results above are not claims of chronological novelty.

- OEIS [A110000](https://oeis.org/A110000), NAME, DATA, OFFSET, COMMENTS, EXAMPLE: n=3..10 data 1,4,6,5,8,7,8,7; conjectured minimum, reflections permitted, simple boundary curves required; listed values are not established exact merely by the entry. The linked Theobald construction catalogue supports these upper values. OEIS's wording uses "polygonal" in the title but comments specify simple curves; this manuscript addresses the user's explicitly stated closed-Jordan model, not an assumption of equivalence of the two minima.
- OEIS [A110312](https://oeis.org/A110312), NAME, DATA, COMMENTS: n=3..20 data 4,1,6,5,7,5,9,7,10,6,11,9,11,10,12,10,13,11. Direct open was temporarily inaccessible; the full relevant record was retrieved by targeted search, including conjectural status and reflection/simple-curve comments. The record cites Demaine et al. for a(3)=4; their original theorem's orientation convention must not be silently generalized. In this manuscript the reflection-inclusive Dudeney paper route is inherited from the user's R1–R4; its independent audit is not redone.
- Gavin Theobald [Triangle dissections](https://www.gavin-theobald.uk/HTML/Triangle.html), table and named sections for triangle–pentagon (6), hexagon (5), heptagon (8), octagon (7), enneagon (8), decagon (7), hendecagon (11), dodecagon (8); [Square Even](https://gavin-theobald.uk/HTML/SquareEven.html) and [Square Odd](https://gavin-theobald.uk/HTML/SquareOdd.html), tables and named sections, support the listed construction counts. These are published/catalogued construction upper bounds, not independent execution of the geometric witnesses in this round.
- Kranakis, Krizanc, Urrutia, *Efficient Regular Polygon Dissections*, Geom. Dedicata 80 (2000), 247–262, DOI 10.1023/A:1005292125553. Author-hosted [conference-version PDF](https://www.matem.unam.mx/~urrutia/online_papers/dissections.pdf), §4.2 Theorem 8, viewed text and PDF p.13 (zero-based) screenshot: convex n-gon to square polygonal lower bound ceil(n/4), via polygonal convex/reflex counts. The paper distinguishes glass-cut bounds and polygonal-cut bounds. Our arbitrary-Jordan ledger proof does not rely on its successive-cut assumptions; it strengthens the bound for the regular-polygon model as in SQUARE. We inspected the author-hosted version, not a page-by-page comparison of journal and conference versions.
- Sloane & Theobald, *On Dissecting Polygons into Rectangles* (2023), [arXiv:2309.14866](https://arxiv.org/abs/2309.14866), abstract: same simple-cut and reflection convention for square and arbitrary rectangle; construction upper bounds for rectangles are separate and often smaller. The rectangle problem is not interchangeable with fixed regular polygon targets. No rectangle construction has been used as a square or triangle upper bound.
- W. P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, [arXiv:math/9801088v2](https://arxiv.org/abs/math/9801088v2), [HTML](https://arxiv.org/html/math/9801088v2), §§3.2–3.3, cocycle description and Prop. 3.3. The Hermitian area expression is the oriented triangle determinant sum; positive-curvature sphere cone metrics give signature (1,n-3). This is an existing area-cocycle structure, not our novelty. Our §7.2 identifies the exterior formal signed vector quotient directly with its local-coefficient algebraic counterpart.
- W. A. Veech, *Flat Surfaces*, Amer. J. Math. 115 (1993), 589–689, DOI 10.2307/2375075. Bibliographic identity verified; complete primary text not retrieved in this round. The signature/period results were inspected via the next paper's explicit attribution and description, not claimed as an independent primary-text reconstruction.
- S. Ghazouani & L. Pirio, *Moduli spaces of flat tori with prescribed holonomy*, [arXiv:1604.01812v2](https://arxiv.org/abs/1604.01812v2), [HTML](https://arxiv.org/html/1604.01812v2), §3.4 (Veech's result, twisted H^1 period map, nondegenerate area Hermitian form, §14 signature reference), §6.6 Prop. 6.7 (specific signatures for positive cone-angle hypotheses). The signed cap developments in our problem need not give a positive Euclidean cone metric; we therefore use local-coefficient duality to obtain nondegeneracy rather than transfer those special signature formulas unconditionally. The research novelty question is the coupling to the dissection's piece budget and side incidence, not the existence of area Hermitian forms.

The previously cited polygonal F21 proof and D11 terminal manuscript were consulted within their pinned scopes; no unresolved independent audit is represented as complete. The new square-octagon proof has different dependencies.

### 8.1 Lower and construction upper values for the two sequences

The following are *paper lower bounds of this manuscript*, except the inherited Dudeney lower result at (3,4); the upper values are independently catalogued constructions, not newly proved optimal. The OEIS column records the inspected listed values, not equality claims.

| n | A110000 listed | lower d(3,n) | triangle construction upper |
|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 |
| 4 | 4 | 4 (inherited R1–R4) | 4 |
| 5 | 6 | 4 | 6 |
| 6 | 5 | 3 | 5 |
| 7 | 8 | 4 | 8 |
| 8 | 7 | 4 | 7 |
| 9 | 8 | 4 | 8 |
| 10 | 7 | 4 | 7 |
| 11 | not listed in inspected entry | 5 | 11 |
| 12 | not listed in inspected entry | 4 | 8 |
| 13 | not listed in inspected entry | 5 | 12 |
| 14 | not listed in inspected entry | 5 | 11 |
| 16 | not listed in inspected entry | 6 | 12 |
| 18 | not listed in inspected entry | 6 | 12 (reflection allowed) |
| 20 | not listed in inspected entry | 7 | 13 |

| n | A110312 listed | lower d(4,n) | square construction upper |
|---:|---:|---:|---:|
| 3 | 4 | 4 (inherited R1–R4) | 4 |
| 4 | 1 | 1 | 1 |
| 5 | 6 | 3 | 6 |
| 6 | 5 | 3 | 5 |
| 7 | 7 | 4 | 7 |
| 8 | 5 | 4 (new Jordan proof) | 5 |
| 9 | 9 | 4 | 9 |
| 10 | 7 | 4 | 7 |
| 11 | 10 | 5 | 10 |
| 12 | 6 | 4 | 6 |
| 13 | 11 | 5 | 11 |
| 14 | 9 | 5 | 9 |
| 15 | 11 | 6 | 11 |
| 16 | 10 | 5 | 10 |
| 17 | 12 | 6 | 12 |
| 18 | 10 | 6 | 10 |
| 19 | 13 | 7 | 13 |
| 20 | 11 | 6 | 11 |

Most immediate gap: 4<=d(4,8)<=5. A four-piece construction or a four-piece impossibility would close it. No such result is claimed here. Other target gaps include 3<=d(4,6)<=5, 3<=d(4,5)<=6, 4<=d(4,12)<=6, 3<=d(3,6)<=5, 4<=d(3,5)<=6. Neither the OEIS pentagon conjectural assertion nor external restricted reflex-count exclusions are taken as unconditional minima.

## 9. Verification boundary and research consequences

The derivations here are direct paper proofs. The finite candidate arithmetic of §5 was cross-checked by a small calculation of the gcd bound (integers only); the lower tables were evaluated from the proved formulas. Neither this check nor any geometric enumeration is a premise. No code or checker is needed to use the proof. The arbitrary-k finite physical graph and straight carrier selection were taken from and rederived using the fixed equivalence manuscript; we have filled the omitted uncut-annulus and tip-free-complement steps. Standard Jordan/Schoenflies and finite graph embedding facts remain actual topology inputs. The disk-only theorem uses the finite height-defect algebra from Dudeney R2, with its assumptions re-established here; we did not rerun the older Dudeney terminal audit or the upper witness. The high-dimensional nondegeneracy argument additionally uses standard local-coefficient Poincare–Lefschetz duality, not an unverified signature transfer.

For subsequent research the four small three-piece residual pairs, especially square–hexagon and square–pentagon, are now genuinely isolated. Square–octagon has a one-piece gap between lower and known upper. A more refined treatment of the complement annuli and higher-rank complements, or a lower bound on the HKR rank/inertia in terms of actual side incidence, may yield four-piece improvements, but neither has been proved in general. Integral saturation is not full integral unimodularity. No speculative extension is counted as a result.

For Lean, the all-k geometric interface is a reusable target: physical graph from finite multi-sites, carrier packing, exterior first-return finiteness, owner annuli including uncut circles, local Klocal, ANGLE/EULER. GEN, DIAM, RES, TRI, SQUARE, the finite small arithmetic exclusions, and the octagon parity argument then require only elementary integer arithmetic and explicit graph facts. DFA is finite free-word algebra and field separation. The high-dimensional local-system theorem is separable and has greater topological formalization cost.

Existing research and formalization branches remain unchanged. No Context writeback was requested. This file is the standalone first-round research deliverable on the new independent branch.
