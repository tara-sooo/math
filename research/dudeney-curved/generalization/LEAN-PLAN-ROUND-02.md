# Lean plan, round 2 — elementary extension, no Torhorst contract

2026-12-04 JST. Supersedes the proof-dependency design in LEAN-PLAN.md at ca3c966d62f8820908186971d1f41cd10aa79c98, retaining its audited statement interface. The complete replacement ordinary proofs are in ROUND-02-ELEMENTARY.md. This is an implementation plan, not an elaborated Lean project; theorem signatures below are proposals, not claims of compilation. No changes to research/dudeney-curved-formalization or the seven role branches.

## 1. What changed

Delete these required proof contracts from round 1:
- abstract finite approximate-invariance property of a group, quotient/normal-subgroup extension, finite probability measure;
- TorhorstLC and TorhorstJordan;
- finite-component attachment of a disconnected LC barrier to a connected continuum;
- no-cut-point lemma for a core as a prerequisite of Jordan recovery;
- third-owner general LC recovery.

Retain regularization, metric tip ownership, common frontier of two domains, the cycle certificate, existing Jordan proof and its fixed statement. Replace area averaging by integer-index injection; recover the last owner using the existing arbitrary-crosscut induction. The polygonal subclass is independent of the general LC module and the all-k area module. For general LC recover each good core separately using the new two-domain proof, then use the same two-cut completion. No inverse-Jordan theorem or conformal extension theorem is an additional assumed contract.

Do not interpret these removals as a measured reduction of the total Lean LOC: Torhorst was an external standard theorem, whereas its replacement below needs formal proofs of several elementary lemmas. The direct third-owner/polygonal paths are strictly smaller at the proof-interface level. The general LC path has an explicit, bounded list of proof obligations rather than a large complex-analysis import.

## 2. Proposed modules and independent fast path

Use the current pinned Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c / Schoenflies 05a43d29cde026618777db3d4e4316204ccca237 toolchain when integrating; same pins as current seven-role scaffold. The original Statement.lean remains canonical. The following are module names for later implementation, not files claimed to exist.

    Statement / existing JordanPieceTopology
        |
        Core (regularization)
        |             \
        |              NullArea (finite null boundary specialization)
        IntegerBoxArea    |
        |                 |
        SmallCores / TwoDomain (tips, complement, common frontier)
        |        |                |
        |        PolygonCore      LCRecovery
        |        |                |
        |        +-------+--------+
        |                |
        +---------- CrosscutCompletion
                         |
                 existing Jordan LowerBound
                         |
                 generalized LowerBound

All-core-Jordan model: just Core and existing arbitrary-scale Jordan theorem. Polygonal full class: Core + NullArea + SmallCores + PolygonCore + existing fixed-scale Jordan theorem (CrosscutCompletion optional if all three cores individually polygonal). Two individually known Jordan cores: Core + IntegerBoxArea + SmallCores + CrosscutCompletion. Full BarrierGood class adds LCRecovery for two cores. Arbitrary compact connected-interior class still lacks a proof for the >=2 non-LC cases.

Do not block the first three exports on completion of LCRecovery. In particular no general metric path-to-arc theorem is needed on the polygonal fast path.

## 3. Shared interface / data boundary

Keep CompactPlacement, core, CoreJordanDissectsInto, GoodCompactDissectsInto, GoodCompactArbitraryScaleLowerBound and GoodCompactMinimumFour as proposed in round-1 plan. Preserve exactly the old BarrierGood definition (compact LC witness); a more general closed LC barrier can be an internal theorem interface. For the common-frontier structure, use e.g.:

```lean
-- Proposed Lean-style contract, no theorem body or declaration is compiled here.
structure TwoDomain (K U V : Set Plane) : Prop where
  compactK : IsCompact K
  openU : IsOpen U
  openV : IsOpen V
  connectedU : IsConnected U
  connectedV : IsConnected V
  boundedU : Bornology.IsBounded U
  disjointUV : Disjoint U V
  complK : Kᶜ = U ∪ V
  frontierU : frontier U = K
  frontierV : frontier V = K
  interiorK : interior K = ∅

def ClosedBarrier (K D : Set Plane) : Prop :=
  ∃ L : Set Plane, IsClosed L ∧
    LocallyConnectedSpace ↥L ∧ K ⊆ L ∧ L ⊆ Dᶜ
```

Can use Set.EqOn etc. and simp lemmas for subtype local connectivity. No assumptions on piece boundary measures. A is regular closed iff closure (interior A)=A. The final topology result shape is

    twoDomain_jordan : TwoDomain K U V ->
      (ClosedBarrier K U ∨ ClosedBarrier K V) -> IsJordanCurve K

Here IsJordanCurve is the audited sphere parametrization; internal arc/loop proofs use Schoenflies.IsJordanCurve and the same adapter planned for the seven-role project. Use the actual existing plane alias and verify equality of the two definitions when writing the source. Do not silently replace an audited piece predicate by homeomorphic open interior.

The round-1 BarrierGood holds whenever the original boundary is LC; core LC is handled by ClosedBarrier K V with L=core P, not by assuming hereditary LC of its frontier. Original-set connectivity remains unnecessary. Show twoDomain_jordan produces an audited JordanPiece from A=cl U using forward separation and boundedness.

## 4. Area: formal indices, not group distributions

### 4.1 General finite counting lemma

First formalize a library-independent reusable pointwise-to-volume lemma. Abstract data:
- finite types F,E with #F>0;
- actual isometries gF : F -> (Plane ≃ᵢ Plane), gE : E -> (Plane ≃ᵢ Plane);
- for each owner i, embedding H_i : F ↪ E satisfying gE (H_i z) x = h_i (gF z x);
- the compact placement d of the old plan.

For each x define eligible source Finset by gF z x ∈ interior T, similarly target eligibility. Use classical choice of the unique owner at eligible source indices on the complement of finitely many pullbacks of original frontiers. Map z to H_i z, prove injectivity on the eligible subtype: equal target index implies equal target point lying in two owner interiors, hence same owner, then H_i injective. This proves cardinal inequality. No injectivity of gF or gE, and no injectivity across i off this domain, are needed.

Prove finite count functions are locally constant off the respective finite preimage union of target frontiers. Use the dense set above to extend inequality there. The original bad set is closed nowhere dense only; the target bad set is null. Then integrate finite real/ENNReal indicator sums via measure-preserving affine isometries; conclude

    (#F : ℝ) * area(T) <= (#E : ℝ) * area(S).

This part is reusable for other explicit almost-invariant finite index schemes. It can be implemented before matrices. Avoid combining eligibility and global dense sets into an a.e. claim about piece frontiers.

### 4.2 Construct explicit boxes

Let k=Fin k, box N=Fin k -> Icc(-N : ℤ)(N : ℤ) (finite subtype, use Finset.Icc or Fintype of interval), sign Bool. RotIndex N=box N × Bool. Orthogonal matrix normal form B_i=R_i*J^e_i; rotation commutation and J R J=R⁻¹. Use zpow for rotations. Prove left action formula by finite product and updating a single coordinate:

    a'=(sign(e_i)*n + one_i, e_i xor e).
    A(a') = B_i*A(a).

A map from RotIndex N into RotIndex (N+1) can be an embedding by explicit inverse on its range, not necessarily an equivalence. If working directly with linear isometry equivalences instead of matrices, prove the two-dimensional rotation facts with basis coordinates once. Affine isometry splitting follows from polarization as in §1.1; existing Mathlib affine isometry API can shorten it if confirmed.

Use D_N = Fin k × RotIndex (N+1) and v(d)=A(d.2)^(-1)(b(d.1)). Translation coefficient vectors m:D_N -> Icc(-M)(M). Define g(a,m)(x)=A(a)(x+sum m(d) • v(d)), with the integer coefficient action coerced to real. h_i moves a to a' and updates m at (i,a') by +1. Prove equality of maps by linearity, coefficient update, and v's definition. The enlarged E uses the same D_N, not a larger dimension D_(N+1). The formal embedding proof recovers a via signed unit shift/xor and m by subtracting that unit. No abstract group quotient, decidable equality on real isometries, support normalization or probability mass is required.

Compute cardinalities by products of finite intervals; use positive real division. For fixed N let M grow arbitrarily, d=card D_N fixed; then let N grow. Can express with two sequential epsilon choices, or elementary Tendsto for rational expressions and fixed powers. No estimate uniform in N for M is necessary. Do not execute these boxes: Lean proofs are symbolic over finite cardinalities.

Separately NullArea: if piece frontiers are null, exact cover and disjoint interiors imply target area equals sum of the piece interior areas, by deleting their finite null union. Reuse isometry-invariance lemma. This avoids all integer-box machinery for the polygonal class. The same lemma works for any null-boundary compact pieces.

The target geometry area formulas and actual measure-preserving API for Euclidean isometries remain implementation obligations; the existing formalization may share them. The present turn did not verify an exact measure-preserving theorem signature.

## 5. Two-cut completion: reuse the existing forward geometry

Use the already planned arbitrary CC adapter, from the actual pinned theorem:

- Schoenflies.JordanClosed.jordan_curve_theorem (namespace Schoenflies; file JordanClosed.lean) returns IsSeparating with two open components and common boundary.
- Schoenflies.crosscut_theorem in the same file consumes IsCrosscut C P p q and IsCutPair C p q A₁ A₂. The former has a polygonal field; use the R2 §1.1 chart of the union P∪A₁ to make P a model straight side. Pull back closure/component labels. Do not pass a wild P directly as an IsCrosscut.
- Schoenflies.jordan_schoenflies_of_homeomorph (JordanSchoenflies.lean) takes a homeomorphism of curve subtypes and extends it to a plane self-homeomorphism. This is exactly the needed chart.
- Schoenflies.IsJordanCurve.of_two_arcs and IsArcBetween.concatenate appear in INVENTORY. Use the former for simple loops, the latter for compatible arc joins; inspect signatures when implementing.

Strengthen the R2 extraction internally (do NOT modify its active role source):
- Input: regular closed partition, every original interior connected/nonempty, k-1 specified boundaries Jordan, each selected boundary has >=2 exterior points.
- At each step enumerate *components of complement of a closed subset of the parameter circle*, not arbitrary boundary intersections. Each interval closure a proper arc with different endpoints. Two exterior points suffice, no Baire proof of exterior arc ownership needed in Dudeney after unique tips.
- For any finite family of such components the induction yields 1+number of inserted arcs open Jordan cells, all disjoint from original interiors' boundaries, each containing an original interior. Injection cell -> original owner yields <=k. If there were >=k components, take k, contradiction; hence finite. Store finite list rather than countable enumeration.
- After selecting k-1 curves the last frontier is contained in their union plus exterior. This uses cover and regular closedness only; no local topology for last core.
- Final cells are original connected interiors; closures equal cores. Extract last IsJordanPiece, as well as exactly k-1 crosscuts if desired. For k=3 the certificate can be connected to the existing Incidence data but the adapter itself only needs the predicate.

This is the direct implementation target for two known Jordan cores, even if general LC work is delayed. No Torhorst, grid parity, local approaches or path-to-arc extraction added to the existing crosscut code.

## 6. PolygonCore: finite segments and a cycle, independent of general LC

After SmallCores, suppose K ⊆ union of finitely many closed segments. Build arrangement vertices from endpoints and intersections of noncollinear segments; collinear overlaps handled by splitting at all endpoints on that line. Finitely many atoms, unique undirected segments, open interiors disjoint, all meet only at endpoints. Use existing finite segment splitting infrastructure where possible; inspect Schoenflies splitAllAt / subdivide / meetOf and ClosedPolygon.isJordanCurve_carrier (INVENTORY lists these, no exact fitting arrangement theorem established here).

For each open atom show K∩atom clopen: away from vertices/nonincident atoms, local carrier contained in one line; at a K point both connected half-balls belong to different domains, so whole nearby line segment is in K. Use connectedness of open segment, then closure to include endpoints. Thus K equals graph of occupied atoms and occupied vertices. No line chamber enumeration, measure argument or LC theorem is needed for this step.

Vertex degree cannot be 0 or 1 by explicit punctured-ball/slit-ball connectedness (radial path, then circle minus one point). Both U,V approach the vertex. Finite graph minimum degree >=2 -> simple cycle by maximal simple path; no planar Euler. Convert the finite non-self-intersecting polygon cycle to Schoenflies JordanCurve and apply cycle certificate. If library's ClosedPolygon imposes extra constraints (e.g. no collinear redundant vertices), use the existing arc concatenation of the finite straight cycle instead, or remove redundant collinear vertices. Verify actual requirements, do not treat every closed polygonal list as simple.

The entire v1.0.0 compact connected-interior polygonal scope, including nonregular appendages, now has an independent Torhorst-free formalization path. The same graph lemma can certify only two good cores when other boundaries are arbitrary; then use CrosscutCompletion and IntegerBoxArea.

## 7. LCRecovery: smallest new elementary modules

### L1 — closed-LC small arc property

Proposed contracts:
- nearby points of a bounded portion of a closed LC plane set lie in a connected subset of arbitrarily small diameter;
- for every radius ε>0 and bounded subset of closed LC L, there exists δ>0 such that distinct points within δ in that portion have a simple arc in L∩ball(first,ε);
- a compact connected LC set admits a simple arc between any two distinct points.

The first uses finite subcover/Lebesgue number, not LC of L intersect closedBall. The second is the geometric summable-chain refinement of §5.1, uniform limit of continuous piecewise linear interpolants. Lean could use a sequence of finite lists with parameter partition and a refinement predicate; to reduce proof cost use actual dyadic parameter subintervals (pad each finite chain by repeated endpoint until power-of-two length). The ordinary proof does not rely on dyadic mesh tending to zero, since uniform changes suffice. At every step points stay inside an enlarged compact portion. Limit stays in L by vanishing distance and closedness. Need uniform-limit continuous and finite polygonal path interpolation.

General path-to-arc lemma: §5.1 gives a Zorn proof on closed parameter subsets with equal-valued gap endpoints; minimal set has fibers of at most two consecutive points, quotient is a separable compact dense linear order with endpoints. Implement as a metric-subspace lemma using existing order/topology APIs. If an actual path-to-arc theorem is found at the pin it may replace this work; no such theorem was established by the inventory/source checks. Possible alternate proof via nested interval cuts/monotone surjection can be compared during implementation. Do NOT use AccessibleJoin.exists_simple_arc_of_polyAccessible for arbitrary wild endcuts; the latter demands a polygonal access hypothesis. Interior polygonal joins are separate.

This is the only abstract continuum/path theorem beyond elementary connectivity and compactness in the new proof.

### L2 — finite approach components via minimum polygon crossing

State a local contract using axis-aligned square Q(p,r), two basepoints d0∈D and e0∈E exterior to Q with d0 outside B(p,4r), and a closed LC barrier outside D. Output: finite set of components of D∩interior Q meeting Q(p,r/2)'s interior. The conclusion is not finiteness of all components of D∩Q.

Build:
1. Square perimeter parametrization by length in [0,8r] with endpoints identified; complement contains an open interval (E connected meets inside and outside), so open perimeter components are genuine intervals with distinct endpoints in K. Define short by length <δ, choose δ from L1. A short interval's closure plus L arc is a Jordan curve in B(endpoint,r/4), misses inner square and d0, bounded side in same ball.
2. Generic polygonal path in open connected D: start with polygonal reachability, subdivide segments if necessary, perturb finitely many interior vertices inside open-clearance disks to avoid lines through square vertices and to keep all vertices off perimeter. Formalize count of transverse side crossings using finite list of edges; path need not be injective, so count occurrences, not distinct coordinates. Repeated visits to the same physical point count separately.
3. Choose path with minimal count (Nat well-ordering). Two occurrences in one open perimeter interval admit replacement along a radially shrunken/enlarged compact subarc; local endpoint connectors within clear half-disks, ≤1 crossing. If crossing points coincide, the subarc may be constant and only local connectors needed. Can isolate square-specific lemma about radial collar and path splice; no arbitrary-arc collar API required.
4. A short interval cannot be crossed once: the polygonal path intersects its closing Jordan curve only there; at the transverse crossing both local half-disks lie on different global sides (forward Jordan common frontier). Both endpoints outside bounded side. Contradiction. No winding or homotopy required.
5. First crossing must lie in a long interval (≥δ length), finitely many by disjointness and perimeter length. An interval has a unique adjacent inner component, using the radial collar to join any two local inside points. Map each approach component to a long interval by choosing y and a minimum path. Injection follows, giving finiteness.

If using a square norm instead of Euclidean balls for clearance, adjust constants only; the same inequalities work. This module carries most of the geometric local-connectivity work.

### L3 — closure LC and unique approach

At p, finite closures of components meeting inner square cover a neighborhood in cl D; discard closures not containing p by positive distance. Union of remaining connected closures gives arbitrarily small connected neighborhoods. This proves LC of cl D, not immediately of K.

For each component W accumulating at p, choose recursively smaller squares and a subcomponent accumulating at p by L2 finite pigeonhole. Nested W_n, polygonal paths between x_n and x_(n+1), concatenate along parameter intervals tending to 0; limit at p by shrinking squares. L1 general path-to-arc yields simple endcut within W∪{p}. Existence for every W is needed, not just some endcut.

Uniqueness: two endcuts from distinct W, join their terminal points in D by a simple polygonal path, trim first/last contacts to make loop touching K only at p. E connected and common frontier => one complementary side of this loop entirely in D. Use marked relative Schoenflies to map p to the interior of model square side, detour through that side in arbitrarily small neighborhood, contradiction. Hence unique accumulating component, and after excluding others all D points sufficiently near p lie in that local component (LA). Apply L2-L3 twice: first with original barrier, then with cl D as closed LC barrier for other domain. This also handles unbounded cl V, since L1 is local on bounded portions of closed L.

### L4 — grid parity crossing

Formalize once for a closed model square:
- F compact subset, p left midpoint, q right midpoint, F meets boundary exactly {p,q}, relative complement separated into U,V containing open upper/lower perimeter arcs.
- If p,q different connected components in F, obtain compact disjoint clopen partition (proof in §5.5 by finite intersection of clopen neighborhoods). Use Mathlib compact/quasicomponent API if found; else direct proof.
- odd n×n rectangular grid, cell diameter smaller than distance between partition parts. Mark cells intersecting first part. All interior edges between marked and unmarked cells disjoint F, even degree at interior vertices, boundary degree-one vertices correspond to mark changes. Number of changes upper arc from p to q odd, lower likewise (odd n ensures p,q not vertices). Handshaking per graph component forces one connecting both arcs, impossible.
- Thus connectedComponentIn F p contains q; compact connected subset output.

Only finite Bool colorings, graph degree parity and explicit segments. No planar graph theorem, Hex import, Jordan converse, homology or fixed-point theorem. Can encode grid edges with Fin pairs and derive parity by cyclic differences mod 2 or integer parity; choose a component of finite graph with odd number of upper endpoints and use that total degree parity is even. A Finset relation reachability implementation suffices. This proof is symbolic; no external finite checker or native_decide.

Lift from model square to arbitrary closed Jordan disk by marked Schoenflies chart matching p,q and the two boundary arcs. For exterior case use chart to unit circle (or model square then explicit square-to-disk map), inversion x/||x||² on punctured plane; compact inverted F misses 0, add 0 to V portion because U bounded and K compact. No sphere compactification required. The inversion lemma can be replaced by existing verified punctured-plane homeomorphism API if available.

### L5 — build the boundary circle

Using both LA properties, close enough p,q have small endcuts in U and V and simple joins in their respective common local components. Trim at first/last contacts, union two arcs into small bridge Jordan curve J. Its bounded disk lies in prescribed neighborhood by convex containment. Apply L4 to F=K∩disk to get connected compact subset of K joining p,q there. This proves LC of K by union of such subsets, all sharing p.

For distinct arbitrary p,q take a bridge J_0 using connected U,V. Each of K∩closure of its two sides contains p,q in same component by L4 (inversion for exterior). Both side portions are LC: off p,q inherit from a relatively open neighborhood in K; at p use small simple arcs in K avoiding q, which cannot cross J_0 except at p and thus stay on chosen side; similarly q. Each indicated component is compact LC; L1 extracts a simple arc from p to q in each. Union is a Jordan curve subset K. Cycle certificate gives equality. This proves twoDomain_jordan with no Torhorst/converse-Jordan contract. A proof of Polulyakh's stronger d-set theorem is unnecessary.

## 8. Reusable source check, dependency limits

Actually read at pin 05a43d29cde026618777db3d4e4316204ccca237 (exact blobs in round-02 proof ledger):
- JordanClosed.lean: arc_complement, jordan_curve_theorem, crosscut_theorem with all cell/component labels.
- JordanSchoenflies.lean: jordan_schoenflies_of_homeomorph with curve subtype homeomorphism input.
- GeneralCrosscut.lean: IsCrosscut requires polygonal; IsCutPair, curve unions and closure side data.
- AccessibleJoin.lean: exists_simple_arc_of_polyAccessible, only polygonal accessibility; usable for open polygonal joins, not L1 wild path extraction.
- docs/INVENTORY.md: arc concatenation, graph path and parity, square model and segment subdivision inventory. These are discovery leads; exact signatures must be inspected for actual use.

Mathlib at 905b95818eb32af7874a58b427f50c1711a5e96c:
- Mathlib/Topology/Connected/LocallyConnected.lean, blob b634ba83b6634beacde9818863700fb12a0fd791: LC basis, open connected components, finite components in compact LC. Only LC basis/component facts needed now; finite components of an arbitrary compact LC set no longer need a connecting bridge.
- Mathlib/Topology/Connected/PathConnected.lean, blob b29d16279be30e4acf8b7b769a054d68d97d3990: JoinedIn.somePath, IsPathConnected, IsPathConnected.union, pathComponentIn and homeomorphism path-connectedness.
- Mathlib/Topology/Path.lean, blob a265e1564203ad449a97303bafd7bc4fb06c9fdf: Path.trans, trans_range, Path.symm, Path.map.
- Mathlib/Topology/Connected/Clopen.lean, blob b295ed09d65f34e9f8531e31ce846aa3bee0f66d: IsClopen.connectedComponent_subset and connectedComponent_subset_iInter_isClopen; do not infer the reverse in arbitrary spaces. Compact-space reverse proved in §5.5.
Exact source URLs replace path after https://github.com/leanprover-community/mathlib4/blob/905b95818eb32af7874a58b427f50c1711a5e96c/ . No general arc-extraction, Torhorst or converse-Jordan availability established from these files.

## 9. Implementation schedule by dependency, not elapsed-time estimates

1. Implement Core and direct known-core adapter. Prove NullArea + SmallCores + CycleCertificate, then PolygonCore. This gives the entire polygonal subclass independently.
2. Implement CrosscutCompletion with the existing CC theorem as explicit proven input; integrate after the actual arbitrary-crosscut adapter is available. This gives the two-Jordan-core scope.
3. Implement IntegerBoxArea abstract count lemma and concrete integer boxes. Combine with 1–2 for arbitrary positive scale, without waiting for any LC lemmas.
4. Implement L1, L2, L3, L4 in parallel where dependencies allow (L4 independent of L1–L3). L5 assembles. Check all hypotheses of ClosedBarrier and TwoDomain; derive full old BarrierGood theorem and stronger internal closed-barrier certificate.
5. Connect to the existing Jordan LowerBound as an explicit proof parameter until that theorem is kernel-checked. For full final minimum, reuse existing four-piece upper bound and LC of Jordan frontiers. All statements should be tested on fixed audited coordinates.
6. Dedicated branch/worktree and pinned manifest; typecheck new modules, lake build, #print axioms and transitive dependency audit. No custom axioms, sorry, native_decide, or external checker trust. No changes to current seven-role branches; all integration after agreement. No Lean execution, line count measurement or full dependency audit done in this round.

The remaining *formal* obligations are exactly the new elementary modules and existing Jordan proof/coordinate and curve adapters above. There is no unproved mathematical Torhorst or inverse-Jordan step in the supplied ordinary proof. Independent review should focus first on L1 minimal-parameter quotient, L2 crossing-count minimization and finite approach components, L4 clopen partition and grid parity, and the inversion extension. If implementation finds a simpler verified local topology lemma it may replace a module without changing the external statement. The unrestricted three-piece class remains mathematically unresolved.
