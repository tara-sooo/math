# Wild-boundary Round 10 — horizontal-sided hexagon completely excluded by physical fiber Hall and connectedness

2026-12-16 JST. Continuation of [R9]. Paper proof with executed finite exact-integer interval certificates, under the established Round 01–09 reductions. Original model unchanged: finite compact pieces, exact closed covers, pairwise disjoint ambient interiors, individual plane isometries including reflections, total count N_int of interior connected components. No Jordanity, rectifiability, null boundary area, or finite physical multi-site assumption.

## 0. Result and scope

**HORIZONTAL-HEX-EXCLUDED.** There is no three-interior-component dissection of equal-area regular hexagon and square in the proper nondiscrete relative translation-closure case with a horizontal-sided hexagon (horizontal relative to the reflection axis / one-dimensional connected translation closure).

All eight Round 09 residual unsigned period/angle data are now excluded over ALL continuous parent placements and ALL actual horizontal coefficients:
    (m,k) = (2,1),(3,1),(3,2),(4,1),(5,1),(6,1),(8,1),(10,1).
Together with R9 this closes the 2265-candidate horizontal family of R8. The former countably possible horizontal parameters are not enumerated or assumed to have bounded rational denominators. The method covers the larger real-parameter domain. The previous exact projected LEVEL-FLUX datum at (2,1), c=0,C=1/3 remains feasible for the vertical relaxation; it is excluded here as a physical witness along with every other possible center pair for that geometry.

New tools:
- **SLICE-IMAGE:** use both actual horizontal endpoints of each forced positive-width source/target slice to constrain the translation of its owner. Unlike R9, a whole target slice imposes both inverse-endpoint inclusion constraints in the hexagon, and a whole source slice imposes both image-endpoint inclusion constraints in the square.
- **SHIFT-BOX:** exact closed-sample ownership, difference-body vertex constraints, saturated-slice separation and cyclic rim alternation give outer interval bounds for the three real horizontal shifts for each remaining center box. Their hulls cover all real witnesses, not just the tested endpoints.
- **PHYSICAL-FIBER-HALL:** on a transverse phase BAND retain horizontal locations in every actual vertical orbit slot; represent possible matching edges by interval unions, derive forced edges on both placements, move the forced intervals by the actual shifts with inward interval bounds, and delete competing edges. A positive-width unmatched gap or two distinct forced labels at one slot contradict the actual generic matching. This is stronger than vertical capacity Hall.
- **FIBER-SEPARATOR:** the same propagation detects bands in which a specified core has no interior, while actual forced rectangles for that same core occur below and above. Connectedness of its interior then fails. The excluded horizontal slice need not span the whole host: all possible positions for the particular label have been eliminated at the blocked level.

Executed result: 12616 R9 center boxes -> 11275 after actual slice endpoint inclusion -> 11275 five-coordinate outer boxes (two center parameters and three shift intervals) -> 145203 processed boxes in the final search; 78239 terminal excluded leaves; 0 unresolved, 0 budget-limited. There were 3827 sample/vertex/previous separator exclusions, 44512 unmatched-gap exclusions, 29777 two-label forced collisions, and 123 new connected-interior separator exclusions. Every candidate has zero surviving leaves. See §6 for the complete per-candidate table and exact representative contradiction records. All calculations certifying exclusion use outward integer interval operations; no floating-point feasibility decision or numerical tolerance is used.

This is NOT the unrestricted theorem N_int>=4. In the proper nondiscrete case square–hexagon is still the only possible side-count pair, but vertex-up and generic non-horizontal hexagon orientations remain open. Full-plane dense translation closure remains open. No general denominator/word-length bound, no new Lean kernel verification and no independent referee certification are claimed. The complete result here is the specified horizontal-sided subfamily, conditional on the prior paper reductions and their exact computations.

## 1. Domain and inherited inputs

Use the original regularization and actual group classification [R1–R5]. As in R9, take hexagon as source S, normalize its side length to 1 before rescaling, and measure all coordinates in units of the transverse period d. Define
    m=sqrt(3)/d, H=m/2, B=m/sqrt(3),
    U=sqrt((sqrt(3)/2)m^2-k^2), W=(U+k)/2,
    A0=(U^2+k^2)/2=(sqrt(3)/4)m^2.
Here m,k are positive integers and U>0. Source center has coordinates (0,c); target center (x_T,C). The hexagon has centered vertices
    (B,0),(B/2,H),(-B/2,H),(-B,0),(-B/2,-H),(B/2,-H).
The square side vectors are (U,k),(-k,U). A simultaneous horizontal coordinate reflection and choice of sign of the distinguished side permit U,k>0 without losing a case. R9 normalization of the reversing label leaves the hexagon horizontally symmetric and its vertical origin on the glide axis.

The actual maps in the common absolute coordinates are id, g(x,y)=(x+a',y+1), h(x,y)=(x+b',-y); a'/b' is irrational. Use separate horizontal origins in the two placements and retain absolute y when discussing transverse orbits. Define the three real horizontal shifts
    r_0=-x_T, r_1=a'-x_T, r_2=b'-x_T.
In completely centered coordinates an image of source point (x,y) has target coordinates
    (x+r_i, s_i y+v_i),
    s=(1,1,-1),  v=(c-C,c-C+1,-c-C).
In actual vertical coordinates the y maps are y, y+1, -y. Since each core has nonempty interior, the horizontal support overlap yields |r_i|<=B+W. We allow all three r_i independently as real numbers, relaxing their actual arithmetic relations. All tests of that larger box are necessary for the original witness.

The [R9] final file round-09/results.tar.gz contains separator.csv, with 12616 unresolved center boxes for these eight (m,k) pairs. The center parameters in that file are c_abs=|c| and e=|C|+W-|c|-H, with two signs sh,ss; hence
    c=sh*c_abs, C=ss*(c_abs+H-W+e).
The positive magnitude of C is intersected with [0,H+W] and the overlap bound is checked. For odd m the prior quarter-odd center constraint was already used. Those boxes form an OUTER cover of every remaining center pair; they are not a feasible set. All continuous centers inside each are retained until excluded. The executed R10 starts from exactly that CSV (extracted from R9 archive; original local file and committed archived member were preserved in the preceding round). No sampling or interpolation of horizontal coefficients is imported.

All interval endpoints are integer multiples of 1/Q, Q=2^24. We reuse R9 level_all.cpp and its exact corrected-square-root and directed-division routines. In all new code, radical constants are enclosed outward. For example the bound rt3=floor(Q sqrt(3)) gives rt3/Q<=sqrt(3)<(rt3+1)/Q; U is enclosed by the exact integer-root enclosures of R9 and the fixed-point arithmetic uses signed 128-bit intermediate products. For each fixed (m,k) all denominators U,k,sqrt(3) have positive lower bounds. Input magnitudes are bounded by H+W and B+W with m<=10, and all operations in the three programs use only fixed-point linear/multiplicative bounds, integer-root radicands and bounded finite sums as in R9. Signed 64-bit stored endpoints and signed 128-bit products suffice with a large margin. A floating square-root seed is corrected by exact integer comparisons; it is never used as an evidential numerical approximation.

## 2. SLICE-IMAGE: actual horizontal locations of saturated cuts

### 2.1 Forced slices and interval endpoints

R8 §2.2 and R9 §5.2 established SATURATED-FLUX-SEPARATOR. In particular if a positive capacity is exactly saturated at a phase (including an appropriate one-sided limit), the specified g core contains the entire physical closed slice. For sole-eligible regions the same full-slice conclusion follows immediately from actual closed cover. In the R8 argument an actual compact dissection gives a fractional area allocation supported on the actual closed cores; thus passage to a limit of full slice mass is legitimate even if boundaries have positive area. We do not assume additivity of lengths of closed piece slices.

For a centered source height y in [-H,H], the horizontal hexagon interval is
    S_y=[-b(y),b(y)], b(y)=B-|y|/sqrt(3).
For a centered target height Y the square interval, when nonempty, has endpoints
    L(Y)=max((-A0-kY)/U,(-A0+UY)/k),
    R(Y)=min(( A0-kY)/U,( A0+UY)/k).
These formulas are just the two dot-product inequalities for a square in the (U,k),(-k,U) axes. They hold even when the height is outside support, in the sense that inverted interval endpoints give the empty slice.

If a whole source slice S_y belongs to owner i, both endpoints MUST map into T at height Y=s_i*y+v_i. Consequently
    L(Y)+b(y) <= r_i <= R(Y)-b(y).                  (2.1)
If a whole target slice [L(Y),R(Y)] belongs to i, its inverse lies in the source slice at y=s_i*(Y-v_i), hence
    R(Y)-b(y) <= r_i <= L(Y)+b(y).                  (2.2)
These are actual horizontal shift bounds; the previous height-only separator test did not impose them. They do not require that the source slice image itself fills its target slice, or vice versa.

On an uncertain center box, evaluate the endpoints and right-hand expressions by outward intervals. Intersect the owner's prior interval with the two necessary endpoint-image or endpoint-preimage domains. In particular if a target slice has zero width (a supporting corner), saturation of its zero capacity does NOT force corner ownership. The final code enforces (2.2) only if its computed lower bound on target slice width is strictly positive (h.l>l.h); in uncertain cases it skips this containment constraint. A source full slice is used only on a classified positive source branch or a support-forced interior height. Any actual source limiting horizontal edge has positive width, and the appropriate one-sided source branch is used. An early exploratory version did not include the explicit target positivity guard; the guard is in the final source, and all counts in this record were re-run after adding it. The 11275 result and final leaf totals are unchanged by the guard.

### 2.2 Detection and execution

[round-10/slice_image.cpp](round-10/slice_image.cpp) extends the R9 flux_separator.cpp code, retaining all R9 sample and topology constraints. Sole eligibility cuts are taken at interior heights between endpoints of outer eligibility intervals. If exactly one label can occur there for all parameters, the whole slice belongs to that label. Nontrivial flux saturation cuts are found by the nine integer coefficients of the symbolic width expressions in 1,U,U^2 times 1,c,C, scaled by 8kmU, exactly as R9 §5.2. Unknown branches are never assigned a symbolic width. Prefix or negative-suffix expressions are compared by exact coefficient equality, using the actual total-balance identity. Equality of all coefficients proves equality throughout the box, not approximate equality at one point. At the corresponding absolute height, subtract the correct parent center and apply (2.1) or (2.2), while retaining the previous separator constraint on sample owner masks.

The command
    ./slice_image separator.csv 128 >slice_image.csv 2>slice_image.log
processed all 12616 boxes and returned 11275, still all eight geometries. 1341 center boxes are eliminated by retaining actual slice positions. All interval widths are at most their inherited cutoffs; no unresolved box is silently dropped. This intermediate filtering alone is not claimed to complete any of the eight geometries.

## 3. SHIFT-BOX: exact outer shift intervals with vertex ownership

The source [round-10/shift_boxes.cpp](round-10/shift_boxes.cpp) augments slice_image.cpp by retaining horizontal shift ranges rather than just an existence flag for sample-cover masks.

For each fixed center box, use the 112 actual host points of R9 (31 hexagon and 81 square), and each point's outward necessary closed interval I_(i,j) of possible r_i for label i. On each label's domain, partition at all interval endpoints. Keep singleton endpoints separately, as well as the intervening open cells represented by their closed hulls. In an open cell the outer eligibility mask is constant, and at a singleton evaluate its own mask. Every actual r_i is in at least one such cell, and its actual closed-core sample ownership set is a subset of the corresponding mask.

As in R9, impose mandatory horizontal-edge ownership samples, split masks at incompatible vertex pairs (difference body), and split at known full-slice separators for other labels (delete one of the two strictly separated sample sides). For a mask containing an incompatible pair at least one of the pair is absent from the actual ownership set, so one of the two branches retains it. Any actual owner must contain all its mandatory samples. Every split is a necessary restriction on true ownership, not an assumption that all geometrically eligible points are actually owned.

If a smaller mask is absorbed by an inclusion-larger mask of the same label, merge the shift range hull into the latter. This may overestimate the feasible shifts for the larger mask, but it NEVER loses any actual r_i: the larger mask still contains the actual ownership set. The cyclic-rim constraint uses only samples present in just one of the three outer masks, so for a triple covering all samples any such unique point is actually uniquely owned. Absorbing a subset cannot falsely force an actual owner: each actual owner set is still included in its label mask. Mandatory whole-edge unique-interior points are handled by the R9 proof: at most two exceptional points may also be owned by another label, and any needed finite cyclic order of unique points can be obtained by arbitrarily small relative-edge perturbations preserving that order. The actual entire edge is in its required closed core regardless of endpoints. Opposite square corners are incompatible with every common owner by the diameter inequality. Other forbidden vertex pairs are tested strictly outside the corresponding difference body using outward interval arithmetic. Connected interiors and regular closedness justify the separator and rim alternation constraints, as in R9.

For every triple of surviving masks whose union covers all samples and which does not force forbidden rim alternation, add its three associated shift intervals to the hulls for that center box. If none exists, exclude. Otherwise retain the whole product of the three hulls, ignoring correlations. Every actual parameter set is contained in one such product. This is a conservative outer covering of a five-coordinate domain, not an existence test for a continuous matching. In particular r_i need not equal any sample-interval endpoint, and the construction retains all actual real values between the endpoints.

Execute
    ./shift_boxes slice_image.csv 128 >shift_boxes.csv 2>shift_boxes.log
with 11275 input and 11275 output rows. The output contains m,k,center signs, center-parameter endpoints, and six shift interval endpoints. Verification checks the multiset of first eight CSV columns against the entire slice_image list (no missing or duplicated center boxes). Input counts by geometry: 6904,72,8,2272,28,1401,585,5 in the order of §0. The corresponding symbolic-cut-event counts are diagnostics only. No excluded geometry is inferred from such a count.

## 4. PHYSICAL-FIBER-HALL: horizontal interval propagation on actual transverse slots

### 4.1 Dense generic actual matching, no boundary measure assumption

For any true witness, by R1 the three regular closed cores A_i=closure(int A_i) cover S and their images cover T, with disjoint ambient interiors. Their finitely many boundaries and host boundaries are closed nowhere dense. The relative group is countable, so the complement of all group images of these boundaries is a dense invariant G_delta set D. At every point of D in either host there is a unique interior owner and its image/preimage by its own label is also generic, with unique owner. This gives an actual point matching, not merely an integrated mass allocation.

For a fixed parameter box the algorithm below uses finitely many rational interval endpoints (computed by exact integer arithmetic), with finitely many iterations and phase bands. For any specified actual parameter value, remove also all corresponding physical vertical endpoint lines in both placements, and all their countably many group images, from D. The resulting D' is still dense and invariant. We may interpret interval unions away from their finitely many endpoints throughout a test. This justifies merging adjacent intervals, ignoring zero-length intervals, and taking set differences with exact endpoint conventions up to endpoints. Actual endpoint sets, even if positive-area piece boundaries, are NOT assumed negligible in the matching proof: the generic set is used only through its density in open rectangles, never integrated as though it had full measure.

### 4.2 A nonexceptional phase BAND

Fix a rational phase t in (0,1/2), with (t-1/Q,t+1/Q) also within (0,1/2). Let J be that open phase interval. For every integer n and sign s=+1,-1 define the vertical slot
    y=s*(n+tau), tau in J.
Different slots are disjoint for a given tau; their bands are also disjoint here. Use enough integers n so every possible occupied source or target slot and its permitted destinations are included (the implementation adds a margin of three normalized height units to the maximum enclosing parent halfheight plus center magnitude). The directed moves between slots are exactly
    id: (n,s)->(n,s),
    g : (n,s)->(n+s,s),
    h : (n,s)->(n,-s).
For each label the slot map is injective and has the indicated unique inverse on its range. The horizontal coordinate is shifted by the actual r_i, including for the glide label; there is no horizontal reflection in the canonical form. This graph retains actual horizontal x, unlike LEVEL-FLUX.

For every slot v compute guaranteed inner and outer horizontal intervals P_v^-,P_v^+ of the source, and Q_v^-,Q_v^+ of the target, uniformly for ALL tau in J and all parameters in the box. Use §2.1 evaluated on the absolute height interval minus the relevant center interval. For the hexagon, if the relative height interval is guaranteed within [-H,H], its lower halfwidth bound gives the inner interval; if the interval can intersect [-H,H], the upper halfwidth bound gives the outer. If guaranteed exterior, both are empty. For the square the endpoint enclosures l=[l_-,l_+], r=[r_-,r_+] give inner (l_+,r_-) and outer (l_-,r_+) (discard inverted/zero-length intervals). The open inner rectangles are host interiors, up to excluded host-boundary points. Strict positive widths ensure open regions. No sampling of an actual phase within the band is needed.

### 4.3 Uniform translation of interval unions

If E is a finite union of intervals (l_j,h_j) and r in [r_-,r_+], define
    OUT_r(E) = union_j (l_j+r_-,h_j+r_+),
    IN_r(E)  = union_j (l_j+r_+,h_j+r_-),
omitting nonpositive lengths and identifying interval sets up to their endpoint lines as in §4.1. For every actual r,
    IN_r(E) subset E+r subset OUT_r(E)
away from endpoints. The first uses intersection of translates of EACH interval; taking their union is a safe lower bound even when a larger lower bound of the union could exist. Both operations are exact additions of fixed-point endpoints. Intersections, unions, differences and interval normalization in the code are finite integer comparisons, with all endpoint lines removable from the dense invariant generic set for each actual parameter. Therefore the inclusion statement holds in every propagation step for generic points.

### 4.4 Initialize actual edge possibilities

For each source slot v and its label-i target w=f_i(v), let
    E_(v,i) = P_v^+ intersect OUT_(-r_i)(Q_w^+).
Every actual generic source point matched by i belongs to this OUTER horizontal set. If a slot lies outside the included range, it has no occupied source/target points, and its edge possibilities are empty. Transfer to target:
    E^T_(w,i) = Q_w^+ intersect OUT_(r_i)(E_(v,i)).
This contains every possible actual target point of that label. Because f_i is injective on vertical slots, the unique predecessor per target slot/label is exactly the v used in this formula. There is no union over arbitrary group elements or replacement by independent area capacities.

The algorithm maintains forced sets F^S_(v,i), F^T_(w,i), initially empty. Their invariant: every point of D' at the given slot with x in the set is in that host and MUST be matched by label i. E remains an outer bound of the ACTUAL matching edges. These statements hold simultaneously for every actual candidate in the parameter box if it has a dissection.

### 4.5 Propagate, derive physical Hall contradictions

At any step, first check that the union of possible edges covers the guaranteed inner host intervals on both placements:
    P_v^- subset union_i E_(v,i),
    Q_w^- subset union_i E^T_(w,i).                       (4.1)
Here a positive-width gap proves a contradiction; because tau ranges over an open band, the gap is an open rectangle of host points for every actual parameter, and some points belong to D'. They must have an actual matched edge, contrary to the outer bounds. This can be a singleton Hall violation at step zero, or a stronger unmatched-point contradiction following forced-edge propagation.

Now derive source and target forcing from unique remaining eligibility:
    F^S_(v,i) <- F^S_(v,i) union (P_v^- minus union_(j!=i) E_(v,j)),
    F^T_(w,i) <- F^T_(w,i) union (Q_w^- minus union_(j!=i) E^T_(w,j)).
By (4.1) and the invariant, a generic point in one of these sets must be matched by the unique remaining label. A forced point and its matched image/preimage must have the same owner. For each edge transfer guaranteed sets:
    F^S_(v,i) <- F^S_(v,i) union IN_(-r_i)(F^T_(w,i)),
    F^T_(w,i) <- F^T_(w,i) union IN_( r_i)(F^S_(v,i)).
Each IN operation is valid for every actual shift in its interval. This is where actual horizontal positions of images and inverse images enter the proof, and the source and target owner constraints become coupled.

If two distinct labels have forced sets with a positive-width intersection at a source or target slot, an open rectangle is forced to both labels. A point of D' there has unique interior owner, contradiction. This is the physical forced-collision / Hall obstruction, not a comparison of mere sums of widths. No possible matching can assign two different labels to that point.

Otherwise delete competing possible edges:
    E_(v,i) <- E_(v,i) minus
       [ union_(j!=i) F^S_(v,j)
         union IN_(-r_i)(union_(j!=i) F^T_(w,j)) ].          (4.2)
Both deletions are necessary because matching with label i cannot share either endpoint with a different forced label. Thus the invariant holds inductively, and re-evaluation of E^T and iteration remain sound. The computation may stop when no E changes or after a fixed finite number of updates. Failure to detect a contradiction is NOT a proof of feasibility. The proof needs only the finite number of steps actually executed. A hole after propagation or a forced collision is a finite chain of actual matching necessities leading to contradiction; it does not rely on solving an infinite group orbit.

### 4.6 FIBER-SEPARATOR: genuine connected-interior obstruction

The method also yields new partial-domain separators. For a label i, if at a source slot its outer possible edge union E_(v,i) is empty on the whole phase band (even after deletion), there can be no point of int A_i anywhere in that band's open horizontal slab: otherwise an open subset of int A_i would contain a generic point with that edge. This does NOT require another single core to contain the full host slice. The union of forced regions, their actual inverse images, and geometric ineligibility has blocked every possible position of i at that height.

If F^S_(u,i) has positive length at a slot u, its product with the corresponding open height band is an open rectangle forced to i on D'. Closedness of A_i and density imply that the rectangle belongs to A_i, so is a subset of int A_i. If one forced band is strictly below the blocked band and another strictly above, connectedness of int A_i contradicts the intermediate value property of its y projection. This is a real separator across the allowed domain of the particular core, valid for arbitrary non-Jordan boundaries and arbitrary area of seams. It is stronger than requiring merely that an allowed vertical capacity be positive (cf. R9 §6).

Record positive forced and empty-allowed bands at every tested phase. A single blocked band lying between two forced bands, with strict ordering of the interval endpoints, suffices. The same label is followed between source and target through (4.2). No assumption about connectivity of the horizontal slice of an individual piece is made. The code found 123 terminal interval boxes excluded by this new connected-interior argument.

## 5. Exact executed search over all remaining parameter values

The source [round-10/fiber_hall.cpp](round-10/fiber_hall.cpp) includes shift_boxes.cpp as a library (main guarded by ROUND10_LIBRARY). It adds interval-union operations one/norm/uni/inter/diff, OUT and IN shifts, Fiber::test (the above finite proof), and Cache::prune for preliminary sample-owner constraint propagation.

### 5.1 Cache::prune

For a given inherited center box precompute all source/target sample intervals I_(i,j), all mandatory full-slice domains from §2, all known separator splits and difference-body incompatible pairs. Start with the supplied three shift intervals. Intersect each with the mandatory domain. A sample whose interval misses a label's current shift interval cannot be owned by that label. If no label remains possible, contradiction. If exactly one remains, it must own the sample; constrain that label's shift interval to its necessary interval for the sample. Mandatory whole-edge samples already have their forced owner. If a forced sample would share a forbidden vertex pair with another sample, remove that possibility from the second sample; if both are forced to the same label, contradiction. Likewise, if the label is forced to own a sample strictly below a known blocking cut it cannot own a sample strictly above it, and conversely. Test cyclic rim alternation only at certified unique-owner samples, with the previously justified mandatory edge treatment. Iterating these operations is sound because all removed possibilities are genuinely incompatible with actual ownership in the box. A cutoff in the propagation loop only weakens the test. This also contracts the three shift intervals. It is NOT a choice of actual r_i at a discrete endpoint.

### 5.2 Band selection and subdivision

Use eight fixed exact rational phase centers (2z+1)/32, z=0,...,7, with bands +/-1/Q. Test them in order from the central phase outward (only an efficiency choice). Test up to twelve propagation updates on each band; step zero includes initial geometry. Retain forced/blocked source bands across all tests in the box. Failure of any one necessary condition excludes the box. No claim that these eight bands alone are an exact all-phase criterion is needed: every band test is necessary, and all actual residual parameters are covered by the final exclusion tree.

If the cache and all bands give no contradiction, bisect the widest remaining horizontal shift interval at its integer midpoint (inclusive endpoints in both children). The center intervals need not be further refined. The three shift intervals always enclose any actual parameters that could be in that box. Contraction only removes parameters forbidden by the constraints. Thus induction over the bisection tree proves that any actual witness represented by an initial row is represented by some nonexcluded terminal child. If a box reaches horizontal cutoff <=1/64 or the per-run 300000-processed-box budget while unresolved, output it. Every such event is explicitly counted, and UNPROCESSED boxes after the budget are written too. No unproved box is removed.

Final computation uses
    ./fiber_hall <input.csv> <m> <k> 64 300000 8 12
for the seven geometries other than (2,1), with the entire shift_boxes.csv input (filter by m,k). For (2,1), split the 6904 rows by (sh,ss), and each resulting list into consecutive chunks of at most 500 rows. Counts 1413 for (-1,-1), 4280 for (-1,+1), 1211 for (+1,+1), zero for (+1,-1); the 15 chunk files partition every row exactly once as a multiset. No geometry is sampled by selecting only a subset of its boxes. Each input is processed by the same command. All runs completed with 0 survivors and 0 budget-limited boxes. The final logged runs were executed with the strictly positive target-slice guard of §2.1, and with a diagnostic printing the first actual witness gap/collision/separator of each type (not affecting decisions).

## 6. Completed exclusion certificates and concrete contradictions

### 6.1 Final table

    m,k      initial  processed  cache   hole   collision  separator  unresolved limited
    2,1         6904     134390   3773  38812       28000         62           0       0
    3,1           72       1012     14    297         170         61           0       0
    3,2            8        858     22    323          88          0           0       0
    4,1         2272       6306     18   3388         883          0           0       0
    5,1           28        136      0     40          42          0           0       0
    6,1         1401       1911      0   1367         289          0           0       0
    8,1          585        585      0    280         305          0           0       0
    10,1           5          5      0      5           0          0           0       0
    TOTAL      11275     145203   3827  44512       29777        123           0       0

Each terminal exclusion is counted once, at the first reason encountered by the program. Hence the column counts are not counts of mutually exclusive mathematical obstruction types for individual parameters, and the cache column can include earlier topology restrictions. There are 78239 terminal excluded leaves = (145203+11275)/2. Each individual completed run satisfies the corresponding full binary tree identity 2*excluded_leaves=processed+input, because every nonterminal node creates exactly two children. Every final output CSV is header-only, and every budget-limit count is zero. The executed verification script checks these identities, all per-geometry totals, and the equality of the split input multiset. Together with the inductive correctness of §3–5 this is an exhaustive all-real-parameter exclusion, not a claim derived from a chosen resolution cutoff. The cutoff is never reached without an exclusion in these completed runs.

### 6.2 Explicit example of a connectedness contradiction

For (m,k)=(3,1) the first logged FIBER-SEPARATOR has the following exact parameter box, all values divided by Q=16777216:
    c = [-4194304,-4194304],
    C = [7494599,7625672],
    r0=[2151781,4939105], r1=[4282260,6541418],
    r2=[-17070615,-15523329].
The blocked source band for label 2 (glide) is
    y in (12058623,12058625)/Q.
There is no possible edge of that label anywhere across this band after the actual-horizontal propagation. There is a forced open rectangle of the glide core in a source band whose upper height is -28835839/Q (strictly below), and another in a band whose lower height is 19398655/Q (strictly above). These are exact integer interval endpoints; the band record appears in fiber31.log. Thus the glide core has interior points on both sides of an open slab with no interior of that core. This is a contradiction of connected interior for EVERY actual parameter in the displayed box, even if the seam has arbitrary topology or positive area. This example is one of the 61 new separator leaves for (3,1).

For (2,1), the first separator in input21_1_1_0.log has label 0 blocked at (524287,524289)/Q, with a forced band's upper height -524287/Q and a forced band's lower height 16252927/Q. The respective parameter box is
    c=[350919,467893], C=[12217689,12465736],
    r0=[-6934732,247714],r1=[-4067580,-3830911],
    r2=[9117910,19696562],
again divided by Q. The same connectedness contradiction applies. There are 62 such new leaves for (2,1).

### 6.3 Exact gap examples for all eight geometries

The following table gives the first reported positive-width unmatched gap for a completed run of each geometry. Each horizontal interval and absolute-height band is divided by Q. These are SOURCE-centered horizontal coordinates, and all gap examples happen to be in the source placement. The full parameter box and iteration number are recorded in the corresponding WITNESS line of the archived log; they are not asserted to apply to all parameters of that geometry. The exhaustive terminal tree in §6.1 covers all of them.

    m,k     phase center/Q      y band numerator range        x gap numerator range         step
    2,1          4718592        [-12058625,-12058623]          [-9596296,-9158557]             1
    3,1          3670016        [-29884417,-29884415]          [-18467508,-18434742]           2
    3,2          4718592        [12058623,12058625]            [-19675356,-16684121]           1
    4,1          4718592        [-38273025,-38273023]          [-20875237,-20213415]           0
    5,1          4718592        [-45613057,-45613055]          [2392929,2879783]                0
    6,1          4718592        [-45613057,-45613055]          [-35398245,-32468382]           0
    8,1          4718592        [-62390273,-62390271]          [-45372549,-40916173]           0
    10,1         4718592        [-79167489,-79167487]          [-56584248,-53333564]           0

For a representative forced-collision, (m,k)=(3,2) has source band [-21495809,-21495807]/Q, horizontal interval [7835921,8010842]/Q, with labels 0 and 2 simultaneously forced (fiber32.log, step zero including the initial source/target forcing transfer). The rectangle has strictly positive width and height. An actual generic point there cannot have both owners. Each of the other positive collision counts is certified by the same exact operations. The WITNESS records include actual shift intervals, not merely projected widths or geometric sketches. The reproduced logs and source suffice to check the individual tests and reproduce the entire tree.

## 7. Logical conclusion, limitations, and further research

Round 09 reduces every possible horizontal-sided proper nondiscrete witness to eight (m,k) values and the 12616 center boxes. Sections 2–3 retain every actual witness in a union of 11275 boxes with real horizontal coefficients. Sections 4–5 are sound exclusion rules for every actual connected-core matching in each such box. All terminal boxes of this cover have been excluded (§6). Hence no true witness exists in the horizontal-sided family. No uniform contact length, smooth boundary, finite physical return site, or polygonalization lemma is assumed in this final step. In particular the method rules out arbitrary compact regular cores with positive-area boundaries just as it rules out tame ones.

The prior vertical-relaxation datum is not a counterexample to the result: the stronger test involves actual interval positions, individual motions and point matching. Some trial approaches to physical Hall using rational linear-logic/SMT constraints and numerical polygon exploration were interrupted or returned unknown; they are not used anywhere in the completed proof or counts. The final certified method needs neither an SMT solver nor a numerical geometry library. The explicit positivity guard was added before the final reruns. The full proof is computer-assisted, with exact interval arithmetic and an audited induction over the finite search; Lean formal verification and independent referee certification remain outstanding.

The prior triangle-square proper nondiscrete exclusion of R7 remains in force. The remaining proper nondiscrete square–hexagon cases have no horizontal hexagon edges (the vertex-up symmetric phase and the generic phases). The new PHYSICAL-FIBER-HALL proof itself generalizes to any convex polygon slice endpoints represented by sound interval enclosures; only the initial hull arithmetic and the phase/geometry reduction depend on this horizontal family. A likely next step is to use this physical test as a bulk filter of the remaining compressed families rather than enumerate their hundreds of millions of full geometries. No such other-phase exclusion is claimed here. Full-plane dense relative groups are still unaddressed.

## 8. Reproduction and persistence

Exact research base: [ROUND-09.md at aeef49275ff4846901eee1ba2d16e558520f3fa9](https://github.com/tara-sooo/math/blob/aeef49275ff4846901eee1ba2d16e558520f3fa9/research/regular-polygon-dissection-wild-boundary/ROUND-09.md). Relevant preceding sources on this branch:
- R1 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b: regular closed cores, dense generic group-index matching.
- R2 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526: proper nondiscrete classification.
- R3 4930f4eca545ecfac044546ed38f7e59182600f7: transverse projection and actual nonhorizontal rim pairing.
- R4 4eac6cda6439be8f27b400b91c6bed31843b7ba1: TRANSVERSE-TWO.
- R5 7660410763d7ceb146e5fce88bfbad1e81f67e4b: canonical actual motions, finite vertical geometry.
- R6 a222b4d8c6a8508e14c9d02973d211365a3a9a67: explicit gap and original compressed list.
- R7 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51: triangle proper-case exclusion, point cover.
- R8 68eca8866e6dea2fc70afd487df9fec2c04f933b: exact LEVEL-FLUX, core-supported fractional allocation, positive saturated-slice separator and endpoint arithmetic.
- R9 aeef49275ff4846901eee1ba2d16e558520f3fa9: all-phase interval Hall; original 2265 to 8; original separator.csv in round-09/results.tar.gz; level_all.cpp dependency (blob 7ef6cbaf0f3b3990f235c767a2435aba107eefee), flux_separator.cpp basis.

New files under round-10/:
    slice_image.cpp     335dea00b08dab42ef4be1a60bbbc42147af14eb
    shift_boxes.cpp     9535178ff58186214219cf50a77c62eeda303797
    fiber_hall.cpp      7a817ca8979256a1df9bef43c2f56c6ca1a3e978
    reproduce.py        0dc37ad099e13946066c8287d0b08ea3ce792391
    verification.txt    e0c224ef65cae145fa7e310600240b70b7c103b8
    results.tar.gz      d9e3fbb48b3b68c1dae2a2459b47c7f76a99d951
Archive SHA-256 9bfc0b4be5be5587e339a256b332b6f82d006298f90463afc0d2d116547835e1; 426780 bytes, 64 members. All entries were compared byte-for-byte against the local final outputs after compression. Includes intermediate CSVs, logs, all 15 (2,1) chunk inputs, all final empty output CSVs, and verification.txt. No exploratory or interrupted outputs included. The text artifact blobs have been read back exactly.

Reproduction: from the new directory use Python 3 and GCC with C++17 and __int128:
    python3 reproduce.py
It reads ../round-09/results.tar.gz, extracts the exact R9 separator.csv, compiles the three sources with -I../round-09 to reuse level_all.cpp, runs both center/shift preprocessing stages, splits the (2,1) rows, executes all eight tests and verifies the complete totals. All constituent commands were actually executed in this round and then re-run in their final logged versions. The combined wrapper's --verify-only mode was executed on all final outputs, producing verification.txt; a separate clean-checkout run of the whole wrapper has not been done. To verify the archived results without running the tests again:
    mkdir archived
    tar -xzf results.tar.gz -C archived
    python3 reproduce.py --verify-only archived
The binary archive is stored as actual bytes, not a prose summary; remote committed-content byte comparison is performed at completion. Only ROUND-10.md and the six associated artifacts are added, preserving all prior files, other branches, and ChatGPT-Context (not updated without explicit request).
