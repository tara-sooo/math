# Dense wild-boundary Round 03 — measured exterior returns, line-flux growth, vertex charges, and countable one-sided replacement

2026-12-15 JST. Paper proofs. Continue the independent full-plane-dense relative-group lane. The unrestricted theorem and complete exclusion of the exactly-two-wild case remain OPEN. No Lean execution or independent referee certification.

## 0. Results and scope

Use the exact finite compact-cover model and the reductions of [R1–R3, D1–D2]: if distinct equal-area regular polygon hosts S,T have a witness with total interior-component count <=3, it reduces to exactly three hole-free regular closed cores A_i=cl U_i with nonempty connected interiors, three distinct individual plane isometries, and at least two non-Jordan cores. Reflections, nonlocally connected boundaries and positive boundary area are allowed. The relative group G has full-plane translation closure in the target lane. The new transport lemmas in this round often apply without that closure assumption.

This round has two independent advances.

**Exterior return theory, without Jordan topology:**

* MEASURED-RETURN: construct an invariant measurable law of actual two-probe allocations by finite Følner averaging on framed point space, with the physical measure as its exact marginal. For each positive probe width, almost every nonzero exterior charge has a finite actual label-path return to an opposite charge. This uses finite-measure wandering-path exclusion, not a finite physical boundary graph or null piece boundaries.
* BALANCED-RAY-LIMIT: take the width to zero with normalized rim-strip measures and record both ends and both finite/infinite path words. The limit is a coupling of positive and negative rim charge measures. Its finite-word part consists of actual finite germ returns; its escaping part pairs actual one-sided infinite germ rays of opposite charge in distribution. In particular their total signed masses cancel, also separately within a chosen compact linear-part coset. The endpoint marginal on each rim side is the usual normal flux density |n dot nu| ds dQ. The construction retains fixed-base germ realizability almost everywhere by weak-* conditional-cylinder limits, not just moving endpoint coordinates. This is a MEASURED cancellation, not a pointwise return or an actual line-orbit-wise cancellation theorem.
* LINE-FLUX-GROWTH: repeat the stationary germ construction on any ACTUAL countable orbit of oriented affine lines, with counting measure on the lines times arclength. The signed rim imbalance is exactly L_S c_S-L_T c_T, with signed integer edge counts c_P. Finite paths cancel in this orbit; any residual is the signed difference of the two infinite-ray masses in this SAME orbit. Disjoint ray layers force linear growth of total boundary-slice capacity. Sublinear growth suffices for complete almost-everywhere finite return on that orbit. In the finite-order-pair case the same lower bound, up to the explicit factor 2q+1, is forced on the THIRD core's boundary slices alone. No finite boundary length is assumed in the theorem.
* LINE-SCALE: when all oriented-line imbalances vanish, irrationality of the two regular side lengths forces each parent's signed edge counts to vanish separately in every orbit. Over any real field containing the orthogonal matrices and parent normals/area coefficients, both side lengths then belong to the field-linear span of the actual group offset coordinates. In particular for all-direct finite rotation group, with rational-angle parent orientations relative to the normalized offset vector, complete line balance excludes all side-count pairs except the two possible cyclotomic exceptions (3,6),(4,12). For an exactly-two-wild witness with finite-length third boundary, all line balances follow from LINE-FLUX-GROWTH. If the all-direct finite linear group has odd order and either parent has odd side count, that finite-length-third case is entirely excluded, without any alignment hypothesis. These are conditional geometric/algebraic exclusions, not an unconditional side-count bound.
* VERTEX-TRANSPORT: four directional probes with weights +1,+1,-1,-1 (two antipodal pairs) make every straight rim-side charge vanish pointwise. The residual divergence is supported ONLY at the actual parent vertex frames. For a base orbit with finite stabilizer, any net vertex charge forces linear growth of actual contact-edge capacity. Sublinear growth restores an exact vertex-angle congruence (with the explicit stabilizer factor). If a finite-order pair is available, contract its finite two-label frame cycles; the capacity growth is then forced on third-label edges. This is an independent route to angle information, not an application of CORE's Jordan exterior-return surface.

**Countable connectivity and exactly-two-wild reduction:**

* CYCLIC-FREE-EQUALITY: the free region is independently determined by the source constraints and by the target constraints. It is the common open complement of finitely many cyclic images of the third disk within the convex intersection of the cyclic parent polygons. Every regular free-rim arc has coincident source and target constraint carriers.
* COUNTABLE-ONE-SIDED: contract same-color forced-face connectivity into forced blocks. For every finite cyclic orbit of free faces, suppose AT LEAST ONE of the two colors has only finitely many adjacent forced blocks in that orbit. There may be infinitely many free faces, infinitely many forced faces, infinitely many forced blocks globally, and infinitely many adjacent blocks of the OTHER color in a given orbit. Under this strictly weaker condition than finite overlay, construct exact connected-interior replacement with unchanged third Jordan disk and unchanged motions. In each free face the replacement seams have a finite-arc carrier. FACEWISE-RECOVERY and CORE-J3 exclude the distinct regular hosts. Consequently any surviving exactly-two-wild witness must have an orbit of free faces with infinitely many distinct adjacent forced blocks of BOTH colors.
* BLOCK-NULL and LOCALIZED-RECOVERY: these forced blocks form a null family in diameter, and their distinct-block attachment ports can accumulate only in the totally disconnected exceptional locus E of the finite Jordan overlay. The finite-arc-per-face requirement can be weakened further to countably many compact arc carriers locally finite off E. The still-missing step is to compress the simultaneous two-color connections in the double-infinite-incidence regime into such localized carriers. Neither small block diameter nor small port windows alone proves small connecting paths.

The general infinite three-label ray problem on a particular actual orbit is not resolved: the Haar/strip limit and the singular line-orbit measures must not be identified. In particular global signed flux cancellation alone does not give CORE's pointwise angle ledger or a finite exact side pairing. The exactly-two-wild countable replacement is conditional on the block-incidence hypothesis or an appropriate localized network construction; that hypothesis has not been deduced from arbitrary Jordan C. No genuine noncongruent-host counterexample or complete dense-group exclusion is claimed.

Parallel branch update: [R5] further restricts the proper nondiscrete regime (two parent pairs, positive transverse-period gap, finite vertical geometry and actual-move Hall/contact tests; both R4 examples excluded for their specified motions). That regime remains outside this lane. No other branch is changed here.

## 1. Stationary laws of genuine local allocations

### 1.1 Generic labels and the configuration space

Normalize the first motion to id. Write f_i(x)=Q_i x+t_i (i=1,2,3), G=<f_i> countable. Let D be the dense G-invariant generic set obtained by removing all inverse G-images of all source/target core and host boundaries, as in R1 §2. Boundaries are closed nowhere dense, including those of positive area. At a generic point the unique source label is i if the point is in U_i, and 0 if outside S. The target label is determined by the source labels at the three inverse images. These are exact equalities on D.

Use the compact metrizable configuration space

    Sigma={0,1,2,3}^(G x {+,-}).

A pair of generic probes z^+,z^- gives omega in Sigma with omega^sign(g) equal to the source label at g z^sign. Each finite cylinder condition is a finite set of open conditions on the two probes (label 0 means outside the closed host on D). In particular if such a condition is realized by generic probes, it is realized by probes in a fixed countable dense subset of D, arbitrarily nearby. At any g the corresponding target label is i exactly when omega^sign(f_i^-1 g)=i. There is at most one such i. These finite compatibility constraints hold in every limit of generic configurations.

A base space X below is a standard sigma-finite measure space of physical positions x with transported unit direction n and possibly more frame data. The group acts on it by x -> kx, n -> Q_k n and by the corresponding transformation of the extra data; its measure mu is invariant. We use:
(a) X=R^2 x K Q0, K the compact closure of the orthogonal parts of G, with Lebesgue measure times normalized Haar on the indicated coset, n=Q e for a fixed unit vector e. One may equally use all of O(2) with its normalized Haar.
(b) X=the countable disjoint union of the points of each oriented line in one ACTUAL G-orbit of oriented affine lines, with arclength on each copy. An oriented line here is (ell,n), n a chosen unit normal; x belongs to ell. Distinct oriented lines are counted once, even when infinitely many words give the same line. Both normal signs, if present, are separate copies. The group maps (ell,n,x) to (k ell,Q_k n,kx).

In both cases mu is sigma-finite, L1(mu) separable, and the action preserves mu. No assumption that physical point action is free is needed.

Define the re-root action of k on X x Sigma by

    k.(xdata,omega)=(k.xdata,omega_k),
    omega_k^sign(g)=omega^sign(g k).

This is a genuine left action of G (actual maps, not formal words). It transports a generic configuration to the configuration of the two probes k z^+,k z^-.

### 1.2 An invariant kernel with actual fixed-base support

We need a slightly stronger form of the averaging used for ACTUAL-SUPPORT-MASS in D2. The outcome will preserve all joint finite-cylinder label information, not just individual fractional weights.

Let eps_j>0 be either fixed eps>0, or a sequence tending to zero. Choose eta_j>0 tending to zero, and in the latter case eta_j<=eps_j^2. For each base state xdata choose measurably two generic probes within eta_j of x+eps_j n and x-eps_j n. For example choose the first point in a fixed enumerated countable dense subset of D in each of the two balls. This gives a measurable point-mass kernel on Sigma. Let lambda_j^0 be its measure with marginal mu.

Let F_j be finite nonempty left Følner sets for the generators (and inverses) of G, with symmetric-difference ratios tending to zero. Such sets exist by the elementary abelian-normal-subgroup extension proof in X1 §3.1/R1/DG: translations are abelian and the linear quotient is virtually abelian. Put

    lambda_j = (1/|F_j|) sum_(k in F_j) k_* lambda_j^0.

The marginal is still exactly mu. At every base state its conditional law is a finite average of ACTUAL generic probe configurations within eta_j of x+eps_j n and x-eps_j n: this follows by applying k to the sampled probes of k^-1.xdata and using isometry. It is essential that the average is on the whole symbolic configuration, not on each label independently.

For each of the countably many cylinder sets B in Sigma let p_j^B be its conditional density over X, 0<=p_j^B<=1. Take a common weak-* subsequence in L-infinity(mu) for all these densities (separability of L1 gives sequential compactness of the bounded weak-* sets; use diagonal selection). The limiting densities obey positivity, finite additivity for disjoint cylinder partitions, and total mass 1, simultaneously almost everywhere, by countably many such identities. They define a probability kernel on Sigma: consistent finite-dimensional distributions on a countable finite-alphabet product extend to a probability measure, and measurability follows from cylinders and the monotone class theorem. Denote the resulting sigma-finite measure by lambda, with marginal mu.

The kernel law is G-invariant. For a cylinder B and a test phi in L1(mu), the change in its integrated value under a generator l is bounded in absolute value by

    ||phi||_1 |l F_j symmetric_difference F_j|/|F_j|,

since the individual translates have the same marginal mu. Re-root transforms a cylinder into another cylinder and pulls the base test back by a measure-preserving map, so weak-* convergence passes the equality to the limit. Cylinder tests on finite-measure base sets determine the measure, yielding invariance under each generator and hence all G.

Here is the fixed-base realizability check, needed when passing to infinitesimal germs. For a cylinder B let E_j(B) be the set of base states where SOME pair of generic probes within eta_j of the two specified positions realizes B. It is measurable by the countable dense subset observation in §1.1. We have p_j^B=0 outside E_j(B). On the set where E_j(B) occurs only finitely often, p_j^B tends pointwise to zero, and bounded convergence on finite-measure test sets shows that its weak-* limit is zero there. Taking all cylinders, lambda-almost every (xdata,omega) has the following property: each finite restriction of omega can be realized at this FIXED base state for arbitrarily large j. Choose increasing j realizing the first N coordinates as N grows. This gives a diagonal pair of actual generic probes converging to the two prescribed points for fixed eps, or

    z_j^sign=x +/- eps_j n + O(eps_j^2)

for eps_j->0. The full labels converge to omega. Thus the latter law is supported on genuine fixed-base CONTACT-TRANSPORT germs (with opposite directions), not only on a moving-base closure of their graphs. For the fixed-eps law one can equivalently require realization to arbitrary accuracy about the two fixed finite-offset probe locations. All statements hold off a single null set after including all countably many group words.

At base states for which the finite-offset probe points, and all their images, avoid HOST frontiers, their parent membership is deterministic, even if the probes lie on piece boundaries. At infinitesimal bases where both transported directions avoid the sides of the polygon tangent cone, the limiting host membership is the corresponding directional membership. These assertions follow from the fixed-base support property. In case (b) below it suffices to have the simple normal-direction membership at base points of collinear host sides, which holds at arclength-almost every point of each line state; the remaining countable transformed vertex and transverse-intersection exceptions are null. In all cases the source/target configuration matching identities remain exact.

### 1.3 Degree-two transport on the kernel space

Use tagged copies (S, X x Sigma), (T, X x Sigma), with measure lambda on each. For a source state let

    d_i = 1_(omega^+(id)=i) - 1_(omega^-(id)=i).

For d_i nonzero draw the label-i edge from the source state to the target state obtained by the action f_i; orient it source->target if d_i=+1 and target->source if d_i=-1. At a target state its incident label-i value is computed from omega^sign(f_i^-1) by the re-root formula. Each probe has at most one owner in either placement. Hence every vertex has degree zero, one, or two, and at degree two exactly one edge enters and one leaves. At a source vertex divergence (outdegree minus indegree) is the source host membership difference; at target it is minus the target membership difference.

The successor along an outgoing edge is a measurable partial bijection preserving measure on each of its label domains, since the re-root action is invariant. It is injective globally: there is at most one incoming edge at its image. The inverse predecessor has the same property. Parallel edges, if a stabilizer identifies states, are counted as distinct label incidences; this does not change the successor/predecessor assertions. An oriented component starting at a degree-one positive endpoint cannot enter a cycle. Its finite iterates are distinct tagged states. Moreover any such path lifts, by its actual sequence of label maps and inverses, to the corresponding graph on actual group frames of the base probe configuration; repetitions of actual frames would force repetitions of the re-rooted state. This is a measured form of D2 CONTACT-TRANSPORT, with the same local integer charges.

At infinitesimal width, an active edge is a genuine boundary contact in both placements: a nonzero difference of the two labels gives a sequence approaching the physical base point with one probe in the label interior and one not in it. If the base point were in its interior or outside the closed core, the two labels would agree eventually. At fixed width eps the physical base point of an active edge is within eps of that core frontier: the two probe limiting locations are at distance eps on opposite sides of the midpoint and one lies in the closed core while the other is in the closure of its complement of interior. If either location is itself boundary this gives the assertion; otherwise the connecting segment crosses the frontier. Thus all active states for eps<=1 have x in a fixed bounded neighborhood of the hosts. No piece-boundary measure assumption enters this argument.

## 2. MEASURED-RETURN and BALANCED-RAY-LIMIT

### 2.1 Finite-width exterior return

Use X=R^2 x O(2) with normalized Haar, or a compact K Q0 as in §1.1. For each fixed eps>0 construct the invariant law of §1.2 with eta_j->0 at that width. Lebesgue measure of the finite-offset probe locations on any host frontier is zero; by countability the parent membership differences are deterministic at almost every base frame. They are

    J_P^eps(x,Q)=1_int(P)(x+eps n)-1_int(P)(x-eps n),
    n=Qe.

Use divergence +J_S^eps on the source and -J_T^eps on the target. Positive endpoints have divergence +1, negative endpoints -1. These are measurable sets of finite measure, with base marginals given by the corresponding deterministic charges.

Let E_inf^+ be the positive endpoints whose outgoing path is infinite. Its successor iterates at every nonnegative time have the same measure, are measurable, and are pairwise disjoint. Indeed any meeting of two layers would, by uniqueness of predecessors, identify the same starting endpoint at two distinct depths or give an incoming edge at a positive endpoint. All layers lie in a fixed bounded spatial window, with compact frame factor of finite Haar measure and probability configuration fibers. The total available measure is finite. Hence lambda(E_inf^+)=0. The same argument backwards gives zero mass for negative endpoints with infinite backward paths.

Therefore first return gives a measurable measure-preserving bijection of positive to negative endpoints up to null sets. Partition by the finite path label words to see measure preservation directly (each part is a restriction of a single composition of the invariant label actions). The endpoint coupling includes the full two-probe allocation at both ends. This is an actual finite-width transport theorem, even with positive boundary area and even when no pair has finite relative order. It makes no claim of finite return for every individual fixed base or for the eps=0 limit.

### 2.2 Rim strip normalization

Now let eps_j->0 (e.g. eps_j=1/j). For each width use the preceding law and finite-path coupling. Divide the coupled measures by 2 eps_j. We describe the exact limiting marginals and retain the label path information.

For a parent side e let L_e be its length, nu_e its outward unit normal, and p_e(s) its unit-speed parametrization, 0<=s<=L_e. Away from O(eps) neighborhoods of the finitely many parent vertices, a nonzero J_P^eps lies in a unique side strip. Write its midpoint as

    x=p_e(s)+eps t nu_e,       -1<=t<=1.

There it has nonzero charge iff |t|<|n dot nu_e|, and its sign is -sgn(n dot nu_e). For the tagged divergence multiply by sigma_P=+1 for S and -1 for T. These formulas are exact away from the corners: choose a uniform multiple of eps determined by the finitely many polygon angles so the two probes meet no other supporting-line constraint near the given side. The excluded corner neighborhoods have total area O(eps^2), independently of Q. After normalization they have measure O(eps). Since the finite-width pairing preserves endpoint measures, discarding pairs with either endpoint in these neighborhoods also removes only O(eps) normalized mass at each end.

Keep each endpoint's side parameters y=(P,e,s,Q,t) and its full configuration omega. The parameter space Y is the finite disjoint union of the compact products [0,L_e] x O(2) x [-1,1] (or replace O(2) by K Q0). Its reference measure is ds dQ dt/2. The normalized positive and negative marginal densities on Y converge in total variation to the restrictions

    |t|<|n dot nu_e|,
    +/- sigma_P (-sgn(n dot nu_e))=+1,                 (2.1)

respectively. This is just the change of variables dx=eps ds dt in the side strips, with the O(eps) corner removal. On every finite-width endpoint cylinder in Sigma the corresponding density over Y is between 0 and 1; after removal of pairs at either end this remains true. Integrating t gives the familiar limiting normal-flux density

    |n dot nu_e| ds dQ

on the appropriately signed side frames. With all of O(2) and normalized Haar the positive and negative total masses each equal (perimeter(S)+perimeter(T))/pi. This equality also follows from sum_e L_e nu_e=0 for each polygon, for each fixed n. The result here is the coupling by limits of actual paths, not merely this elementary equality of the two total masses.

### 2.3 Joint compactness of the two ends and path words

Encode a finite path by its word of labels, followed by a terminal symbol repeated forever. Also record the word in reverse order from the negative endpoint. The compact code space consists of sequences over a finite alphabet whose terminal symbol, once encountered, persists. Tags determine the order of using f_i or f_i^-1. Record the endpoint data in the compact product

    (Y x Sigma x WordSpace)_+ x (Y x Sigma x WordSpace)_-.

The normalized finite measures there have bounded mass. Pass to a weakly convergent subsequence, giving a finite coupling Pi. The two base marginals are exactly (2.1), since the total-variation estimate just proved determines them and continuous tests suffice on the compact parameter spaces.

Two further checks are necessary; without them the limit would only be a formal coupling of rim points.

FIXED-BASE GERM CHECK. At a side parameter y, the finite-width configurations are supported on limits of actual generic probe pairs at locations

    p_e(s)+eps_j(t nu_e+n),
    p_e(s)+eps_j(t nu_e-n).

In particular every finite cylinder of such a configuration is realizable by generic probes within eps_j^2 of those locations, by §1.2 at the fixed width. For each endpoint cylinder take the common weak-* subsequence of its densities over the FIXED reference space Y. These limits give exactly the endpoint configuration marginals of Pi (weak convergence tested by continuous base functions times cylinders, which determine the measure). On the set where the indicated cylinder is realizable for only finitely many j, the densities are eventually zero, so its limiting density is zero by bounded convergence. As in §1.2, diagonal selection over increasing finite cylinders proves that Pi-almost every endpoint configuration is realized by actual generic probes at its fixed rim point p_e(s), with the two direction vectors t nu_e+n and t nu_e-n and errors O(eps_j^2). The vectors are nonzero by (2.1). They need not have equal norms; the D2 CONTACT-TRANSPORT proof uses only the two directional parent limits and extends verbatim to nonzero direction vectors. With all O(2) the two vectors avoid all countably many transformed side tangencies for almost every (Q,t): for a fixed transformed normal, for almost every Q the equation in t is either never satisfied or has a single solution. For a finite K coset one can choose Q0 with n nonorthogonal to all those normals in its finitely many frames, by excluding countably many directions; the same conclusion follows. In particular the root signs are exactly (2.1), also directly by strict inequalities there. The existence of the generic probe diagonal is not inferred just from weak convergence of the moving spatial endpoints.

PATH CHECK. Every finite prefix of a recorded word obeys the actual label-successor condition of §1.3, which depends only on finitely many coordinates of the endpoint configuration and the tags. These cylinder conditions are closed and pass to Pi. The actual frame maps along a finite prefix are fixed compositions of the f_i and inverses. If a prefix returned to the same tagged actual frame, it would already repeat a state in the finite-width path, impossible for a path from a degree-one endpoint. This exclusion, too, is a finite-word condition. Thus the limiting path has no such repetition.

The forward and reversed words either both terminate at the same finite length, or are both infinite. Indeed the event of a specified finite length is a cylinder condition; at every finite width both lengths are equal. In the finite-length part, the endpoint configurations have the corresponding exact re-root relation, a closed condition coordinate by coordinate, and the limiting physical rim points and Q frames are related by that actual word. For almost every finite-word pair their side supporting lines are mapped onto one another: a nonaligned map has at most one possible preimage point on the first side, which has zero arclength marginal; there are only countably many words and finitely many sides. In an aligned pair the finite-width side projections and normal offsets transform compatibly (the two parallel normal-strip representations of x and its word image give this directly), so the limiting probe directions also transport. Even without this last alignment observation, the positive endpoint's fixed-base configuration already gives a genuine finite directed germ path ending at an opposite exterior charge. In the infinite-length part, the two prefix checks give genuine one-sided infinite fixed-base contact paths from the two opposite-sign rim germs. There is no claim that their infinite paths are in the same actual point orbit.

Consequently Pi decomposes into a finite-return measure and an escaping-ray measure. Each has equal total positive and negative marginal mass. The escaping-ray part is a signed cancellation in distribution of actual infinite CONTACT-TRANSPORT rays, using the normal-flux weighting (2.1). For the compact coset version the pairing and limiting configurations remain in the same specified linear coset. More generally any continuous invariant of the base frames under G is preserved along the coupling: it is exactly preserved at finite width, hence in the limit. With full translation closure such continuous invariants need not distinguish actual spatial orbits.

This proves BALANCED-RAY-LIMIT. It is deliberately weaker than pointwise cancellation on an actual countable orbit. The Haar measure on the plane/frame space gives no positive marginal mass to a specified affine line orbit. One cannot disintegrate the above conclusion at such a singular orbit and simply assert its signed charge is zero. The next section treats that orbit by a different invariant base measure.

## 3. LINE-FLUX-GROWTH — actual affine-line orbit and capacity

### 3.1 Exact signed residual on a line orbit

Fix one oriented affine line (ell,n), n a unit normal. Let O be its orbit under ACTUAL group maps, transporting n with the orthogonal part. Use X case (b) of §1.1 with counting measure on O times arclength, and the stationary infinitesimal kernel of §1.2, eps_j->0. At arclength-almost every base point on each line state and all its G-images, the parent membership difference between x+eps n and x-eps n is zero unless x is in the relative interior of a parent side collinear with that line. At such a side e it is

    -sgn(n dot nu_e) = -n dot nu_e.

Here n=+nu_e or -nu_e. Transverse intersections and vertices give only finitely many exceptional points per line per parent; their countable pullbacks have zero base measure. Thus the nonzero rim endpoint charges have finite total measure on this sigma-finite line space.

Write

    c_P(O)=sum_(e side of P, (ell_e,n) in O, n=+/-nu_e)
                        (-n dot nu_e) in Z,

where each oriented side-line occurrence is counted exactly once, and L_P is the regular polygon side length. More generally replace L_P c_P by the sum of the individual signed side lengths for an arbitrary polygon. The signed total divergence of the two tagged endpoint sets is

    Delta(O)=M_+-M_-=L_S c_S(O)-L_T c_T(O).                 (3.1)

The degree-two measured transport of §1.3 is now on this ACTUAL line orbit. Its finite paths pair positive and negative endpoint masses exactly, by the same finite-word argument as §2.1; we no longer assert the ambient measure is finite. Let m_+,m_- be the measures of positive endpoints with infinite successors and negative endpoints with infinite predecessors. Both finite and infinite endpoint classes are measurable. The exact residual equation is

    m_+ - m_- = Delta(O).                                (3.2)

It holds for any stationary germ law constructed as above; the individual nonnegative numbers may depend on the law, their difference does not. Equation (3.2) is a same-orbit conservation law, stronger than a global flux equality. It identifies what an infinite-ray cancellation proof must accomplish.

### 3.2 Disjoint layers and linear capacity growth

Let O_0 be the finite set of oriented line states in O carrying original parent sides of either host. If none, there are no endpoint charges and the claims are trivial. Let O_N be all line states obtainable from O_0 by words of length <=N in the individual motions and inverses. It is finite for each N; duplicates are removed as actual line states.

Put K_S=union_i frontier A_i and K_T=union_i frontier(f_i A_i). Define the boundary-slice capacity

    B_N = sum_(P=S,T) sum_((ell',n') in O_N)
                      H^1(K_P intersect ell').

Each term is ordinary one-dimensional Lebesgue length on the line, even if the set is a fat Cantor intersection; no rectifiability of the full boundary is assumed. The sum is finite at each N because finitely many lines meet bounded compact sets. This is not the number of abstract group words.

The first N+1 vertex layers of all positive infinite rays and the first N+1 backward layers of all negative infinite rays are pairwise disjoint as measured subsets of the tagged base-configuration space. The injectivity/predecessor argument is that of §2.1. A positive and negative ray cannot intersect, because a finite path from the positive endpoint to the negative endpoint would then exist. Each layer has measure m_+ or m_- and is supported on actual physical boundary contacts, with line state in O_N. The marginal measure on the base is counting times arclength, so the measure available for these subsets is at most B_N. Consequently

    B_N >= (N+1)(m_+ + m_-)
        >= (N+1)|Delta(O)|.                             (3.3)

In particular B_N=o(N) implies m_+=m_-=0, i.e. almost-everywhere finite germ return in this stationary law, and Delta(O)=0. If Delta(O)=0 but B_N is not sublinear, infinite rays can still occur; (3.2) says their signed masses cancel in the orbit. If Delta(O)!=0, at least |Delta(O)| of the endpoint mass in the indicated sign consists of infinite rays, and boundary capacity must grow at least linearly. This is a necessary obstruction for the actual realization, not just an inequality on the abstract dense group.

In the all-three-wild regime with no finite-order pair, almost every rim base point in this construction avoids the countable G-orbits of the exceptional rotation centers. Thus by D2 TWO-LABEL-ESCAPE, these genuine infinite rays use all three labels infinitely often. No inference of dense physical positions is made.

### 3.3 Third-core growth when a pair has finite order

Suppose the motions of A,B,C are normalized to id,g,h, with g of finite order q>=2. In any directed path from an endpoint, consecutive labels differ. A run using only A and B must alternate. After 2q such edges the actual tagged frame returns to itself, since the two-step relative map is g or g^-1. Such a repetition is impossible along a path from a degree-one endpoint. In particular every block of 2q+1 successive edges of an infinite ray contains an edge of label C.

Define the smaller capacity B_N(C) using only frontier C in S and frontier(hC) in T, with the same oriented line sets O_N. For each ray, among its first N edges at least floor(N/(2q+1)) have label C. For each such edge mark the vertex at which the traversal starts, using outgoing direction for positive rays and backward traversal for negative rays. These marked vertex subsets at distinct depths and on different rays are disjoint, because the full ray layers are disjoint. Each is supported on the corresponding actual C boundary and on O_N. Integrating the count inequality gives

    B_N(C) >= floor(N/(2q+1))(m_+ + m_-)
           >= floor(N/(2q+1)) |Delta(O)|.                 (3.4)

Thus it suffices that B_N(C)=o(N), with no restriction on the two other boundary lengths, to eliminate all infinite-ray mass on this orbit and force exact signed line balance. This applies directly to the exactly-two-wild setting, where the finite pair is supplied by R2 and C is Jordan. It does NOT follow merely from C being Jordan: a Jordan curve can have infinite length or positive area.

A useful immediate corollary: if H^1(frontier C)<infinity, then B_N(C) <=4 H^1(frontier C) for every N. Distinct unoriented lines intersect in at most one point, a null set for H^1; on each placement the countable union of distinct line intersections has total length at most the full C boundary length. Each unoriented line may occur at most twice with the two normals, and the two placements are isometric. Hence in this finite-length-third case every actual oriented line orbit has exact signed rim balance and almost-everywhere finite return in its stationary law. The first two boundaries may still be arbitrary wild and have positive area.

The finite-length restriction is not silently replaced by finite Suslinianity: a finite union of Jordan curves is finitely Suslinian but need not have finite sum of its intersections with a countable line family. Likewise a countable line orbit can be dense even though its measure here is not the planar Haar measure. These distinctions are essential.

### 3.4 LINE-SCALE: algebraic consequences of exact line balance

Assume now distinct equal-area regular parents. If Delta(O)=0 in every oriented line orbit, CORE §6's irrationality of L_S/L_T gives

    c_S(O)=c_T(O)=0 for every O.                          (3.5)

One need not have finite interval subdivision, or a continuous return on a whole side, to derive the following geometric consequence.

Choose a real field K containing the entries of all orthogonal parts, the Cartesian components of all parent unit normals, and 2U_m,2U_n, where U_j=(j/4)cot(pi/j) is the unit-side regular polygon area. Let V be the K-linear span of the coordinates of all translation offsets of the actual group maps in these chosen Cartesian coordinates. This is generated over K by the finitely many normalized generator offset coordinates, since the linear matrices have entries in K and inverse/compose offsets use only those operations. For an arbitrary K-linear map phi:R->R annihilating V, and an oriented line state with unit normal n in K^2, write H(ell,n)=n dot x for its signed support coordinate on the line. Under k its new support is H+(Q_k n) dot t_k, hence phi(H) is constant on its oriented line orbit.

Multiply c_P(O)=0 by this common phi(H) for each of the finitely many orbits of parent-side states and sum. Each physical parent side occurs with both normal signs over all orbits, and both contributions equal -phi(nu_e dot x_e). Thus

    0 = -2 sum_(e side of P) phi(nu_e dot x_e)
      = -2 phi(2 area(P)/L_P)
      = -4 U_j phi(L_P).

The middle equality is the elementary polygon divergence formula about the chosen origin. This uses no continuity of phi and no projection or arclength integration of a wild core. Since U_j is nonzero and belongs to K, phi(L_P)=0 for every such functional. Linear algebra (extend a basis of V if needed) implies

    L_S,L_T in V.                                      (3.6)

This is an exact field-span constraint from the signed line invariants.

For example suppose all motions are direct and the linear rotation group has finite order Q. In the full-density case R3 DENSE-MOTION says Q is noncrystallographic, and there is a nonidentity rotation generator. Put its center at the origin and rotate coordinates so the nonzero offset t of the other generator lies on the positive real axis. All word offsets belong to t Z[zeta_Q] as complex numbers. Over a real field K containing their rotation entries and parent normal entries/area coefficients, V=t K is one-dimensional. Thus (3.6) forces L_S/L_T in K. If both parent orientations relative to this t axis are rational multiples of pi, take K a finite real cyclotomic field containing all of these entries. By CORE §6 (the negative-conjugate part as used in R2 §2), distinct side-count pairs other than the possible exceptions (3,6),(4,12) have side ratio outside every finite real cyclotomic field. They are excluded under the full signed-line-balance hypothesis. The two exceptions are not discarded by this argument. With exactly two wild cores and a finite-length Jordan third boundary, the needed balance follows from §3.3. With arbitrary C the same arithmetic failure forces at least one oriented line orbit with nonzero Delta, and hence the linear capacity lower bounds (3.3)–(3.4).

For the mixed finite-rotation normal form g(z)=alpha z,h(z)=conjugate(z)+a+ib of R3, V is contained in a K+b K in axes along the reflection direction. The analogous span restriction holds. If a,b are K-proportional and the parent directions are in an admissible finite real cyclotomic K, it again forces L_S/L_T in K and excludes the nonexceptional pairs. This is not a claim that full density implies K-proportional offsets or rationally aligned parents.

One particularly clean exclusion requires no rational-angle alignment of the parents: suppose the all-direct finite linear group has ODD order Q, and a regular parent has ODD side count j. For any two of that parent's outward normals nu_e,nu_e', the map sending nu_e to -nu_e' would have rotation multiplier -zeta_j^k, of even order because j is odd. It cannot belong to the odd-order linear group. Therefore the oriented-line orbit of any one outward-oriented side has no oppositely signed side occurrence of that parent; c_P(O) is nonzero. By (3.1) and irrational side ratio, Delta(O) is nonzero. Under the finite-order-pair hypothesis this forces linear growth of B_N(C). In particular, in the exactly-two-wild case with H^1(frontier C)<infinity, ANY such odd-side parent is impossible in this odd-order linear-group regime. Both hosts would have to have even side counts. The same argument works whenever actual same-parent opposite-normal side-line correspondences are impossible, even if the reason is affine-line position rather than rotation order.

No unconditional bound on the full-density side counts follows yet; these deductions either use exact line balance or turn its failure into a concrete boundary-capacity obligation.

## 4. VERTEX-TRANSPORT — removing straight-side charge with antipodal probes

The preceding signed flux is one-dimensional. For a vertex-angle invariant we use a different local combination of probes that eliminates every straight-side contribution pointwise.

### 4.1 Four generic probes and finite vertex divergence

Fix an actual base point z and suppose its stabilizer G_z has finite cardinality kappa. The physical orbit X_z=Gz may be dense; only the stabilizer is assumed finite. Choose unit vectors v,w avoiding the countably many transformed parent-side tangencies. Use four generic probes near z+eps v,z-eps v,z+eps w,z-eps w, with errors O(eps^2), eps->0. As in D2, diagonal selection makes every individual owner indicator converge at every actual frame g. Define the label charge at source frame g by

    d_i(g)= a_i^v(g)+a_i^-v(g)-a_i^w(g)-a_i^-w(g).

This is an integer between -2 and 2. Give the label edge from source g to target f_i g the signed flow d_i(g), positive forward and negative backward. Any nonzero flow is on a genuine actual boundary contact: interior or exterior points of that closed core would give four equal indicators. At every source vertex the divergence is the host's analogous four-probe difference; at a target vertex it is minus that host difference. This follows by summing the four exact generic owner equations before taking the limits.

At a host interior point each antipodal pair has occupancy 2, outside the host it has 0, and in the relative interior of a straight side it has 1. Therefore its four-probe difference is exactly zero at all such points. At a vertex the convex polygon tangent cone has opening alpha<pi, and each antipodal pair has occupancy 0 or 1. Define

    J_P(v)=sum_(g: gz a vertex of P)
           [1_(cone at gz)(Q_g v)+1_(cone at gz)(-Q_g v)].

The sum is finite because each orbit point is represented by exactly kappa actual g and there are finitely many host vertices. All cone boundaries are avoided by the direction choice. The entire signed vertex charge is

    D(v,w) = [J_S(v)-J_T(v)] - [J_S(w)-J_T(w)].             (4.1)

This is a true vertex-supported integer divergence, not an angular assignment to an arbitrary owner boundary. Interior transport may have capacity two or branching after combining the four probes, unlike the two-probe graph; no degree-two assertion is made for the combined flow. If desired each signed edge of capacity 2 can be treated as two unit strands and incoming/outgoing strands paired at balanced vertices, but the cut proof below needs no chosen strand pairing.

### 4.2 Exact cut obstruction and angle congruence

On the bipartite graph of all possible label edges between actual frames (source g and target f_i g), take graph-distance balls W_N about the finite set of all tagged host vertex frames in this base orbit. If none, the claim is vacuous. The graph is locally finite (three labels) and connected after normalization to id; each ball is finite. Give each possible edge capacity 2 if it is a physical boundary contact in the indicated core in both placements, and 0 otherwise. This capacity is independent of the probe directions/subsequence. Let V_N be the sum of these capacities on edges with both ends in W_N.

The sum of divergences over W_j is D(v,w), for every j>=0. Cancellation of internal edges shows the sum of capacities across that cut is at least |D(v,w)|. The cuts between W_j and its complement for successive j use disjoint edge sets (any edge changes graph distance by at most one). For j=0,...,N-1 the crossing edges have both endpoints in W_N. Consequently

    V_N >= N |D(v,w)|.                                   (4.2)

If V_N=o(N), every such D(v,w) is zero. Thus J_S(v)-J_T(v) is a constant integer for all generic v. Average over the unit circle. For a cone of opening alpha, an antipodal pair has expected occupancy alpha/pi, since each direction is uniform and the cone measure is alpha. At a regular j-gon vertex alpha=pi(1-2/j). If r and s are the numbers of actual vertices of S,T in X_z, the constant integer is

    kappa [r(1-2/m)-s(1-2/n)].

Hence

    2 kappa (r/m-s/n) in Z.                               (4.3)

This is a new conditional orbit-angle congruence requiring neither Jordan seams nor a finite side pairing. If (4.3) fails, there must be generic v,w for which D(v,w) is a nonzero integer, and (4.2) then gives V_N>=N. In particular failure of the angle congruence forces infinitely many actual boundary contacts in this orbit, with quantitative growth. This does not prove (4.3) unconditionally; the sublinear-capacity hypothesis is exactly the remaining escape-flux issue. Infinite stabilizers are not covered by this integer averaging argument (infinite repetitions of a vertex frame cannot be counted as a finite divergence).

### 4.3 Finite cyclic pair contraction

When A,B have normalized motions id,g with order q<infinity, the graph of ALL their possible frame edges has connected components of size 2q: at a source frame successive two-step moves are g powers; the target copies are included. Contract each such component, retaining C edges between the contracted nodes (loops cancel in a cut). The contracted graph is locally finite and connected. Sum the four-probe divergences over each node; its internal A/B edges cancel exactly. The total contracted divergence is still D(v,w), supported on finitely many nodes. Repeating the cut argument with balls about these nodes now uses ONLY the C-edge capacities. If this C-contact capacity is sublinear, the same angle congruence (4.3) follows. If it fails, the C-edge capacity in the contracted N-ball is at least N. In particular finitely many actual C-contact frames in a base orbit suffice for the angle congruence. This is complementary to (3.4): line growth concerns a one-dimensional measured family, while the vertex cut concerns a single actual frame orbit.

We do not infer finite C contact counts from C being Jordan. A Jordan curve can meet a countable dense orbit at infinitely many points. Neither (4.2) nor (4.3) alone closes the unrestricted full-density case.

## 5. Cyclic geometry and a countable connectivity theorem

Now prioritize exactly two non-Jordan cores. R2 WILD-LOCUS gives the finite-order pair id,g of the two bad labels A,B. The third C is Jordan. H=<g> is finite, with q>=2. Retain D1's binary recurrence and D2's finite Jordan overlay

    R=int S minus C,      W=int T minus hC,
    L_S=union_(k=0)^(q-1) g^k(frontier S union frontier C),
    L_T=union_(k=0)^(q-1) g^k(frontier T union frontier(hC)),
    L=L_S union L_T.

D2 proved that the bounded complementary faces of L form a null family, that L is finitely Suslinian, and that its exceptional subset E (no local single-arc chart of L) is compact totally disconnected. Use those exact results, not hereditary LC of arbitrary disconnected closed subsets.

### 5.1 CYCLIC-FREE-EQUALITY

On the dense invariant good set D the cyclic sum identity is

    sum_(k=0)^(q-1) r(g^k x) = sum_(k=0)^(q-1) w(g^k x),
    r=1_int(S)-1_UC, w=1_int(T)-1_int(hC).

Both r,w are binary there. All r values equal 1 on a cyclic orbit iff all w values equal 1 there. It follows that

    F_S=intersection_(k=0)^(q-1) g^k R,
    F_T=intersection_(k=0)^(q-1) g^k W

agree on D. Each is regular open: the open interior of a regular closed host and the complement of a regular closed core are regular open, and finite intersections of regular open sets are regular open (int cl of the intersection is contained in the intersection of the int closures). Regular open sets agreeing on a dense set are equal. Hence the free region of D1 is exactly

    F=F_S=F_T
     = int(intersection_k g^k S) minus union_k g^k C
     = int(intersection_k g^k T) minus union_k g^k hC.     (5.1)

In particular frontier F is contained in L_S intersect L_T. At a point of frontier F outside E, the local single arc of L must belong to at least one source constraint curve and at least one target constraint curve, coinciding in a small arc neighborhood; the finite union and local chart give this directly. This is an exact source/target carrier coincidence, not a claim of finite intersection count.

Each component of F is a complementary face of L; the other faces are forced, with their original labels constant by D1. At a regular point of L there are exactly two local sides in distinct complementary faces, because at least one Jordan curve of L passes through the point and separates those sides. At most one side can belong to F: crossing that curve changes one of the defining inside-host/outside-third-core requirements, and F satisfies all of them. Thus two different free faces do not have a regular-arc adjacency, a fact used below.

### 5.2 The genuine component graph and forced blocks

For i=A or B let M_i be a graph with:
* one vertex for every forced face carrying label i;
* one vertex for every connected component of U_i intersect D_j, for each free face D_j.

Use actual regular-arc adjacencies: at a point of L minus E, two local half-neighborhoods in the incident faces lie in the indicated vertex regions, and the full small chart neighborhood lies in U_i. This gives an edge between the two corresponding vertices. We do not infer adjacency from touching at an exceptional point, a shared endpoint, or a boundary continuum. Free-free adjacency between different free faces is impossible by §5.1. A free vertex may have infinitely many adjacent forced faces. The graph is countable, since open planar components are countable.

Here is a connectivity proof that handles E. A compact totally disconnected planar set does not obstruct paths in an open connected domain. In the present compact setting an elementary detour proof suffices: given a compact path in the open domain between endpoints outside E, choose a small mesh compared with its clearance to the complement and the endpoints' distance from E. Partition E into finitely many clopen compact sets of diameter less than the mesh (compact totally disconnected sets have this property, by component=quasicomponent and finite subcovers). Their mutual distances are positive. Around each choose a finite polygonal neighborhood inside a slightly larger small-diameter ball, disjoint from the other clopen parts' neighborhoods, with boundary avoiding E; use finite small-grid-square covers and a slight boundary regularization. Its finitely many components can be enclosed by their polygonal outer boundary disks; filling holes keeps the diameter bounded by the original containing ball up to a fixed harmless mesh factor. Outer boundary disks of distinct components are disjoint or nested because their boundaries are disjoint; keep outermost ones. These finitely many small disks cover E, have boundaries avoiding E, and miss the endpoints by the mesh choice. A disk meeting the original path is wholly inside the open domain, by its small diameter and path clearance. Detour a path segment from first entry to last exit along that disk's outer boundary. Since retained disks are disjoint, finitely many such detours give a path inside the domain missing E. The construction is only used for points of open interiors, not for inaccessible arbitrary boundary points.

Apply this to U_i. Between any two of its points off L take a path avoiding E. Cover its compact image by finitely many small neighborhoods in U_i, either off L or regular split charts of L. A finite chain of these neighborhoods along the path, with intermediate points off L, can be traversed using paths in the off-L neighborhoods and at most one crossing of the single arc in each split chart (use the chart coordinates and smaller rectangles). All crossings are actual adjacencies of the type above. Thus M_i is connected.

A forced block of color i is a connected component of the induced graph on its forced vertices. Its physical realization W_B is the union of its forced open faces together with the small open crossing neighborhoods for their same-block regular adjacencies, chosen within U_i and meeting only their two local faces. This is open, connected, bounded, and realizations of distinct blocks are disjoint (an open overlap meets a face off L and identifies the blocks). Connectivity inside a forced block can be retained in any replacement leaving those forced labels unchanged, since the two sides of each crossing neighborhood then have the same label and their dense union is in the corresponding closed core, giving the whole neighborhood to its interior.

Contract forced blocks in M_i. A free vertex has only forced-block neighbors. If the graph contains forced blocks, every free vertex has at least one such neighbor, by connectedness. If there are no forced blocks, M_i is a single free vertex: no free-free adjacencies exist, and the graph is connected. In that case U_i lies in one free face (if an open point of U_i lay on L, it would meet a forced face, using density of regular/off-L points and the defining constraints). In particular the sole free vertex is H-invariant as a set of source points, by D1's free-interior invariance. The latter special case may be handled with one seed.

For a cyclic H-orbit O of free faces let

    I_i(O)= {forced blocks of color i incident to at least
             one free vertex in a face of O}.

The free vertices and their containing faces are H-equivariant, but forced blocks and their attachment edges need NOT be. This is why the incidence condition below is imposed on the whole finite face orbit and why we do not saturate forced edges without checking them.

### 5.3 BLOCK-NULL and concentration of infinite port families

Distinct forced blocks form a null family in diameter of their physical open realizations W_B. Suppose infinitely many distinct blocks had diameter >=epsilon. In each choose a compact connected subset of diameter >=epsilon/2 using a path in its connected open realization. Take a Hausdorff-convergent subsequence in the bounded host. Its limit M is a nondegenerate continuum. It is contained in L: a point off L has a small ball in a single face, which meets at most one forced block. By D2's local single-arc lemma, M contains a point with a local split chart of L. The chart meets just two complementary faces, hence at most two forced blocks, because any open block realization meeting the chart has an off-L point there. Infinitely many approximating continua cannot meet it, contradiction.

Likewise any accumulation of attachment ports chosen from pairwise distinct forced blocks lies in E. A port is a regular-arc point witnessing an adjacency from a block to a free component. At a limit point outside E, a small split chart has two fixed neighboring faces and hence only finitely many block identities for all ports there, a contradiction. This applies across all free faces, not just one face orbit.

The result does not imply that paths connecting those small forced blocks to a global color component have small diameter. That missing geometric control is the hard part of the remaining countable problem.

### 5.4 COUNTABLE-ONE-SIDED theorem

Assume the following incidence condition:

    For every H-orbit O of free faces,
    at least one of I_A(O), I_B(O) is finite.             (C)

We prove an exact connected-interior replacement with C unchanged and the original motions, with a finite compact Jordan-arc/circle carrier for its seams within each free face. The number of free faces and forced blocks globally may be countably infinite. The other color can have infinitely many incident blocks in any given orbit.

Choose for each orbit one color with finite incident-block set, call it the small-network color of that orbit; the other is the retained-interior color. The choice is made for the whole orbit, not independently for each face. This terminology is about graph incidence, not physical area or diameter. In an orbit where both incident sets are finite either choice works.

STEP 1: compress all connections needed for the small-network colors. Fix a color i and consider its connected graph with forced blocks contracted. In orbits where i is retained-interior, keep ALL its free vertices and actual incident edges. In orbits where i is small-network, I_i(O) is finite. For each pair of distinct blocks in I_i(O) that are both adjacent to some one free vertex in that orbit, choose one such free vertex and one actual attachment edge to each of these two blocks. Also choose one actual attachment per incident block (where present) to a free vertex of the orbit. These finitely many choices per orbit cover every connection between blocks formerly achievable by one free vertex there. If a free component contains color i but there are no forced blocks of that color at all, use the sole free vertex as a seed. If a small-network orbit has no points of original U_i, choose none.

Take H-saturation of the chosen free vertices, a finite set per orbit. If forced blocks of that color exist, for every added free vertex choose one of its actual edges to some forced block, which exists by §5.2. Retain these attachments too. Do NOT assume that the images of the original chosen forced attachments are forced edges of the same color. There are still finitely many selected free components and attachments per orbit.

The resulting reduced graph, including all forced blocks and all retained-interior free vertices, is connected. Indeed any finite original path between forced blocks can have each traversal through a discarded small-network free vertex replaced by one of the chosen two-block connections (or omitted if it returns to the same block). All forced blocks therefore remain connected. Every retained free vertex attaches to some forced block, as does every selected or orbit-added vertex. The case of no forced blocks has one free vertex and is handled by its seed. This is a graph connectivity assertion even for infinitely many blocks; it relies only on finite paths between individual vertices, not on a nonexistent finite spanning subgraph of the whole graph.

STEP 2: finite invariant networks in each small-network face. In each selected small-network component v of U_i intersect D_j choose a seed patch with compact closure in v. At each chosen actual attachment edge choose a small open crossing disk in the regular split chart of L, contained in U_i, avoiding E and all unrelated local faces. Its free-side portion is an open topological half-disk in D_j with compact Jordan-disk closure in cl D_j, reaching the selected port on L. Preserve the full crossing in the original position as a connectivity requirement to its forced face. Include all H-images of JUST the free-side patches and seeds, not of their forced-side requirements. Free-interior invariance makes these images belong to the corresponding selected original free components. There are finitely many prescribed patches in each component and finitely many per orbit.

In each selected component connect the finitely many patches by finite polygonal paths and open polygonal tubes contained in that open component (join one interior point of each patch to a base point; take tubes with compact closure inside the component). The union is a connected open network. Add all H-images in the corresponding components. The networks in a target component remain connected because all image networks contain the invariant prescribed anchor patches of that component. They stay within the original small-network color interior and within the free face. In each free face denote the union of these finitely many open networks by N. Its relative boundary in the face is contained in finitely many compact Jordan arcs/circles in the closure of the face (boundaries of the finitely many half-disk patches and polygonal tubes and their images). No finite straightness or finite intersection hypothesis on these arcs is necessary. The family N over the orbit is invariant. If the original small-network interior occurs in that orbit, at least one seed has been chosen and saturated, so N is nonempty in every face of the orbit. If it never occurs, N is empty.

STEP 3: fill the unassigned components, preserving the other color's entire old free interior. Assign N to the small-network color i. If N is empty, assign the whole face to the other color j; this is legitimate by the last seed observation. Otherwise take every connected open component V of D_j minus cl_(D_j) N (the closure is relative to the free face). Give V color j if it meets the original U_j, and color i if it does not. Points in the relative interior of cl N not in N can be left for regular closure. The original U_j intersect D_j is disjoint from cl_(D_j) N, since N lies in U_i and its closure is in the original closed A_i disjoint from U_j. Thus the entire retained-interior color's original free interior survives this filling. Each additional open component assigned color j meets such an old component, by definition.

Each open component V assigned color i attaches to the existing N inside the new color interior. Here is a precise local connection argument even for a complicated free face. The closure of an open network is regular closed relative to the face; its frontier in the face is carried by the finite arcs/circles just described. The exceptional non-single-arc set of this finite family (including isolated arc endpoints) is compact totally disconnected by the local-arc lemma of D2 §1.1 and the argument of §1.2. Choose a path in the connected open face from V to N avoiding that exceptional set, using the detour argument of §5.2. A finite local-chart chain gives a first crossing from V into the relative interior of cl N at a regular arc. At a regular arc point of the frontier of cl N, one side is in int_(D_j) cl N and one outside: both inside would make the point interior, and both outside would contradict regular closedness and density of N. The outside side belongs to V at the first such crossing; transitions along irrelevant patch boundaries can simply be ignored. Both this outside side and the inside side are assigned color i (the latter by closure of N). Their dense union in the local chart gives an entire small neighborhood in the new color-i interior. The open component of int cl N thereby reached meets N by density, so V joins an original selected network. This argument does not require the complement of the finite networks to have finitely many components, nor that each network boundary be polygonal in physical coordinates.

The filling is invariant under H on each free face orbit: N is invariant as a family, the relative complement components transport bijectively, and meeting the old retained color is H-invariant on F. Outside F keep the forced assignment. All free-seam frontiers inside a given face are contained in frontier N there, hence in its finite arc carrier. In particular countably many filled complement components cause no new seam away from that carrier.

STEP 4: take regular closures and verify both connectivities. Let V_i be the union of the assigned open forced faces and assigned open sets inside free faces of color i. Take A'=cl V_A, B'=cl V_B; retain C. These are compact regular closed. The selected graph from Step 1 is realized in their interiors:
* every forced block remains connected through its old regular-arc adjacencies, because forced labels on both sides are unchanged;
* every selected small-network attachment has its free-side patch and forced-side face of the same color in the original crossing chart, yielding a full interior neighborhood by density and closedness;
* every retained-interior free vertex retains its complete old open component and all its chosen or unchosen actual forced attachments, by Step 3;
* the selected networks are connected and their added components attach as just proved.

Consequently the realized graph provides a nonempty connected subset of each new interior meeting all assigned forced faces, all networks, and all retained free components. Every added open component meets or joins that subset by Step 3. Thus all points of V_i lie in one connected component of int(cl V_i). Any other open component would meet the dense V_i, impossible. Both interiors are nonempty and connected. The case of no forced blocks uses the original sole free component or its seeded network; the same argument attaches all added components to it. No original interior component count has increased.

STEP 5: exact covers and Jordan recovery. The union of L and the finite seam carriers from each bounded free face is compact finitely Suslinian by D2 §3.1 (the free faces are a null family). It is nowhere dense: it is a countable union of Jordan arcs/circles and L and is closed. Away from it all new interior assignments are exact. On forced faces the original unique binary solution is unchanged; on free faces either color is allowed and the new assignment is H-invariant. The cyclic equation of D1 therefore gives BOTH parent indicator equalities on a dense subset of the plane, after also avoiding the finite needed H-transforms of the carriers (or choose all carriers H-invariant). An open overlap or interior protrusion in either placement would contain a generic point contradicting these equalities; regular closedness excludes closed protrusions, and density plus closedness proves the exact closed covers. In particular we have not merely solved the source connectivity problem or a relaxed area allocation.

FACEWISE-RECOVERY applies: the new two frontiers lie in the compact finitely Suslinian carrier. For distinct equal-area regular hosts R1 WILD-HOLES gives the hole-free two-domain model for the new cores. Their common frontiers are connected compacta (D2 §3.2) and hence LC by the finite Suslinian boundary-bumping argument; DG/R2 two-domain recovery makes the cores Jordan. C was already Jordan. CORE-J3 excludes the resulting exact three-core dissection. This proves the theorem under (C).

The finite overlay result of D2 is a special case. This new proof also covers genuinely countable overlays with infinitely many forced blocks in one color in some face orbit, provided the other color has finite incidence there, and permits the selected color to change from orbit to orbit. It does not assert that (C) holds for arbitrary C. In particular a putative remaining exactly-two-wild witness must have some H-orbit O for which BOTH I_A(O) and I_B(O) are infinite. Since an orbit has only finitely many faces, each infinity is witnessed in at least one face, not necessarily the same face. By §5.3 these are null families of distinct blocks with ports accumulating only at E. This is the precise new countable obstruction.

### 5.5 LOCALIZED-RECOVERY: weaken finite-arc-per-face still further

There is another sufficient topological criterion that may accommodate the double-infinite-incidence case. Let E be the compact totally disconnected exceptional set of L. Let {K_j} be a countable family of compact Jordan arcs/circles (isolated points harmless), contained in the common bounded host window, locally finite on the complement of E. Assume all accumulation points of sequences from distinct family members lie in E (the stated local finiteness in the ambient bounded window gives this; include E in the carrier). Then

    K=L union union_j K_j

is compact and finitely Suslinian. Compactness follows from the accumulation condition. If disjoint continua in K had diameters bounded below, take a nondegenerate Hausdorff limit M. Since E is totally disconnected, M has a point outside E. In a small ball away from E meeting M and not containing all of it, boundary bumping gives a nondegenerate subcontinuum. In a sufficiently small neighborhood there are only finitely many members K_j, in addition to the finite L family. Apply the local-arc lemma to this subcontinuum and those finitely many curves, shrinking inside the neighborhood. At the resulting point a small split-chart disk meets K on its perimeter in only two points. The same boundary-bumping contradiction as D2 §1.2 excludes the disjoint large continua. This proves the claim.

It follows that FACEWISE-RECOVERY can be replaced by this more flexible carrier condition: countably many seam arcs even within one large free face are allowed, if their family accumulates only at the zero-dimensional E. The connectivity/filling proof of §5.4 can also use locally finite collections of small-network patches off E, provided the selected paths and patches genuinely connect all required vertices and preserve H-invariance. Inside any one free face every compact path is away from E and meets only finitely many carrier arcs, so the local attachment argument still works. The final compact carrier and LC recovery then follow from this paragraph. This is a sufficient criterion, not a proof that arbitrary countably many required connections have such a localization.

A plausible next target is to use BLOCK-NULL plus the common source/target free-boundary constraint (5.1) to compress double-infinite block attachments into shrinking neighborhoods of E, with only finitely many macroscopic connections per compact set away from E. The original paths can instead make infinitely many long excursions through a large free face; small port diameter does not bound their excursion length, and no such compression lemma is assumed. The two-color planarity of the real component graph, rather than merely abstract connectedness of a countable graph, will likely be needed.

## 6. Status, regression checks, and next obligations

1. The measured exterior-return theorem is now complete at fixed width, with an opposite-charge paired germ limit and actual-line residual/growth equations. This is a new Jordan-independent *measured* exterior-return theory. The pointwise finite exterior-return theorem needed to use all of CORE's finite Jordan graph/angle machinery is not established. In particular global Haar cancellation and arclength on an actual countable line orbit are singularly different tests. Equation (3.2) explicitly retains any nonzero same-orbit residual.
2. In a general all-three-wild no-finite-pair witness, a nonzero line imbalance forces positive-length mass of genuine infinite three-label rays and linear boundary-slice capacity; failure of the finite-stabilizer vertex congruence forces linear actual point-orbit capacity. Need a topological/geometric upper bound on this capacity, a proof of same-orbit signed cancellation not requiring capacity finiteness, or a different contradiction from the noncongruent regular rims. Neither global density nor amenability alone provides such a bound. The finite-stabilizer condition in §4 is explicit; infinite stabilizers need a separate argument.
3. Exactly two wild: the finite-order-pair third-label capacity bounds, line-scale condition, odd-order/odd-parent finite-length-third exclusion, and countable one-sided replacement are proved. Arbitrary Jordan C can still have infinite boundary length and the double-infinite block-incidence pattern. No unconditional finite n bound or complete exactly-two-wild exclusion has been established.
4. R3 DENSE-WILD-EXAMPLE and D2 INFINITE-OVERLAY-EXAMPLE remain valid regression cases. They use congruent parents, so the irrational length-ratio and CORE-J3 contradictions are not applicable. The measured return theorem allows finite local cycles and possible balanced infinite rays; nothing deduces local density from global density. The countable theorem does not infer finite overlay even for these examples. No counterexample with distinct regular parents has been constructed.
5. Positive boundary area is allowed throughout. The only zero-area sets used for the measured strips are HOST polygon boundaries and their countably many isometric transforms. Line intersections may have positive arclength with empty relative interior; they were counted, not discarded. The stationary configuration averaging is based on Baire generic probes and preserves their joint label constraints, not on assuming that the dense generic set has full Lebesgue measure.
6. Paper proof dependency boundaries: §1 uses R1's generic set, X1/DG's amenability of the actual plane isometry group, standard weak-* compactness and countable probability-kernel extension. §2 uses only §1, polygon geometry and measure compactness. §3 uses §1 on a different invariant base measure, D2's actual path restrictions and CORE's irrational/cyclotomic scale only for §3.4. §4 uses R1 generic probes and finite graph cuts on actual frames, not the CORE Jordan graph. §5 uses D1 cyclic algebra and D2 overlay topology/facewise recovery; R1 WILD-HOLES and CORE-J3 are applied only AFTER the replacement. No new external specialist theorem beyond standard elementary planar arc charts and the stated basic measure/topology tools is imported.
7. No independent referee audit, Lean execution, novelty-in-literature claim, or exhaustive parameter search was performed. The remaining proof gaps are the general same-orbit escape cancellation (or capacity bound) and double-infinite connectivity localization, not missing formalization of an already complete theorem.

## Source and persistence ledger

* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), §§1–5, cyclic binary recurrence, free-interior invariance, prior finite arrangement replacement.
* [D2] [Dense ROUND-02.md, c9383877bee6818808c2f5c2bdf9967a6163822d](https://github.com/tara-sooo/math/blob/c9383877bee6818808c2f5c2bdf9967a6163822d/research/regular-polygon-dissection-wild-dense/ROUND-02.md), blob ca81ca4d5015271e99c1fdd661018a987ac85988, §§1–5, finite Suslinian/null overlay and zero-dimensional exceptional set, facewise recovery, exact infinite-overlay regression example, two-probe contact graph and pair-run restriction, actual-support mass. This was the exact dense branch head at the start of Round 03.
* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), §§1–6, generic Baire owner identities, regularization, hole and motion exclusions.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), §§2,4, cyclotomic scale application, WILD-LOCUS and finite-order pair, boundary bumping and no-Jordan-curve certificate.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), §§5–7, actual bad-locus graph, group classification and congruent dense regression example.
* [R4] [Wild-boundary ROUND-04.md, 4eac6cda6439be8f27b400b91c6bed31843b7ba1](https://github.com/tara-sooo/math/blob/4eac6cda6439be8f27b400b91c6bed31843b7ba1/research/regular-polygon-dissection-wild-boundary/ROUND-04.md), proper closure two-pair reduction and parent-level examples.
* [R5] [Wild-boundary ROUND-05.md, 7660410763d7ceb146e5fce88bfbad1e81f67e4b](https://github.com/tara-sooo/math/blob/7660410763d7ceb146e5fce88bfbad1e81f67e4b/research/regular-polygon-dissection-wild-boundary/ROUND-05.md), blob 13dc45e4f3db21cadb982fc22e27e358f5de76a9. Parallel latest head checked; its proper-regime TRANSVERSE-GAP, FINITE-VERTICAL, TORUS-CHAIN-HALL, CONTACT-PATH and R4-EXAMPLES-EXCLUDED do not by themselves extend to full-plane density.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), §6 irrational side ratio, cyclotomic separation and exceptions, §§8–9 Jordan/FILL lower bound. Head unchanged when checked.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), two-domain recovery and averaging. Head unchanged when checked.
* [X1] [Breakthrough ROUND-01.md, b3d9265ae2b6d92f660348950c5caf67cb36e84f](https://github.com/tara-sooo/math/blob/b3d9265ae2b6d92f660348950c5caf67cb36e84f/research/regular-polygon-dissection-breakthrough/ROUND-01.md), §§2–3 finite generic orbit Hall and elementary Følner extension. §1 of this round is a whole-configuration stationary lift, not just the existing FRACTIONAL-EXACT scalar relaxation.

Research base c9383877bee6818808c2f5c2bdf9967a6163822d. Continue research/regular-polygon-dissection-wild-dense; add only ROUND-03.md. No other research/formalization branch or ChatGPT-Context change intended. All statements above are paper proofs with the explicitly stated hypotheses and limitations.
