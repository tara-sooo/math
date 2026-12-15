# Dense wild-boundary Round 05 — actual vertex owners, cyclic vacancy germs, and angular escape budgets

2026-12-15 JST. Ordinary paper proofs. Continue the independent full-plane-dense lane. The unrestricted theorem and the general exactly-two-wild exclusion remain OPEN. No Lean verification or independent referee certification.

## 0. Scope and results

Retain [R1–R3, D1–D4]: a hypothetical exact compact-cover dissection of distinct equal-area regular polygons S,T with total interior-component count <=3 reduces to three distinct motions and three regular closed, hole-free cores with nonempty connected interiors. Reflections, arbitrary non-LC boundaries and positive boundary area are allowed. At least two cores are non-Jordan. In the exactly-two-wild case normalize the bad pair to id,g, H=<g> finite, and the Jordan third core C to motion h. Use the actual cyclic binary equations and the common free region F, not arbitrary prescribed two-color topology. The principal regime has full-plane translation closure, but several lemmas below do not require density.

New results:

* **TIP-VACANCY / SIMPLE-VACANCY-GERM:** a uniquely third-owned parent vertex is a permanently vacant A/B slot throughout a local neighborhood, not merely a point of possible C contact. At a free-boundary orbit with one active constraint on each side, the two actual availability germs agree by the cyclic equation. A simple source vertex cannot match a different regular parent's vertex or straight side. If the other active constraint is C, its local interior must be the complementary REFLEX sector of opening 2pi minus the parent angle. The third-to-third simple vacancy transfers the entire actual local germ by an explicit isometry. These results use the binary vacancies and actual closed containment, not a capacity approximation.
* **ANGLE-HALL:** on every actual point orbit, including infinite stabilizers and positive-area owner boundaries, construct consistent nonnegative local angle allocations supported on the actual cores. Their source/target totals are the exact polygon tangent-cone fractions. Each permitted edge has the capacity of the intersection of the source cone and the inverse moved target cone, and every finite cut satisfies the resulting capacitated Hall inequality. Tight full-cone owner allocations also give exact local geometric coverage, not only a fractional test.
* **TRIANGLE-FIXED-POINT-GAP:** for a triangle source with side L and any distinct equal-area regular target T, no fixed point of the finite relative pair can be closer than L/2-R_T>0 to the target center (R_T is its circumradius). This uses the three distinct unique tip owners and actual placement of the two bad labels. In particular the smaller circumradius host cannot be centered at the rotation center, or have its center on the reflection axis. More generally the vertices of the larger circumradius host must be covered by two specified disks; an explicit circular-arc counting test is given.
* **SINGLE-DEFECT-EXCLUSION:** for exactly two wild cores and a triangle versus ANY equal-area regular n-gon, n>=4, the Jordan third core must have AT LEAST TWO distinct antipodally nonneutral points in the finite set T_C=H Vert(S,T) union h^-1 H Vert(S,T) of D4. In fact for n>=7 at least ceil(n/4) distinct points are required. This goes beyond D4's assertion of two unbalanced radial levels, which could in principle be supplied by one defective point. The proof uses TIP-VACANCY to cancel the actual third-owned triangle cone, the entire cyclic angular profile ledger, regular vertex radii and, for n=6, the exact angular interval partition and triangle side length. It excludes all one-defect triangle cases without boundary length/area assumptions or a finite full linear group.
* **CYCLIC-DEFECT-LEAF:** in the actual H-orbit graph whose edges are the nonneutral C points p from Hp to Hhp, a node with trivial H stabilizer and no parent vertices cannot have degree one. A finite tree component cannot have just one vertex-bearing or nontrivial-stabilizer node. At a single defective incidence the entire antipodal profile is forced by the parent cone step function, and at a simple vacancy the local set germ itself transfers. This is a support restriction on possible defect escape, not a general termination theorem.
* **WEIGHTED-NEUTRAL-VERTEX:** replace D4's raw defective-contact count by an intrinsic angular ambiguity budget beta_i(p) defined from ALL possible generic antipodal germs. An actual framed vertex orbit with finite stabilizer has the quantitative cut bound sum beta >= N/2 times the mean absolute vertex-charge difference; in particular failure of the angle congruence implies sum beta >= N f(1-f), with f the fractional part of its prescribed mean vertex count. Sublinear weighted capacity restores the exact same-orbit angular jump ledger. A finite-order pair contraction counts only the third label's beta. The capacity uses actual owner supports and both host cone constraints. For genuinely stable cone germs its weight is explicitly small for small angular defects. This is not whole-plane measured cancellation and does not infer sublinearity from Jordanity or null area.

The remaining exactly-two-wild problem may have many defective third contacts, multiple simultaneous vacancies and double-infinite block attachments. No proof excluding all of those configurations is claimed. In the all-three-wild no-finite-pair regime, the weighted capacity is sharper than raw counts, but its general sublinear bound or signed escape cancellation remains open. No noncongruent regular-host counterexample has been constructed.

Parallel [R7] has completely excluded triangle–square in the proper nondiscrete closure regime and leaves square–hexagon only there. That result uses certified finite vertical geometry and a tight-slice connectivity argument. It does not resolve triangle–square in this full-plane-dense lane.

## 1. Actual local angular allocations

### 1.1 ANGLE-HALL, including arbitrary boundary area

Use the actual-support fractional weights rho_i of D2 §5.1. They are supported on the actual closed cores, equal 1 on their interiors, between 0 and 1, and satisfy

    sum_i rho_i = 1_S,
    sum_i rho_i o f_i^-1 = 1_T                         (a.e.).

The construction of D2 uses Følner averaging of Baire-generic allocations; it does not presume that owner boundaries are null. For every physical point p define

    w_i^eps(p) = (1/(pi eps^2)) integral_(B(p,eps)) rho_i(x) dx.

The isometries preserve balls and area, so the source and target sums are EXACTLY the corresponding parent ball fractions, for every p and eps>0. Let X be one actual countable point orbit. A common diagonal subsequence eps->0 makes every w_i^eps(p) converge on all p in X. Write its limit w_i(p).

For a convex polygon P define tau_P(p)=0 outside P, 1 in its interior, 1/2 at an open side point, and alpha/(2pi) at a vertex of interior angle alpha. These are the limits of the parent ball fractions: locally the polygon equals its tangent cone intersected with a sufficiently small ball. Then

    sum_i w_i(p)=tau_S(p),
    sum_i w_i(f_i^-1 y)=tau_T(y).                         (1.1)

This is a consistent allocation on actual physical points, not on separately counted formal words. Infinite point stabilizers cause no issue. The limit may depend on the subsequence; the constraints hold for at least one consistent allocation, as needed for necessity.

If p is outside the actual closed A_i, w_i(p)=0 by a positive clearance neighborhood; if in int A_i, w_i(p)=1. If p is on its boundary, w_i(p) may be fractional, including 0 or 1. In every case

    0 <= w_i(p) <= u_i(p),
    u_i(p) = 1_(p in A_i) tau_(S intersect f_i^-1 T)(p).  (1.2)

Here for a possibly lower-dimensional polygon intersection tau means its limiting area fraction (zero in the lower-dimensional case). Indeed rho_i vanishes outside that convex intersection. Equivalently the geometric upper capacity is the angular measure, divided by 2pi, of the intersection of the two local convex cones, one pulled back by f_i. If p in int S and its image is a target vertex, the upper capacity is the target vertex fraction, not 1. One may omit the actual-core membership restriction in u_i for a necessary test using only known parent/motion data.

For any finite subsets E,F of the source and target copies of X, subtract the equations (1.1) and cancel the internal incidences to get

    sum_(p in E) tau_S(p) - sum_(y in F) tau_T(y)
      <= sum_(p in E, i: f_i p notin F) u_i(p).          (1.3)

The reverse inequality with placements interchanged is equally necessary. In particular if N(E) is its possible target neighbor set, then

    sum_(p in E) tau_S(p)
      <= sum_(y in N(E)) min(tau_T(y),
                        sum_(p in E,i:f_i p=y) u_i(p)). (1.4)

No closed-boundary point-count Hall assumption is made: a parent vertex carries its actual angle fraction. These are capacitated inequalities on finite actual point sets with all THREE actual moves; no abstract group word replaces a permitted edge. They refine the earlier area Hall test in the singular local geometry of a point. We do not claim they suffice for an exact connected dissection.

### 1.2 TIP-VACANCY and tight cone crowding

If a source vertex v belongs to just one closed core A_i, compactness gives a ball around v missing all other closed cores. Exact cover then gives

    A_i intersect B(v,epsilon) = S intersect B(v,epsilon)

for sufficiently small epsilon. Its image has the entire congruent convex corner germ. This is stronger than a limiting angle allocation. The opposite statement holds at a uniquely owned target vertex. In particular one uniquely owned regular m-gon vertex cannot be sent to a uniquely owned regular n-gon vertex when m!=n, since their full cone angles would differ.

If A_i=C in the finite-pair normalization, both other cores are absent in the neighborhood. Thus r=1_int S-1_UC is IDENTICALLY ZERO there on generic points, including directions outside S. The entire corresponding cyclic slot is vacant locally. In all antipodal-probe equations the source C cone contribution cancels the source parent vertex contribution EXACTLY. The analogous target statement holds for a vertex uniquely owned by hC. A moved uniquely source-owned tip may of course be shared by several target owners.

For a triangle source with side L, its area is sqrt(3)L^2/4. Every equal-area regular n-gon target with n>=4 has circumradius R_T<=R_4 and diameter <=2R_T<=L sqrt(sqrt(3)/2)<L (strict regular circumradius monotonicity, D1). No core can contain two distinct triangle tips because its congruent target image fits in T. Three tips and exactly three closed cores therefore imply a bijection, with each tip in its unique owner. Each tip carries the full local 60-degree sector and angle fraction 1/6.

For example if r of their images coincide at a target n-gon vertex, (1.1) gives

    r/6 <= 1/2 - 1/n.

Thus for n=4,5 at most one tip can arrive at a target vertex; for n>=6 at most two. For n=6 and two tips at one vertex, the two actual congruent 60-degree sectors tile the full 120-degree target cone. Indeed they are full local sectors by unique source ownership; containment and disjoint interiors imply that their angular intervals are disjoint in their interiors, and the lengths sum to the target angle. The third regular closed core cannot contain that vertex, since its interior would then approach the vertex through a ball already filled by the first two interiors and their sector rays. The two arriving owners have a common straight local separating ray there. These exact local conclusions are not deduced merely from a fractional allocation reaching equality; the full-cone owner hypothesis is essential.

## 2. Finite cyclic vacancies and transfer of actual germs

Normalize the bad pair to id,g of finite order q and the third motion to h. Write H=<g>, D for the dense invariant good set of R1, U_C=int C,

    r(x)=1_int S(x)-1_UC(x),
    w(x)=1_int T(x)-1_int(hC)(x).

On D these are binary. D1's exact equation for B is

    b(g^k x)-b(g^(k-1) x)=r(g^k x)-w(g^k x),
    0<=b(g^k x)<=r(g^k x).

Consequently the cyclic total of r equals that of w. The free set is the regular open set

    F = intersection_k g^k(int S minus C)
      = intersection_k g^k(int T minus hC),             (2.1)

by D3 CYCLIC-FREE-EQUALITY. Outside F on D there is at least one vacant slot in each placement, and the binary solution is forced. This is an actual mask condition, not a general two-color overlay property.

### 2.1 Fractional cyclic feasibility and vacant slots

Apply (1.1) to an actual finite H-point orbit W, and enumerate its distinct points p_k=g^k p_0, k modulo d=|W|. Put

    r_k=tau_S(p_k)-w_C(p_k),
    s_k=tau_T(p_k)-w_C(h^-1 p_k).

The A/B allocation obeys the SAME recurrence, now with real nonnegative values:

    b_k-b_(k-1)=r_k-s_k,    0<=b_k<=r_k.

In particular sum r=sum s. Put D_k=sum_(j=0)^k(r_j-s_j), so D_(d-1)=0. The complete feasible interval for the cyclic unknown b_(d-1)=t is

    max_k(-D_k) <= t <= min_k(r_k-D_k).                  (2.2)

This is obtained by b_k=t+D_k; conversely any t in the interval solves the two-placement A/B equations on the orbit for these fixed third weights. If one r_k=0, t is forced. This includes TIP-VACANCY at a uniquely C-owned vertex. Target-side vacancies force the analogous zero/integer relations through the recurrence. (2.2) is a finite local necessary angular test coupled to the ACTUAL third edge allocations at p and hp, not a sufficient condition for connected open pieces.

### 2.2 SIMPLE-VACANCY-GERM

Let z belong to frontier F, and let W=Hz have trivial H stabilizer. Every point of W lies in both closed hosts and outside the interiors of both C and hC, by (2.1) and closure. Suppose there is exactly ONE active constraint in the source list of q host constraints and q third-core exclusions (that is, exactly one membership among p_k in frontier S or p_k in frontier C), and exactly one active constraint in the target list (frontier T or frontier hC). Count a point lying on both relevant boundaries twice, so it is not a simple case. All other constraints hold strictly, by the closure-of-F property and the absence of their boundaries.

Denote the source slot by a and the target slot by b. In a small neighborhood of z all other availability bits are 1 on D; hence the cyclic equality is simply

    r(g^a x)=w(g^b x).                                   (2.3)

This identifies the actual local OPEN availability germs, not just their area or tangent density: on a small open neighborhood both sets are regular open and agree on the dense generic set, so agree there. Equivalently regular closures give the corresponding closed masks. The local cases are:
* Host-to-host: the local parent interior cones at the two indicated physical points are related by g^(b-a). A genuine vertex cannot be matched to a straight side or to a vertex of a different regular side count, because the convex cone angles differ.
* Host-to-third: the local host interior is equal to the local exterior of the moved C mask. If the host contact is a regular j-gon vertex, the third core has exactly the complementary reflex sector of opening 2pi-alpha_j, where alpha_j=pi(1-2/j). Its antipodal profile is nonneutral (it takes values 1 and 2 on angular intervals of positive measure). The third boundary point is strictly inside the other host by simplicity. The reverse case is identical.
* Third-to-third: the local closed C germs at p=g^a z and p'=h^-1 g^b z are congruent by the actual map h^-1 g^(b-a). Indeed (2.3) says c(y)=c(h^-1 g^(b-a)y) at nearby generic y; regular closedness upgrades this to a local set equality. Antipodal neutrality and every stable cone profile are transported exactly.

On the local side where the active constraint is violated, the source vacancy is at a and the target vacancy at b. By D4 §6, if a=b the B-label is absent on the q-1 available positions, and if a!=b the A- and B-labels occupy the two corresponding contiguous cyclic index intervals. Thus the forced attachment colors next to a simple free port are determined by these actual constraints. This integrates the vacancy geometry with the local angular ledger. In particular a uniquely third-owned convex tip and a required complementary reflex germ cannot be the same C point.

A simple common-interior free-boundary orbit necessarily has third contacts in BOTH placements. More generally if W subset int S intersect int T and z in frontier F, then (2.1) forces at least one C-boundary point and one hC-boundary point in W: every other constraint is strict and if no such boundary existed F would contain a neighborhood. In a neighborhood where all parent positions are interior, the exact number of C-occupied source slots equals the exact number of hC-occupied target slots on every generic probe. This is a nonnegative vacancy-count conservation at such free-boundary nodes, even if there are several active third masks.

The simple-germ theorem does NOT extend by fiat to multiple simultaneous active constraints. There the cyclic equation gives equality of sums of the masks, not a prescribed pairwise identification of their germs. Nor is every image of an exposed third boundary necessarily another exposed free boundary: other C copies may cover its orbit. These are precisely the difficulties left in the double-infinite attachment problem.

### 2.3 CYCLIC-DEFECT-LEAF

Define an actual multigraph with nodes the distinct physical H-orbits in the plane, and for every antipodally nonneutral point p in frontier C an edge from Hp to Hhp. Keep loops and multiple edges (a loop contributes two incidences). Each node has finite degree at most 2q, since the incident source and target p positions belong to W and h^-1W respectively. The graph may have infinitely or uncountably many nodes globally; restrict to any connected component or the actual G orbit of interest to get a countable locally finite graph. No finiteness of the physical contact set is asserted.

Let W=Hz have trivial H stabilizer and contain no vertex of either parent. Suppose its degree in this graph is one. In the cyclic antipodal-sum equation at z, all parent terms are constant as functions of direction for almost every direction (inside=2, outside=0, straight side=1); all third terms except one are antipodally neutral. Exclude the finitely many pulled-back tangent directions and the finitely many null exceptional direction sets of those neutral third points. Along arbitrary generic antipodal probes in every remaining direction the single remaining C term must converge to one fixed integer: subtract all the other constant terms in the exact cyclic identity. Because the H stabilizer is trivial, it is a single occurrence, not a sum of different frame directions at the same point. Transporting arbitrary probes at that point back to z by the indicated H map or h^-1 H map preserves D and their errors. This proves the point is antipodally neutral according to D4's strong definition. Contradiction.

If W contains parent vertices instead, the same calculation forces the entire single remaining antipodal profile, up to an integer constant and a sign, to be the parent cone step function J_S^H-J_T^H. Its possible values must belong to {0,1,2}. This gives more than a count bound at a degree-one defect node. In a finite tree component there must be at least two leaves (unless the component has no edges). Thus such a component cannot have only one node allowed to be vertex-bearing or to have nontrivial H stabilizer. Any defect escape from a single terminal must reach another such node, encounter cycles, or remain in an infinite component. At a reflection-axis node the nontrivial stabilizer can average two different profiles; we do NOT apply the trivial-stabilizer leaf argument there.

This graph is derived from actual C supports and the cyclic equations. It does not encode arbitrary group motions between parent points. It is not claimed that Jordan C prohibits cycles or infinite components of this graph.

## 3. Triangle geometry: a strict fixed-point gap and exclusion of one defective third point

Reverse the dissection if necessary to take the triangle as source. Inverting and renormalizing the three motions preserves the finite-order relation of the two wild labels (the new relative map is conjugate to an inverse of the old one), the actual dissection model and the full-density type. Denote the triangle vertices by x,y,p, owned respectively by A,B,C, with motions id,g,h. Unique ownership and full source cones were proved in §1.2.

### 3.1 TRIANGLE-FIXED-POINT-GAP

Let O be ANY fixed point of g, not necessarily in a host interior for this particular argument. Both x and gy lie in T. Since g fixes O,

    |x-O| <= R_T+|c_T-O|,
    |y-O|=|gy-O| <= R_T+|c_T-O|.

The triangle side length L=|x-y| therefore satisfies

    |c_T-O| >= L/2-R_T >0.                               (3.1)

The strict positivity follows from §1.2's diameter bound. In particular the rotation center cannot be the target center; in a reflection case the distance from c_T to the entire reflection axis is at least the displayed gap (use the nearest fixed point, even if outside the hosts). This is stronger than the earlier D1 obstruction to BOTH centers coinciding with a common fixed point.

There is a general two-disk vertex test behind this. If S is the larger circumradius host, every vertex of S covered by A or B lies in the closed disk of radius M_T=max_(z in T)|z-O| centered at O, while every vertex covered by C lies in the disk of radius R_T centered at h^-1 c_T. Thus all S vertices must lie in the union of these two specified disks. This follows from actual owner containment, independent of possible shared vertices. For a regular m-gon circumcircle of radius R_S, a disk of radius r<R_S can cover only a circular arc of angular width at most 2 arcsin(r/R_S): any chord between the extreme points has length at most 2r, and the disk intersection with the circle lies in a strict semicircle (use the disk-center dot-product inequality, or the positive cosine threshold). Hence it covers at most floor(m arcsin(r/R_S)/pi)+1 vertices. For r>=R_S use the trivial m bound. The sum of the two disk count bounds must be >=m. This gives an additional parent/motion screening inequality; it does not exclude every larger m.

### 3.2 Exact residual radial ledger with one defective point

In the exactly-two-wild case D1 gives a point O fixed by g and in int S intersect int T, by averaging a free orbit (or a midpoint in the reflection case). Fix such O now. By (3.1), O!=c_T.

Let

    V=Vert(S) union Vert(T),
    T_C=H V union h^-1 H V.

Suppose for contradiction that at most one point of frontier C intersect T_C is antipodally nonneutral. The point p, the unique C-owned triangle tip, belongs to this set and has its full 60-degree cone, hence is nonneutral. It is therefore the ONLY defective test point. There may be arbitrary other defects elsewhere on C; they are not restricted.

For every H-orbit W containing a parent vertex, put r(W)=#(Vert(S) intersect W), s(W)=#(Vert(T) intersect W), and kappa_H=q/|W|. Use the antipodal cyclic equation at a base z of W. At every parent vertex the radial direction toward O is strictly inside its tangent cone, with antipodal occupancy 1. Choose a direction in a sufficiently small open angular neighborhood of that radial direction, also in the full-measure good sets of all neutral third terms and avoiding all relevant parent and moved-p cone tangent directions. Such a direction exists. For each nonvertex parent point the antipodal sum is constant. Subtract the angular average of the parent antipodal sum from its value in this chosen radial-near direction, and divide by kappa_H. The result is

    2(r(W)/3 - s(W)/n).

For every neutral C term the same subtraction gives zero. For the unique defective source point p, if p in W, its full triangle cone contributes exactly 1-1/3=2/3 per occurrence: radial-near directions point into the source triangle, and its angular average antipodal occupancy is 1/3. This is also an exact cancellation of the source TIP-VACANCY term. For the moved defect hp if hp in W, the angular mean is again 1/3, but its radial-near antipodal occupancy, averaged over the kappa_H frame occurrences, is some lambda_W in [0,1]. It need not be assumed to point into hC. Therefore

    2(r(W)/3-s(W)/n)
      = (2/3) 1_(p in W)
           - (lambda_W-1/3) 1_(hp in W).                (3.2)

The formula follows directly from the cyclic generic antipodal identity for each direction; all parent and unique full-cone terms have deterministic directional limits and the neutral terms are constants a.e., so angular averaging is legitimate. No integration over owner boundaries or choice of uncountably many simultaneous probe limits is needed. If H has a nontrivial stabilizer at hp, lambda_W is the normalized finite sum of the occupancies in the repeated frame directions; the argument does not replace this sum by a single direction.

Sum (3.2) over the finitely many vertex-containing H-orbits. The left side is zero. The source contribution 2/3 occurs exactly once. Consequently hp MUST lie in some vertex-containing H-orbit, and lambda there MUST equal 1. Thus for every H-orbit W, including the nonvertex orbits by zero terms,

    r(W)/3 - s(W)/n
      = (1/3)(1_(p in W)-1_(hp in W)).                  (3.3)

This is an exact signed residual ledger on finite actual H orbits. Unlike the neutrality-only theorem of D4, it explicitly allows the third unique vertex defect and transports its actual weight. In particular, if mu_P denotes the uniform empirical distribution of squared distances from O of the parent vertices,

    mu_T = (delta_|x-O|^2 + delta_|y-O|^2
                            + delta_|hp-O|^2)/3.       (3.4)

A third defect may in principle destroy this identity; no such assumption is hidden.

### 3.3 Exclude n=4,5 and n>=7

Because O!=c_T, each particular distance from O occurs at at most TWO vertices of the regular target. Indeed in coordinates centered at c_T the squared vertex distance is R_T^2+d^2-2R_T d cos(theta_k-theta_O), with d>0, and a specified cosine has at most two phases on the circle.

For n>=7, the right side of (3.4) has at most three radial levels, so could account for at most six target vertices. Impossible.

For n=4 or 5, every atom on the right side has weight an integer multiple of 1/3. A target atom is an integer multiple of 1/n, so equality of two nonzero weights implies (by gcd(3,n)=1) that the weight is 1. Thus all target vertices would have the same radius, impossible by O!=c_T and n>=4. These arguments also show why a one-defect hypothesis is much stronger than the existence of one nonneutral test point in D4.

### 3.4 Exclude n=6 by the whole angular profile and distance

Let R be the circumradius of T, so its side length is R. Equal triangle/hexagon areas give

    L = sqrt(6) R.

From (3.4), because each target radial level contains at most two vertices, there are exactly THREE distinct levels of two vertices each, represented by x,y,hp in distinct radial levels. Equation (3.3) implies that at each of their H-orbits there are exactly two target vertices, with no target vertices in any other orbit. It also allows p to belong to one of these orbits or a separate orbit; the p contribution has been removed by its actual source vacancy, so it does not change these target counts.

If H is generated by a reflection, each target vertex must be paired with another target vertex under that reflection. Hence g preserves the target vertex set and fixes its centroid c_T. This contradicts (3.1). Therefore H is a finite rotation group about O.

Three pairs of equal target radii and O!=c_T force O on a side-midpoint symmetry axis of the hexagon. For an equal-distance pair, O lies on its perpendicular bisector through c_T, a hexagon reflection symmetry axis. A vertex-axis would give two distinct singleton radii at its opposite extreme vertices (nonzero center displacement), incompatible with all levels having multiplicity two. Hence use axes with c_T=0, O=(t,0), 0<t<sqrt(3)R/2, the last inequality from O interior T. The three pairs of target vertices have coordinates

    near:   (sqrt(3)R/2, +/- R/2),
    middle: (0, +/- R),
    far:    (-sqrt(3)R/2, +/- R/2).

At the H-orbit W_x of x, the moved defect hp is absent (its radius is distinct); if p is in W_x its FULL source cone cancels the corresponding parent term by TIP-VACANCY. All other C terms are neutral. The same is true at W_y. Thus the entire cyclic antipodal cone difference for the remaining single source tip and the two target vertices in either orbit is a constant integer a.e. on the projective direction circle of circumference pi. Radial directions give that constant as 1-2=-1 (the H rotation stabilizer at a vertex orbit is trivial because O is strictly interior and not a vertex). Therefore, writing J_x and J_1,J_2 for the individual pulled-back antipodal cone occupancies,

    1-J_x(v) = (1-J_1(v)) + (1-J_2(v))                  (3.5)

for almost every direction, with the analogous formula at y. Each complement interval on the right has length pi/3, because a hexagon angle is 2pi/3. The complement interval on the left has length 2pi/3, because the triangle angle is pi/3. The two right-hand intervals have disjoint interiors and exactly partition the left-hand interval, up to endpoints: this follows from equality of the indicator functions, with no cancellation of a negative term. Their centers on the projective circle differ by pi/3 modulo pi.

The inward cone bisectors of any two hexagon vertices in physical coordinates differ by an integer multiple of pi/3. Pulling them back by their two H frames changes this difference by the actual rotation angle taking the first physical vertex to the second. Their complement-interval centers differ by the same angle as the bisectors modulo pi. By (3.5) that actual connecting rotation angle must belong to (pi/3)Z modulo 2pi. This conclusion uses the whole angular ledger and the actual finite H motions, not just (3.3)'s average.

But the far pair, as seen from O=(t,0), has smaller angular separation

    2 arctan((R/2)/(sqrt(3)R/2+t)) < pi/3,

and the separation is nonzero. No rotation of angle a nonzero multiple of pi/3 can connect those points. The far pair is therefore NOT in W_x or W_y. It must be the pair in W_(hp). Consequently x and y have the near and middle radii, in either order. They satisfy

    near radius <= R,
    middle radius <= sqrt(7) R/2,
    |x-y| <= (1+sqrt(7)/2) R < sqrt(6) R = L.

The strict numerical inequality follows by squaring: 11/4+sqrt(7)<6, since sqrt(7)<13/4. Contradiction to x,y being two triangle tips. This disposes of the only remaining n=6 case. No assumption that the far pair actually admits some other H rotation is needed; failure even of that possibility would only strengthen the exclusion.

Together §§3.2–3.4 prove SINGLE-DEFECT-EXCLUSION for every n>=4.

### 3.5 Quantitative defect-point budget

For n>=7, still O!=c_T and each H-orbit contains at most two T vertices. A nonempty vertex-bearing orbit cannot have r/3=s/n: if r>=1 then s>=n/3>2, while if r=0 and s>0 balance also fails. Thus all vertex-bearing H-orbits are unbalanced. D4 CYCLIC-RADIAL-VERTEX applied separately to each orbit shows that such an orbit must have at least one defective incidence at p in W or h^-1W (otherwise its exact radial-angle identity gives balance). Each distinct defective C point in T_C can supply incidences to at most two H-orbits, one through p and one through hp. At least ceil(n/2) orbits are needed to contain the n target vertices. Consequently the number k of distinct defective test points satisfies

    k >= ceil(n/4)       for n>=7,
    k >= 2               for every n>=4.               (3.6)

For n=4,5,6 the second inequality follows from SINGLE-DEFECT-EXCLUSION, not from this counting bound. This is a finite, actual geometric necessary condition on C; no claim that a Jordan curve cannot have k such defects is made.

## 4. WEIGHTED-NEUTRAL-VERTEX: angular ambiguity instead of raw counts

The next result is general, including all-three-wild configurations with no finite relative pair and infinite linear group. It works on individual actual framed point orbits, without the Haar/plane strip pairing of D3 §2.

### 4.1 An intrinsic measurable angular budget

Fix the common dense G-invariant generic set D of R1. For any actual source core A_i, point p and unit direction v, let K_i(p,v) be the nonempty subset of {0,1,2} consisting of all possible subsequential limiting values of

    1_Ui(z^+) + 1_Ui(z^-),

where z^+,z^- in D approach p +/- eps v with errors o(eps) for a common eps->0. The pair is allowed to vary arbitrarily subject to those errors. Every possible limit is included, rather than just selecting favorable probe subsequences.

For fixed p,i and k in {0,1,2}, the direction set {v:k in K_i(p,v)} is Borel. Indeed it is the intersection over positive integers M of the sets where there exist 0<eps<1/M and generic probes with errors <eps/M and antipodal sum k. Each such set is open in v (fix the witness eps and probes and use the strict distance inequalities); the union over all witnesses is open even though it is not countable. The intersection characterization follows by choosing witnesses with M increasing, and conversely from the defining o(eps) convergence and eventual equality of the integer sum. Nonemptiness follows by generic density and a subsequence among the three values.

With normalized uniform circle measure dv, define

    beta_i(p)= min_(k=0,1,2) integral
                         max_(s in K_i(p,v)) |s-k| dv.  (4.1)

This number is between 0 and 2. It vanishes exactly when the antipodal germ is neutral in the strong D4 sense: for some fixed integer k, almost every direction has K_i(p,v)={k}, which implies convergence to k along every allowed sequence in those directions. Interior/exterior points have zero budget. The definition is invariant under the actual isometries when the corresponding piece is moved, because D is invariant and error sizes and circle measure are preserved.

This budget uses actual owner membership. In particular if p in A_i, potential inside directions for a probe are confined to the local cone of S intersect f_i^-1 T. Away from the cone-boundary directions, a sign outside this cone must have zero owner indicator by closed containment. Thus K_i(p,v) is bounded above by the number (0,1,2) of the two signs belonging to that cone. If p notin A_i or f_i p notin f_i A_i, the budget is zero by local clearance. At a unique full-cone owner vertex K is exactly its cone antipodal sum outside the two tangent directions. For a stable convex cone of opening alpha in [0,pi], the value 1 occurs with probability alpha/pi and 0 otherwise, so

    beta = min(alpha/pi, 1-alpha/pi).

For a stable reflex cone of opening alpha in [pi,2pi], the antipodal values are 1 and 2 with the latter probability alpha/pi-1, giving beta=min(alpha/pi-1,2-alpha/pi). In particular a near-half-plane stable corner has budget at most |alpha-pi|/pi. Stability here means the directional limits hold for arbitrary generic probes with o(eps) error away from the two cone rays; arbitrary wild boundaries need not have a stable cone.

### 4.2 Weighted cut growth on a single actual framed orbit

Take a physical base z whose actual G stabilizer has finite cardinality kappa. Use D3's bipartite actual-frame graph (source frame g, target frame f_i g), finite graph-distance balls W_N about all tagged parent vertex frames of this orbit, and the four generic probes in directions v,-v,w,-w. If no parent vertex occurs, the result is vacuous. At a frame choose a diagonal subsequence realizing all four binary indicator limits (countably many frames/labels). For almost every v,w the parent occupancies are deterministic, by excluding the countably many transformed side tangencies.

Let J(v)=J_S(v)-J_T(v) be D3's total antipodal parent vertex occupancy. The entire divergence of the four-probe flow is concentrated on the finite set of parent vertex frames, and its sum is D(v,w)=J(v)-J(w). At the label-i edge from g, p=gz, the signed flow d_i(g) is a difference of two possible antipodal sums in K_i(p,Q_g v), K_i(p,Q_g w). Choose an integer k_i(p) minimizing (4.1), and put

    M_i(p,u)=max_(s in K_i(p,u)) |s-k_i(p)|.

Then for EVERY such simultaneous subsequence,

    |d_i(g)| <= M_i(p,Q_g v)+M_i(p,Q_g w).               (4.2)

The flow depends on the probes but this bound does not. It suffices to choose a minimizing integer separately for each of the countably many contact points; no measurable choice in p is needed.

Sum the divergence over the finite W_j. Internal edges cancel, and the outward cut flow has total signed value D(v,w). By (4.2),

    |J(v)-J(w)| <= sum_(edges across cut W_j)
                    [M_i(p,Q_g v)+M_i(p,Q_g w)].

The right side is measurable in v,w by §4.1, even if the arbitrary chosen diagonal subsequences were not measurable. Integrate over independent uniform v,w. Each orthogonal Q_g preserves circle measure. The integrated right side is 2 times the sum of beta_i(p) over the cut. Adjacent graph-distance cuts have disjoint edge sets, so sum j=0,...,N-1 to obtain

    sum_(edges both ends in W_N) beta_i(gz)
      >= (N/2) integral integral |J(v)-J(w)| dv dw.      (4.3)

This is a weighted linear escape-capacity obstruction on the SINGLE actual frame orbit. It can apply to infinitely many nonneutral contacts whose raw number is large but whose individual angular ambiguities are small. No differentiation of a wild boundary and no whole-plane flux cancellation appears.

If the left side is o(N), J is constant a.e. Since it is a finite integer step function of direction, D3's exact same-orbit angular jump ledger follows, and averaging gives

    2 kappa (r/m-s/n) in Z,

where r,s count the actual parent vertices in this orbit. If the two actual linear direction families are disjoint, D4's separate-parent ledger and congruences follow as well. The conditional conclusion is stronger than merely balancing average scalar area.

For an explicit quantitative lower bound let mu be the mean of J, and f=mu-floor(mu) in [0,1). By Jensen, the integral of |J(v)-J(w)| over two independent directions is at least the integral of |J(v)-mu|. For an integer-valued random variable with mean mu, this latter integral is at least 2f(1-f): the convex graph |x-mu| on the integer lattice lies above the affine line through its values at floor(mu),ceil(mu), and evaluating that line at the mean gives the asserted bound (the integer-mean case is trivial). Hence

    sum_(edges both ends in W_N) beta_i(gz) >= N f(1-f). (4.4)

Here mu=kappa[r(1-2/m)-s(1-2/n)] is known from parent geometry. A failure of the vertex angle congruence makes f>0, forcing weighted linear growth, not just infinitely many possible contacts. If mu is integral but J is nonconstant, (4.3) is still a positive linear lower bound.

When the finite-order pair id,g is available, contract its 2q-frame components exactly as in D3 §4.3. Sum divergences over contracted nodes; all A/B label flows are internal and cancel. Use graph-distance balls in the contracted graph, retaining only C edges, and repeat the same cut integration. Then (4.3)–(4.4) count ONLY beta_C on the actual third-label edges. Thus even an infinite third defective set can suffice for exact angle cancellation if its weighted orbit capacity is sublinear. For example a finite total angular budget on the actual framed orbit is sufficient. If a piece has stable cone germs at the relevant contact points and a summable sum of their deviations from a half-plane there (counted with actual frame multiplicity), this suffices for the weighted bound. We make no claim that such summability follows from Jordanity or arbitrary positive-area boundaries.

This weighted proof preserves the finite-stabilizer requirement of D3 for the INTEGER global vertex charge on a frame orbit. §1's local angle allocations do not require that hypothesis; they do not imply an integer ledger for an infinite stabilizer. The present all-three-wild no-finite-pair problem can still have genuinely linear weighted escape capacity. We have not ruled out that behavior.

## 5. Consequences for the unresolved connectivity and general proof

The following constraints now have to hold SIMULTANEOUSLY in any surviving exactly-two-wild witness:
* Actual cyclic vacancies outside F, including full local vacant slots at uniquely third-owned tips and the contiguous-color rule for single vacancies.
* At a simple free-boundary orbit the actual mask germ transfers by §2.2; a simple regular parent tip either forces a complementary reflex third germ or contradicts a host-to-host match. Third defects at nonvertex nodes cannot terminate at a lone incidence with trivial H stabilizer.
* Failure of finite/one-sided/relative block compression remains necessary where D2–D4 apply. Infinite forced-block ports accumulate only at the zero-dimensional overlay exceptional set. The symmetric double-infinite countermodel of D4 violates actual vacancy and therefore is not a counterexample to the desired cyclic replacement theorem.
* For a triangle versus n, third C has at least two distinct nonneutral test points, with the quantitative bound (3.6); the finite pair's fixed points avoid the explicit center disk (3.1).

These new constraints eliminate one-defect triangle cases and simple host-to-host tip matches, but do not exclude all multiple simultaneous vacancy germs or prove a two-color connection compression at the double-infinite ports. In particular we cannot infer that a Jordan C has only one defective test point, that every relevant vertex orbit lies in cl F, or that the actual defective contact graph is a finite tree. No such claim is used.

For the all-three-wild no-finite-pair case the new angular Hall constraints include actual owner supports at every finite set of tips and their neighboring images; weighted NEUTRAL-VERTEX forces positive angular ambiguity escape mass if the actual vertex ledger is unbalanced. A proof of general sublinearity or another contradiction from that escape is still needed. The earlier congruent-host examples remain valid regression cases. No universal capacity estimate is deduced from density, and global measure cancellation is not identified with a singular actual orbit.

Immediate useful targets are: (i) connect the multiple-vacancy defect graph to the actual forced-block attachment graph; (ii) use the explicit stable cone profiles and source/target cone intersection capacities to rule out some multi-defect vertex patterns, especially for triangle–square; (iii) bound weighted rather than raw angular capacity on actual defect trajectories, or find a signed cancellation that bypasses a capacity bound. The exactly-two-wild theorem and the general full-density theorem remain open.

## Source and persistence ledger

* [D1] [Dense ROUND-01.md, 4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90](https://github.com/tara-sooo/math/blob/4e4a57c7c73bf58ec1f22f7e57e0edb5a659fb90/research/regular-polygon-dissection-wild-dense/ROUND-01.md), cyclic binary equations, F localization/common interior fixed point and circumradius monotonicity.
* [D2] [Dense ROUND-02.md, c9383877bee6818808c2f5c2bdf9967a6163822d](https://github.com/tara-sooo/math/blob/c9383877bee6818808c2f5c2bdf9967a6163822d/research/regular-polygon-dissection-wild-dense/ROUND-02.md), §4 framed generic contact graph, §5.1 actual-support fractional weights.
* [D3] [Dense ROUND-03.md, 903ef5121fd4139eb580d7a162275bf2ae0381b7](https://github.com/tara-sooo/math/blob/903ef5121fd4139eb580d7a162275bf2ae0381b7/research/regular-polygon-dissection-wild-dense/ROUND-03.md), §§3–5 actual line/vertex cuts, finite pair contraction, CYCLIC-FREE-EQUALITY and forced blocks. Do not substitute its global §2 measured limit for these orbit cuts.
* [D4] [Dense ROUND-04.md, e2be5da15af05c4403beda1f0c59b0608f64897b](https://github.com/tara-sooo/math/blob/e2be5da15af05c4403beda1f0c59b0608f64897b/research/regular-polygon-dissection-wild-dense/ROUND-04.md), blob 035861882d856951b5e8a925ca64f20ec0ba6644, §4 neutrality definition and radial-vertex proof, §§5–6 relative block compression, symmetric obstruction and exact vacancy rule. Exact dense head at start of this round.
* [R1] [Wild-boundary ROUND-01.md, 0df4e47baa567ccbaa30d21eb673a4b9ef44b59b](https://github.com/tara-sooo/math/blob/0df4e47baa567ccbaa30d21eb673a4b9ef44b59b/research/regular-polygon-dissection-wild-boundary/ROUND-01.md), regularization and dense invariant good set.
* [R2] [Wild-boundary ROUND-02.md, 9f3f27edeb8765ec788c3fc2e4b232b32f3c6526](https://github.com/tara-sooo/math/blob/9f3f27edeb8765ec788c3fc2e4b232b32f3c6526/research/regular-polygon-dissection-wild-boundary/ROUND-02.md), finite pair for exactly two wild.
* [R3] [Wild-boundary ROUND-03.md, 4930f4eca545ecfac044546ed38f7e59182600f7](https://github.com/tara-sooo/math/blob/4930f4eca545ecfac044546ed38f7e59182600f7/research/regular-polygon-dissection-wild-boundary/ROUND-03.md), group classification and congruent-host regression examples.
* [R7] [Wild-boundary ROUND-07.md, 96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51](https://github.com/tara-sooo/math/blob/96ecb0dfcb9ec6be69c463ee3c145fb0beebbb51/research/regular-polygon-dissection-wild-boundary/ROUND-07.md), latest parallel head checked. Its proper nondiscrete triangle–square exclusion is not used as a full-density theorem.
* [CORE] [ROUND-02-AUDITED-PROOF.md, 7c81e7f8259201c8be2b99eb5747b91df483d434](https://github.com/tara-sooo/math/blob/7c81e7f8259201c8be2b99eb5747b91df483d434/research/regular-polygon-dissection-core/ROUND-02-AUDITED-PROOF.md), head unchanged. Finite Jordan topology not applied to original wild cores.
* [DG] [ROUND-02-ELEMENTARY.md, f7e66a300a38ffb1a2acf980a3a45d7296ab4325](https://github.com/tara-sooo/math/blob/f7e66a300a38ffb1a2acf980a3a45d7296ab4325/research/dudeney-curved/generalization/ROUND-02-ELEMENTARY.md), head unchanged.

Dependencies: §1 uses D2 actual-support weights plus elementary convex polygon local cones; tip uniqueness follows from actual target diameter and exact closed cover. §2 uses D1/D3 cyclic masks and D4 neutrality, with no finite overlay hypothesis. §3 uses actual unique tip ownership, D1 common interior fixed point, D4 directional cone method and elementary regular triangle/hexagon geometry; the n=6 case explicitly uses the full angular interval ledger, not just mean angles. §4 is a direct weighted refinement of D3/D4 actual frame cuts, with its own Borel ambiguity proof; no global measured coupling used. All new results are paper arguments; no independent audit, Lean verification, literature novelty assertion, numerical/exhaustive parameter search or complete lower-bound proof is claimed.

Research base e2be5da15af05c4403beda1f0c59b0608f64897b. Add only ROUND-05.md on research/regular-polygon-dissection-wild-dense. No changes to parallel branches or ChatGPT-Context.
