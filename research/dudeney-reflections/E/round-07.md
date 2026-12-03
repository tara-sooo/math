# E round 7 — resource saturation, octagon line groups, and three-piece translations

2026-12-03 JST. Existing E branch from 83613d0b28be403fa960e604fd70c66f5a04d339. Input round-07-synthesis.md b7b3bb8680e8c9b56df13f61608e89aa24d8c309. Read immutable integrator a110312-next-targets.md f1d2bce8c8b1f5a30c3821cfe8f036bdd585e56b, A24 at d3d7692a8df7eeca4dc578bfd78153637173f043 route-a-round-06.md, F18/F19 at 9fc9c14ad2ca11df087162596f5e0ad584f4112f F-round6.md, D28 at 8e2bafd2982e3c5fd25a639828ef8d5af4862df6 D-round-06.md; inspected B/round-06/README.md d616ad9f6e94c6564bc81a89598aa66b9d21c03c and C-round-06.md 0e1ef786ef92cd2f27480cf1d53c1fdcb52c92f1 relevant scope/results. These are pinned paths under research/dudeney-reflections in tara-sooo/math. Not a full cross-audit or B generator replay. E6 dedicated run 47012546772 job 143933806028 actual SUCCESS, 49 reports, pinned Lean 4.33.1 and mathlib revisions confirmed. No shared CI change.

## E7.1. Audit and shorten the general resource lower bound

Mathematical inputs: A24.1–4 and F18 actual simple polygon disk overlay. For OMA pieces use F2's simple polygon disk bridge (not yet formalized), regular closedness, connected interiors and complements. A24 resource R=2(k-1) in each placement follows connected overlay Euler; at most one flat/reflex sector at an interior junction of valence >=3. The interior excess I=sum(d-2) bounds C+F, because all-convex and flat vertices are disjoint classes and each costs at least 1. Noncorner boundary roots B each consume at least 1, so B+I<=R. Each placement has >=2 boundary roots for k>=2 (otherwise a single closed piece owns the whole target boundary; connected complement forbids another piece's interior). Therefore I<=R-2. No high-valence identification I=C+F+reflex count is used. By equality of convex-minus-reflex counts in the two placements,
    n+B_P+2C_P+F_P=4+B_S+2C_S+F_S.
Consequently n-4<=B_S+2C_S+F_S<=R+I_S<=2R-2, i.e. n+2<=4k. k=0,1 impossible for n>=5 by positive area and noncongruence (also E6). For n divisible4 rounding gives n<=4(k-1). For odd n use component Y with all n source corners; write b=s/2, p,q its two integer resources, beta cycle rank, B,F its root/flat counts. The exact identities are p+2=q+b and 2 beta+n+2b+B+F=p+q+2. Thus n+b+B+F+2 beta=2q<=2R, proving n<=4(k-1).

Even saturation, n=4j+2, k=j+1, R=2j, j>=1: equality in the whole cc chain forces B_P=C_P=F_P=0, B_S=2, F_S=0, I_S=R-2. In detail, B_S+I_S<=R and I_S<=R-2 must both be equalities, and C_S+F_S<=I_S forces F_S=0. For each actual VD component Z, let its t=(2j+1)a and s=2b (by full corner congruence), p,q resources, beta cycle rank, B noncorner roots, all nonnegative integers. Then
    q+b=p+a,
    2 beta+(2j+1)a+2b+B=p+q+2.
Globally sum a=2, sum b=2, sum p=sum q=2j, sum B=2. If a=b=0, beta>=1 since such a nonempty component has no degree-one vertex: every noncorner true vertex has degree>=2 (ordinary bends, roots, high-valence vertices with at most one omitted flat); hence a+b+beta>=1 for every component. Summing the second displayed equality gives
    sum_Z beta + 4 = #components,
so sum_Z(a+b+beta)=#components. All terms are >=1, hence EVERY term is 1. In particular any component with b>0 has a=0,b=1,beta=0. Such a component exists because sum b=2. Its equations reduce to
    p=q+1, B=p+q=2q+1.
Since B_P=0 all its noncorner roots belong to S, each costing at least 1 of q, so B<=q, contradiction. This is a shorter local contradiction than the integrator's comparison of resource minima across four corner-bearing trees; neither an enumeration of their shapes nor the latter resource comparison is needed. Corner-free pure cycles remain allowed: their weight is 1 from beta=1. This excludes n+2=4k for n=2 mod4. Rounding yields n<=4(k-1).

Odd stronger bound: n=4j+3>=7 and assume k=j+2, R=2j+2. In the all-source component above,
    B+F+2 beta=2q-n-b<=1-b.
If b=2 impossible. If b=0, nonnegativity forces q=R and B+F+2 beta<=1. All S resources then belong to Y; Y has no S corner, hence both or more S boundary roots are noncorner roots in Y, B>=2, contradiction. If b=1, q=R and B=F=beta=0. All S roots belong to Y, no noncorner root, and only two S corners in Y; since J_S>=2, both are split corner roots, J_S=c_S=2. E6.2 gives diam(P)<square diagonal for n>=5. Each cyclic boundary arc between successive roots has one owner and its closure cannot contain opposite S corners, hence contains at most two S corners. Counting split corner twice and unsplit once gives 4+c_S<=2J_S, contradiction. This audit uses the A24/F18 local single-sector and disk assumptions, not general disconnected/holey pieces. No angle rationality, no reflection ban or bound on bends.

Thus every feasible k satisfies
    k >= 1+ceil(n/4) (n>=5),
    k >= 2+ceil(n/4) (n>=7, n=3 mod4).
For Nat sInf of the feasible set, these give the same lower bounds provided the set is nonempty. E5 verified generic minimum bridge; this round does not formalize existence for all n. No claim of exact minima, or historical novelty. The integer proof above audits the scouting argument conditional on the actual A24/F18 geometry interface; full geometric extraction is not a Lean theorem in this round. ResourceBounds.lean contains arithmetic and finite sum interfaces. In particular the proof of even saturation uses a per-component sum of nonnegative units instead of a combinatorial component generator.

## E7.2. Close the arbitrary line-preserving group exception for octagon

Independent paper theorem: for every regular n>=5 to an equal-area square in finite-triangle piece model, the relative group cannot preserve any affine line as a set. This extends E6.4, whose only arbitrary-group exception was n=8 with a t=4 orbit (not necessarily cyclic or discrete). E6.1 orbit charge and E6.2 moment argument apply even to disconnected pieces. Here close the octagon exception without assumptions on translation discreteness, number of generators, or zero-shift elements.

Normalize the preserved line to y=0. Every relative isometry acts as y->y or y->-y. Thus the evenized perpendicular projection density
    H_X(y)=f_X(y)+f_X(-y)
is invariant between targets, where f_X(y) is the horizontal slice length (pushforward planar area). For actual finite polygons equality holds almost everywhere: integrate each piece, internal overlaps null by E5, and each map preserves |y|; F12-style projected density argument. Equality of these piecewise affine functions entails equality of one-sided limits and of distributional slope-jump atoms at continuous knots. This does not use a quotient by a dense translation group or an average over an infinite group. The density, including jumps when a horizontal side lies at an extreme, is determined by actual slice length.

E6.4 already excludes all n>=5 except octagon with a t=4 orbit; for octagon, if all t=2, the E6.2 second-moment contradiction applies. In a t=4 orbit, all four vertices lie on two horizontal lines at reflected heights, hence there is a horizontal chord between distinct vertices. The perpendicular bisector of that chord is the vertical line through the octagon center O and is an actual octagon symmetry axis (reflection sends the equally spaced vertex indices j to i+i'-j mod8). Thus exactly two types, a vertical axis through opposite vertices or through opposite edge midpoints.

Edge-midpoint type: the octagon has horizontal sides at both height extrema. At the largest absolute height M>0, the one-sided inner limit of H_T is positive and outer limit zero, because at least one extreme horizontal side has positive length. Immediately below M, H_T is affine with nonzero negative slope: near either extremal horizontal side the two adjacent edges slope inward so width strictly increases toward the interior (for the regular octagon, slopes of these adjacent edges give width slope magnitude 2); if both reflected extremes contribute, slopes add with the same sign. A square with no horizontal side has continuous projection density everywhere, including at its support endpoints, so H_S is continuous and cannot agree with this jump. A square with a horizontal side has constant slice length on its height interval, zero outside; H_S is piecewise constant, cannot agree on the inner interval with nonzero slope. Both excluded even if O_y is not zero or S shifted.

Vertex type: write circumradius R, c=R/sqrt(2). Heights of the octagon relative to O are -R,-c,0,c,R with multiplicities 1,2,2,2,1. If O_y !=0, the largest absolute vertex height occurs at precisely one vertex, so its orbit can have only one octagon corner, impossible by 8|4t (positive t even). Thus O_y=0. The centered horizontal slice density is even, continuous, and for 0<y<c has slope -2(R-c)/c = -2(sqrt(2)-1); for c<y<R has slope -2c/(R-c)=-2(sqrt(2)+1). At y=c the slope jump is -4, at y=0 it is -4(sqrt(2)-1). The evenization doubles both jumps, whose nonzero ratio is irrational. For a square with no horizontal side, the projected density is the convolution of two uniform intervals with nonzero projected edge magnitudes r,s, multiplied by its area. Its slope-jump atoms at the four sums of interval endpoints are all integer multiples of one nonzero number A/(rs) (signs +,-,-,+, with coincident coordinates added). After reflection and addition, every slope-jump atom of H_S is still an integer multiple of this one number. Any two nonzero jumps must have rational ratio, contradiction. If the square has horizontal sides, H_S has a positive jump at an outer support endpoint, whereas H_T is continuous; also cannot agree with the nonconstant slopes. This finishes the vertex type.

Conclusion: every relative group of a regular n>=5 to square dissection has neither a bounded orbit (E6.3) nor an invariant affine line (E6.4+E7.2), arbitrary piece count. In particular with three pieces, normalized two generators having only linear parts I and -I with at least one -I are impossible: two half-turns preserve the line connecting centers (same center gives common fixed point), or a half-turn and translation preserve the line through the center parallel to the translation. Two pure reflections also generate a fixed-point group if axes intersect or a line-preserving group if parallel. This leaves mixed glide groups and rotations other than these scoped cases. The new octagon proof is independent of Kish and the external triangle release. It depends only on our E5/E6 and elementary slice formulas, not on polygonal disk topology.

## E7.3. Exclude all-translation three-piece candidates for n=5,6,8; generalization

Normalize first piece map to identity. Suppose all relative maps are translations and at most three pieces. Let V be Q-span of their translation vectors; dim_Q V<=2, no assumption of discrete lattice. This is precisely D28's set quotient C/V with H={I}. The corner orbit condition holds in the actual translation subgroup, hence in V. For odd n>=5 all n source corners belong to one orbit, so all edge differences lie in V. Identify the plane with C, write regular vertices x_j=C+R e^(i phi) zeta_n^j. Consecutive edge differences are nonzero scalar times zeta_n^j, j=0,...,n-1; their Q-span has dimension phi(n). For odd n>=5, the four residues +/-1,+/-2 are distinct units mod n, so phi(n)>=4. Contradiction. This excludes pentagon and all odd n>=5 without a coefficient-field or disk assumption.

For even n>=6 normalize source side 1 and choose an edge horizontal. Let K be the totally real field generated by the source edge directions, contained in the maximal real subfield of Q(zeta_lcm(n,4)); all centered source vertices are in K² by summing unit side vectors and subtracting their mean. Square side s satisfies s²=A_n=(n/4)cot(pi/n) by E5. For n=6 and 8 explicitly K=Q(sqrt3) and Q(sqrt2), A_6=3sqrt3/2, A_8=2(1+sqrt2). They have a negative real conjugate. In general use A25/C29/C30's exact negative-conjugate classification (proved in those pinned notes): all n other than 4,12. A negative conjugate on the area subfield extends to an embedding of the finite totally real K into R; in particular s is irrational, and A_n cannot be a sum of two squares in K. We use no three-piece bilinear field descent, no rational material angle assumption.

D28 endpoint invariant for H=I: at each unoriented line direction, record in the free vector space of point cosets modulo V the signed endpoint sum of all sides, oriented CCW. It is additive by subdivision and internal cancellation, and invariant under translations by V. If a source unoriented side direction is unmatched by the square, only the two opposite source sides contribute. Center source at 0. Let one side endpoints be X,Y (CCW), opposite endpoints -X,-Y (also CCW). The vanishing endpoint sum gives equality of two-element multisets
    {Y+V,-Y+V} = {X+V,-X+V}.
Hence V contains either Y-X or Y+X. Both are in K². Their directions are the tangent and its perpendicular normal; lengths are 1 and cot(pi/n), respectively.

For a hexagon at most one of its three unoriented side directions matches the two perpendicular square directions, so at least two unmatched source directions. Any two different hexagon side directions are neither parallel nor perpendicular. Whichever tangent or normal witness is chosen for each, the two vectors are R-linearly independent, hence Q-linearly independent. For an octagon either none or two of its four unoriented side directions match the square. In the former case choose two unmatched directions not perpendicular. In the latter choose the two unmatched directions (perpendicular). If their witnesses are nonparallel, independent as before; if parallel, one is tangent length 1, the other normal length cot(pi/8)=1+sqrt2, with irrational ratio, so still Q-linearly independent. For all even n>=10, at least n/2-2>=3 unmatched directions, so choose two not perpendicular (at most one perpendicular direction to a fixed one). Thus in each case V contains two Q-independent vectors from K², forcing V subset K² by its rank <=2. This conclusion does not require R-linear independence; the irrational parallel octagon case is permitted.

If the square has an unmatched side direction, repeat the endpoint argument for its two opposite sides. With center C, opposite endpoints 2C-X,2C-Y, it yields either Y-X or Y+X-2C in V. Both have length s, since the square has apothem s/2. Thus s² is the sum of squares of two elements of K, impossible under the negative real embedding. If BOTH square directions match source directions, all its unit outward normals n_0 belong to K². Use D28's signed supporting-line invariant, still H=I: label an oriented normal n_0 with support offset modulo n_0 dot V, take opposite-oriented signed difference, weighted by segment length. Since source side=1 and square side=s irrational, equality at every label forces source and square coefficients separately zero (integer multiples of 1 and s). In particular at a square normal, the two opposite square side supports must coincide modulo n_0 dot V. Their difference is s, so s belongs to n_0 dot V, subset K. Again s²=A_n is impossible. This step is crucial for the aligned octagon; do not infer unmatched square direction merely from unmatched source directions.

Thus all-translation three-piece dissection is impossible for n=5,6,8, and indeed every n>=5 except the area-positive-conjugate exception n=12. For n>=10 the even result depends on the A/C general field arithmetic, while the three priority orders use only the explicit fields (pentagon orbit rank). No external proof used; uses prior D28 exact algebraic boundary invariants and E6 corner orbit. This is a new motion-class exclusion, NOT an unrestricted three-piece theorem. In particular there is no assumption that arbitrary three-piece maps are translations; nonparallel rotations, mixed reflections/glides remain.

## E7.4. Checks and scope

Exact integer regression (round-07-checks.js, run with node or JS runtime): for j=1..32 test the odd saturation equations and root constraints, and local even square-only tree contradiction. In Q(sqrt3) and Q(sqrt2) represent each coordinate by a pair of rational coefficients (scaled by 2); verify all choices of two distinct source tangent/normal directions give Q-independent vectors for hexagon (12) and octagon (24), including parallel irrational-ratio cases. The octagon vertex-axis slope-jump formulas are checked as coefficient pairs; only their irrational ratio is asserted. Output:
{
  "oddSaturationCandidates": 157152,
  "oddAdmissible": 0,
  "evenLocalCases": 24496,
  "translationWitnessPairs": {
    "6": 12,
    "8": 24
  },
  "octagonSlopeJumps": {
    "middle": [
      -4,
      0
    ],
    "center": [
      4,
      -4
    ]
  },
  "bounds": [
    {
      "n": 5,
      "lower": 3
    },
    {
      "n": 6,
      "lower": 3
    },
    {
      "n": 7,
      "lower": 4
    },
    {
      "n": 8,
      "lower": 3
    },
    {
      "n": 9,
      "lower": 4
    },
    {
      "n": 10,
      "lower": 4
    },
    {
      "n": 11,
      "lower": 5
    },
    {
      "n": 12,
      "lower": 4
    },
    {
      "n": 13,
      "lower": 5
    },
    {
      "n": 14,
      "lower": 5
    },
    {
      "n": 15,
      "lower": 6
    },
    {
      "n": 16,
      "lower": 5
    },
    {
      "n": 17,
      "lower": 6
    },
    {
      "n": 18,
      "lower": 6
    },
    {
      "n": 19,
      "lower": 7
    },
    {
      "n": 20,
      "lower": 6
    }
  ]
}
The finite tests are regression aids, not proofs of arbitrary j or actual geometric classification. No external proof code imported; no literature priority claim, no submission. External triangle v1.0.0 and Kish results only known here via integration ledger, not used as premises. Full independent triangle proof, unrestricted pentagon/hexagon/octagon 3-piece exclusions, physical-to-component Lean extraction, upper witness and actual triangle area are still open in E. General lower bound applies to feasible piece counts in disk model, not automatically to disconnected pieces. E7.2/E7.3 use the broader finite polygonal piece model with interior-disjoint covers. Dedicated CI status for ResourceBounds.lean recorded separately in the final audit note/context.

## E7.5. First CI and repair

Dedicated run [47018484353](https://github.com/tara-sooo/math/actions/runs/47018484353), job 143953916859, head 376cf2c9105fc9a29da6572001b7a7650a1fe6ad, emitted 59 axiom reports (49 prior plus 10 new). Nine of ten new declarations had only allowed standard axioms. The single elaboration failure in even_saturated_components_impossible was rewriting beta i in h1 although it occurs only in h2. Two warnings (unnecessarySimpa, unused hJ) also failed strict CI. Final revision separates the rewrites, uses simp at hlt, prefixes the unused binder, and adds resource_minimum_bound for nonempty Nat feasible sets. Actual strict CI outcome must be checked before treating the final file as verified. No mathematical assumptions changed in the other ten declarations.
