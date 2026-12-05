# Follow-up 03: supporting-line invariant and exclusion of every discrete relative group

2026-12-05 JST. Parent 29db4059af25021d5a860650fcd597f7c36f0696.
Use the unchanged Jordan/reflection model and the straight-return/alignment theorem in FOLLOWUP-03-STRAIGHT-RETURN.md. All results in this file avoid residual saturation and finite diagram enumeration.

## 1. Supporting-line length invariant

Recall the finite selected-straight cancellation principle of FOLLOWUP-2026-12-05-GROUP.md §1.2: an interval weight J is antisymmetric on reversal, additive along a line, and det-equivariant under the relative affine group G. Summing over actual selected owner intervals and subdividing at physical shared overlaps cancels the internal twins, and leaves equality of the exterior sums. This uses actual positive boundary orientation and finite selection, not arc length of curved boundaries.

Take the set of oriented affine supporting lines, represented by (L,u) with L an unoriented affine line and u one of its two unit tangent directions. G × {±1} acts by (g,e)(L,u)=(gL,e A_g u), with character χ(g,e)=det(A_g)e. Call an orbit killed if some stabilizer element has character -1. On a non-killed orbit choose a representative and define σ(L,u) as the sign of any transporter from that representative, well-defined by the stabilizer condition. Put σ=0 off that orbit. Then σ(L,-u)=-σ(L,u), σ(gL,A_g u)=det(A_g)σ(L,u). The weight of an interval p→q is its length times σ of its supporting line and oriented unit direction. It obeys the cancellation principle because every subdivision has the same line and directed tangent.

On each non-killed orbit the exterior equality is

    2 sum_(three T sides in orbit) σ = a sum_(four S sides in orbit) σ,

where 2/a is irrational. Both integer sign sums therefore vanish separately. If none of the T oriented lines had killed orbit, an odd number (three) of ±1 contributions could not split into zero-sum groups. Thus at least one actual T side line L has a stabilizer (g,e) with χ=-1. This means:

* det(A_g)=+1, e=-1: A_g=-I, so g is an affine half-turn with its center ON THE SUPPORTING LINE L (since it preserves L);
* det(A_g)=-1, e=+1: the linear reflection fixes the tangent u, and gL=L. An orientation-reversing plane isometry is a reflection or glide reflection; its unique invariant line parallel to the fixed direction is its axis. Thus the actual axis is L, not merely parallel to L.

This strengthens the old direction-only invariant R5 §8 and applies also to nondiscrete groups. A half-turn center on the supporting line is not necessarily in the side segment; the point-return result gives interior centers under its stronger hypotheses.

If the three T unoriented directions lie in distinct H-orbits (including the allowed direction reversal), each T side contributes alone among T sides to its orbit. Therefore each of the three support lines must be killed. This holds for example when H has only rotations on rational T directions and its torsion rotation order is not divisible by 3. A reflection that sends rational directions into a disjoint class cannot identify T sides.

There is a second, endpoint version. Form the signed abelian orbit group on flags (p,L), p∈L, with relations [gp,gL]=det(g)[p,L]. The interval weight [q,L]-[p,L] is additive and det-equivariant. In the pure preserving case or on rational line-direction orbits disjoint from their reflected class, these flag orbits have no orientation-reversing stabilizer and the corresponding group is free abelian. If a T side's direction orbit meets neither any other T side nor any S side, the exterior identity forces its two endpoint flags to be in the same G orbit. Under the preceding pure-rotation-on-rational-directions hypothesis this gives either translation by the side vector or a half-turn about its actual midpoint. This is independent of the side being a single whole leaf. When an orientation-reversing stabilizer exists, keep the signed relations (the corresponding orbit summand may be Z/2); no torsion-free assumption is used in the main length proof.

Additional consequence when the affine translations and linear coefficients are in a conjugation-stable complex field E containing i,h: if two distinct T side lines have half-turn centers in E, both lines are given by equations over E∩R, and their intersection T vertex is in E, hence all T vertices are in E. In the centered algebraic families of the preceding audits all group half-turn centers lie in E because their translation parts do. This gives an actual placement restriction, not merely a direction restriction. In the rational torsion order not divisible by 3 regime of the straight-return theorem, at most one T side direction orbit can meet the S side directions: identifying two distinct T side directions with the two perpendicular S directions would require a rational rotation difference of ±π/3 or ±π/6 modulo π, hence a rotation of order divisible by 3. Each unmatched T side has actual same-side half-turn transfers and therefore an interior center; the same algebraic placement consequence follows. (If reflections exchange rational/irrational directions, apply this argument only to the rational-to-rational preserving subgroup.)

## 2. Periodized area identity for a discrete group

Let G be discrete in the usual Euclidean isometry group topology. Its action is proper on compact sets in the following elementary sense: for compact sets A,B only finitely many g have gA intersect B. The orthogonal parts are in compact O(2), and the intersection condition bounds their translations. A discrete subgroup meets this compact set of isometries finitely, since differences of distinct convergent elements would approach the identity. In particular all sums below are locally finite.

Use the elementary weighted boundary measure identity of R2 / NEW-PROOFS.md §B, necessary here because a Jordan boundary can have positive area. For each piece use w_i=1_int(P_i)+(1/2)1_boundary(P_i). The two-cut incidence makes sum_i w_i=1_T a.e., and the transported weights sum to 1_S a.e. The exceptional outer edges and finitely many triple sites are null. All isometries preserve the weights and Lebesgue measure.

Periodize by G, reindexing each transported weight by its actual piece motion in G. Countability and the local finiteness just proved yield

    sum_(g∈G) 1_T(gx) = sum_(g∈G) 1_S(gx)       a.e.           (O)

A postcomposition of S by any word of G leaves this identity unchanged. Apply the actual straight-return alignment of FOLLOWUP-03-STRAIGHT-RETURN.md §7, so the T and S outer edge directions are all rational angles in the same horizontal frame (indeed the two polygons now share a positive-length outer interval). This alignment uses only the selected skeleton and corner capacity, not the finite residual theorem.

Every orientation-preserving affine isometry with nonidentity linear rotation has a unique center. If its multiplier has infinite order, its powers contain a sequence of nonidentity isometries approaching identity, contrary to discreteness. Hence all relative rotations have finite order. The linear preserving subgroup H^+ is finite: in the uniform-sign two-generator case it is generated by two roots of unity, and in mixed signs by the one relative rotation multiplier (conjugation by a reflection inverts it). If reversing elements exist, their linear multipliers form a single coset of this finite rotation group.

## 3. Separate the preserving and reversing polygon periodizations

If G has no reversing element, or if one (thus every) reflection multiplier is a root of unity, every image of T and S has rational-angle sides. In that case use (O) directly.

Otherwise choose a reversing s∈G with multiplier mu not a root of unity, and let G^+ be the index-two subgroup of preserving isometries. Define the locally finite integer-valued polygonal functions

    F_+(x)=sum_(g∈G^+) (1_T(gx)-1_S(gx)),
    F_-(x)=sum_(g∈G minus G^+) (1_T(gx)-1_S(gx)).

Then F_+ + F_-=0 a.e. by (O), and F_-(x)=F_+(s x) by the right coset identity G minus G^+=G^+s. The boundary segments of polygons in F_+ have rational-angle directions; those in F_- have directions in mu times the rational-angle set. These direction sets are disjoint, even modulo sign, because mu is not a root of unity.

On any bounded open disk (and a small surrounding compact neighborhood) only finitely many polygons contribute. The two functions are constant on each cell of the finite arrangement of their edge lines. Across an open portion of a line carrying a possible F_+ jump, away from the finitely many other line intersections and endpoints, F_- has no jump: its boundary segments are not parallel to that line. Since the sum is zero a.e., the F_+ jump vanishes. This also holds if several F_+ polygons share that same line, by considering their combined jump. Thus all adjacent cells have equal F_+ values; any two generic cells in a disk can be connected by a polygonal path crossing lines transversely away from intersections (choose intermediate points off finitely many bad lines). F_+ is a.e. constant in each disk and hence globally a.e. constant. The relation F_- = F_+ composed with s implies twice that constant is zero. Therefore

    sum_(g∈G^+) 1_T(gx) = sum_(g∈G^+) 1_S(gx)       a.e.       (O+)

No summability or periodicity assertion of this type is made for a nondiscrete group. Separation uses local finiteness of actual polygon images, not the original wild piece boundaries.

## 4. A polygonal matching lemma for locally finite groups

Let J be the discrete subgroup G in the rational-reflection case or G^+ in the split-direction case. We have the a.e. periodization equality for J. All its images of both aligned target polygons have rational-angle sides.

List the finitely many h∈J such that hT intersects S, using compactness/properness. Work modulo polygonal boundary null sets. Initially T_0=T,S_0=S. At the step for h take

    P_h=T_remaining intersect h^{-1}(S_remaining),

remove P_h from the remaining T set, and remove hP_h from the remaining S set. All these sets are finite Boolean combinations of finitely many polygons with rational-angle supporting lines. At each step equality of the residual J-periodizations is preserved by reindexing the subtracted two congruent indicator functions. After all steps no positive-measure remainder can exist: for almost every x in remaining T the periodization equality gives some h with hx in remaining S (the identity contributes on T). This h is in the finite list, and x,hx were still present at its step since the remainders decrease. They would have been matched then, contradiction. Use the same argument starting in remaining S, or equal residual areas. Exceptional null sets can be united over the finitely many steps and countable group. Thus the matching exhausts T,S a.e.

For each P_h, subdivide by all the finitely many actual supporting lines of the polygonal Boolean expression defining it. The occupied two-dimensional open cells are bounded convex polygons; take their closures and ignore null lower-dimensional cells. They give finitely many positive-area polygon cells with rational-angle sides, each transported by h to its partner. Their interiors are disjoint; the unions of closures equal the respective targets because their a.e. covers are dense in the polygon interiors and each cell closure is contained in the closed target. This is a newly constructed finite rational-direction polygonal equidecomposition, potentially with many cells, not a polygonalization of the three original Jordan pieces. No lattice fundamental domain or cuts along potentially irrational lattice directions are needed.

## 5. Projected determinant contradiction

Choose a finite real cyclotomic field K0 containing h=√3 and all sine/cosine entries and direction coordinates used by the finite polygonal matching. Every element of K0 is totally real algebraic; a=3^(1/4) is not (its Eisenstein minimal polynomial X^4-3 has nonreal roots). Choose a K0-linear map ell:R→K0 with ell(1)=1, ell(a)=0 and apply it to both coordinates.

For a positively ordered polygon cycle use the sum of det(P(p),P(q)) over successive vertices. On an actual K0-direction line, projected points are collinear, so this sum is additive under any finite straight subdivision (even projected coincident points). In the cell dissection all internal shared atoms cancel under opposite boundary traversal. Across each congruence, projection commutes with the K0-matrix; translation terms telescope and det sign is canceled by positive traversal reversal for a reflected cell. Thus projected exterior determinant sums of T and S must agree. T remains a translate of the original equilateral triangle, double area 2h; S's edge vectors are a times K0 unit vectors and project to zero, so its sum is zero. Contradiction.

**Discrete-group exclusion theorem.** No three-piece dissection in the original arbitrary Jordan/reflection model has a discrete relative affine group. This includes irrational reflection axes, nontrivial translation lattices, and groups without common centers. It uses neither finite residual saturation, the finite corner graph of curved arcs, nor Half/Anchor/Connected as computational events. The finite polygonal matching in §4 is an existence construction using local finiteness; it is not an enumeration of the original three-piece covers or pairings.

More generally the periodization-to-determinant argument applies to any locally finite discrete group with finite rational-angle rotation subgroup and two rational-direction polygon exteriors, with either rational-angle reflections or a disjoint irrational reflection-direction coset. The three-piece hypothesis here is used to supply the weighted area identity and actual exterior alignment.

## 6. Density of translations in any remaining group

By FOLLOWUP-02 §6 all uniform-sign residual groups have infinite linear rotation subgroup (finite rational rotations give a totally real field), and in mixed signs the linear preserving group is generated by one rotation lambda. The mixed case lambda=1 is excluded by R5 §8's direction condition: with no half-turn, a reflection fixes a T ray, so its multiplier is a root of unity; the relative coefficient field is totally real, contrary to the fourth-root field theorem.

If mixed lambda=-1, the affine group is necessarily discrete. Center the half-turn r(z)=-z and write s(z)=mu conjugate(z)+b. Set c=b+mu conjugate(b) and d=b-mu conjugate(b). These are respectively parallel and perpendicular to the reflection axis, so their integer span L is discrete (including zero-vector cases) and stable under the two linear parts. The corresponding translations are in G since s² and (rs)² are translations by c and -d. Modulo L the generators are involutions with product of order at most two, so commute and generate a finite quotient of size at most four. G is a finite union of cosets of a discrete translation subgroup and is discrete, impossible by §5.

For any remaining G with infinite linear rotation subgroup there is a nonzero translation. Otherwise G→H is injective: in uniform signs commuting rotations must have a common center, and in mixed signs srs^{-1}=r^{-1} as affine maps forces s to preserve r's center (r is a nontrivial rotation). These cases have a common fixed point, excluded by NEW-PROOFS.md §B. If an infinite-order rotation is present, conjugating a nonzero translation by its powers gives a dense set of equal-length translation vectors on a circle. Their closed additive span contains the differences of the entire circle, hence a disk and the whole plane. Thus translations in G are dense in R². The closure is E^+(2) in uniform signs and E(2) in mixed signs (the linear rotation subgroup is dense in SO(2), and translations already fill the plane).

For a remaining mixed group with finite rotation order n>=3, its translation subgroup has finite index; if that subgroup were discrete, G would be discrete, impossible. A nondiscrete additive subgroup of R² has a line in its closure: take nonzero vectors tending to zero with normalized directions tending to u, and integer multiples approaching any real multiple of u. Conjugation by the order-n rotation gives a second nonparallel line, so the closure is all translations. Its full closure is R² semidirect H. The preceding field/direction conditions also force n even (otherwise the reflection multiplier is a root of unity if a T ray is fixed, contradicting the field condition). Thus the finite-rotation remaining mixed case has even n>=4 and dense translations, not a lattice or a line action.

These are necessary group-closure restrictions; density does not itself contradict a dissection, because actual orbit equality is not equality under the closure for discontinuous flag invariants.
