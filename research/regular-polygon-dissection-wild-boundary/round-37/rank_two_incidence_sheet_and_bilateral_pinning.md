# Bilateral rim forcing pins an isometry: a whole rank-two comparison family for triangle–square

This is a local, exact strengthening of [the two-point Hall control](triangle_square_all_two_point_hall_is_insufficient.md). We study the graph of the three *available* isometries on physical points, not the existence of connected pieces. The pinning argument applies independently to other pairs of hosts.

## 1. Bilateral pinning

Let P,Q be convex polygons with finitely many movers fᵢ. At a reference pose suppose p and q=f₀(p) are ordinary true-side points of P and Q; mover 0 identifies the supporting lines and inward half-planes. Suppose further that, for every j≠0, fⱼ(p) is strictly outside Q and fⱼ⁻¹(q) is strictly outside P.

At every sufficiently close pose, two-way solid coverage already **forces exact coincidence of the same supporting lines and inward half-planes**. The new image of p may move along the target side. To see this, choose a small ball about p crossing the source boundary, and a larger one-side chart about q. Shrink both so that for nearby poses all the other maps/inverses remain excluded on the respective neighborhoods and the former ball is carried inside the latter. On the former ball P and f₀⁻¹(Q) coincide: a source-only sliver has no image, and a target-only sliver no preimage. Identical half-plane sections of a ball meeting the first line in its interior have identical boundary lines and inward normals. The same proof works with coverage almost everywhere, since either asymmetric open sliver would have positive area. No rank-two test, piece regularity or rim-order assumption is used.

For the reference triangle–square [control](triangle_square_all_two_point_hall_is_insufficient.md) take q=(1,1/2) and p=f₀⁻¹(q). Both roots are in the relative interiors of the named sides. At both sites each of the other two movers misses its required host by more than 1/20 (fixed exact check below). In the coordinates fᵢ(z)=Yᵢ+Uᵢ(z−Vᵢ), for nearby maps this locks exactly two independent real parameters: U₀ has its reference value and the x-coordinate of Y₀ is 1. Thus the true side V₀V₁ must map onto the *support* of the square's right side; equality of the full side lengths is neither meant nor possible.

## 2. All closed one- and two-point Hall tests pass on the incidence surface

Let D fix the three reference orthogonal matrices and the x-coordinate of Y₀, and vary (Y₀)ᵧ, (Y₁)ₓ, (Y₁)ᵧ, (Y₂)ₓ, (Y₂)ᵧ independently by all amounts from −1/10000 to +1/10000 about their reference values. There is a relatively open neighborhood of this **entire closed five-dimensional box** in the seven-dimensional incidence surface on which *all* one- and two-point Hall tests of the closed physical graph pass in both directions. This includes cases in which different labels identify a point; the argument is not restricted to generic distinct sites.

Use the 1,648 complete weak/strict rejection patterns in [the preceding note, §2](triangle_square_all_two_point_hall_is_insufficient.md). Each row at root x in a compact host can, after one fixed positive rescaling, be written

    aⱼ·x + bⱼ + Σₜ cⱼₜ sₜ ≥ 0       or       > 0.

At the fixed angles the coefficients are exact in the ordered field Q(3^(1/4)); the five displacements sₜ do not change the normals. For positive weights λⱼ with Σⱼ λⱼ aⱼ=0, the following quantity is an upper bound for the sum of their constants throughout D:

    M = Σⱼ λⱼ bⱼ + (1/10000) Σₜ |Σⱼ λⱼ cⱼₜ|.

If M<0, even the fully closed relaxation is impossible. If M=0, one strict row of positive weight is enough. The verifier tests supports of size one (zero row), two (opposite parallel directions), or three (signed two-by-two determinants). Soundness needs only the affirmative certificate actually found for each case.

The [verifier](check_triangle_square_rank_two_incidence_sheet.py) finds a strictly negative M for **1,642** of the 1,648 systems, including *every* two-point rejection pattern on both hosts. The six others (four forward, two reverse) all have a simpler exact obstruction: the required host row ≥0 and the opposite strict >0 row of missing label 0 on the same support. Both normalized rows are checked to be exactly opposite, independent of the five displacements and the other two movers. They stay so whenever U₀ and (Y₀)ₓ retain their locked values.

The 1,642 systems with strict negative certificates cannot acquire even weak solutions arbitrarily near D. Otherwise take a sequence of witnesses; compactness of D and of their host gives a subsequence limiting to a weak solution at a pose in D, by continuity of the original rows. Finitely many systems yield one neighborhood for all. This allows the two remaining rotations to vary independently in nonempty open ranges. No numerical radius for those two angular intervals is claimed.

## 3. Rank three still fails on the whole family

Use the physical square root (47/100,24/100), its two triangle images by the actual inverses of labels 2 and 0, and their two other square centers via label 1. All the center membership/exclusion and pair-disjointness inequalities hold at the reference even with radius 3/50 (exact test). On D the center error along any of the required chains of at most three maps is below 6/10000, since each mover/inverse changes at each point by at most √2/10000. Pair distances lose at most twice that error. Thus on all of D the original radius 1/20 works with strict slack, and it continues to work in a relatively open neighborhood of D. Three disjoint open square disks can reach just two interior disjoint triangle disks, with area shortfall π/400. Their centers after the first root are pose-dependent, as required. No fractional allocation exists anywhere in this family.

In summary, on some **nine-dimensional open neighborhood of the reference**, the two-way solid-cover locus and the locus of all closed one- and two-point Hall tests are exactly the *same seven-dimensional supporting-line incidence surface*. The rank-three pass locus there is empty. This neither classifies all three-interior-tip placements nor proves that rank three suffices across all triangle–square poses. It is a reason to use bilateral forced boundary sites to lower the dimension before chasing two-point tests.

### Reproduction

Place the base checker `check_triangle_square_two_point_hall_control.py` from `501cc2a3d14c056237ca672003fce3faa868e835` next to `check_triangle_square_rank_two_incidence_sheet.py` from `8a2c15bc6d1fe8a90e557bdadeb90b29831f89d6` and run the latter with Python 3, standard library only. The checker derives the rows at the nominal and at each unit coordinate displacement, asserts that the normals are unchanged, and checks integer-normalized exact algebraic certificates, coincidence equalities, and the two explicit matched-side identities.

```text
PASS: 1642 strictly blocked closed systems over translation box; 6 exact opposite-side blockers.
PASS: bilateral unique-side ball and strict reverse 3-to-2 radius 3/50 at nominal frame.
```
