# Native Round 11 follow-up: lower periods and cyclic boundary surgery

This note adds to [ROUND-11](ROUND-11.md), without changing any earlier files. The base model, placement normalization, exact-component count, and dependency pins are as in that note. Nothing below proves the unrestricted theorem or provides a dissection counterexample.

## 1. Proper-nondiscrete period cutoff is now 1/12

**With unit hexagon side, the proper-nondiscrete regime is impossible for d≥1/12.** R7 already excluded the triangle–square pair, and R10 excluded hexagons with horizontal sides. The original Round 11 closed the nonhorizontal region for d≥1/4; the following eight bands fill the gap from 1/12 to 1/4 using the same physical interval proofs, not a stronger assumption on boundaries.

| n, band 1/n ≤ d < 1/(n-1) | R8 generator | horizontal (R10) | odd vertex-up (R11) | center-only excluded | physical exclusion |
|---:|---:|---:|---:|---:|---:|
| 5 | 67 | 13 | 14 | 13 | 27 |
| 6 | 102 | 17 | 9 | 45 | 31 |
| 7 | 122 | 21 | 21 | 53 | 27 |
| 8 | 151 | 12 | 12 | 96 | 31 |
| 9 | 213 | 26 | 27 | 130 | 30 |
| 10 | 253 | 29 | 15 | 180 | 29 |
| 11 | 280 | 33 | 33 | 193 | 21 |
| 12 | 323 | 18 | 18 | 267 | 20 |
| total | 1,511 | 169 | 149 | 977 | 216 |

Every row has zero remaining geometry and zero remaining box. Raw counts refer to unsigned geometries, not configurations: every real center/shift box and the orientation sign variants must be dealt with separately. The R8 list uses exact arithmetic, and the window predicates are \(p n^2\ge q\) and \(p(n-1)^2<q\) on the representation \(d^2=p/q\).

Reproduce in a fresh output directory, for example:

    python3 round-11/extend_band.py 8 /path/to/empty-output --jobs 4

Repeat for n=5 through 12. [Saved summaries of the executed runs](round-11/verification_period_bands.txt) include the input census, center/physical stage summaries, and all zero terminal counts. The wrapper rejects duplicate geometry inputs, checks that every emitted row is in the original input, checks the actual physical input counts and that every reported residual box is accounted for, and reruns potential residuals with narrower subdivision and extra bands. If a band is not closed, it emits its unresolved boxes and exits 1. No whole-witness claim is based on a timed-out or budget-limited run. All arithmetic bounds and cutoff logic are the same as in ROUND-11.

The remaining proper-nondiscrete regime has \(0<d<1/12\), in addition to R6's explicit positive lower bound and its finite compressed vertical geometries.

## 2. Limits of parent-group and positive-flux relaxations

- [Generic arithmetic density](round-11/generic_arithmetic_density.md) constructs, for **every** R6 generic \((J,Y,k)\), an actual relative group with the entire R8 hexagon normal lattice, the R5 square side and its opposite-side shear, and the parity and determinant constraints. Even retaining the exact opposite-edge interval pairings, the compatible arithmetic shift pairs \((a,b)\) are dense in the plane. So these conditions alone cannot reject any open horizontal shift box. They do not preserve the specified three individual moves under a change of generators and are not sufficient for actual connected pieces.
- [Even vertex-up projected datum](round-11/even_flux_fixture.py) verifies one exact algebraic configuration passing **every** phase of R8 LEVEL-FLUX plus the single-g horizontal overlap in ROUND-11. It has m=2, k=1, d=3/2, hexagon vertical center -1/16, square vertical center 1/32, and effective horizontal g shift -7/16 in units of hexagon side. The code computes all phase breakpoints, proves the flux sign and relevant endpoint inequalities using exact algebraic simplification and rational square-root enclosures, and checks both ends of each nontrivial affine cell. This is not a counterexample: the stronger actual physical certificate in ROUND-11 excludes the geometry. It shows that exact all-phase flux plus only one shift overlap test is not by itself an adequate replacement for that stronger search.

## 3. All-three-wild: removing periodic circuits with rim contacts

An actual three-core witness must have three non-Jordan cores by [the finite cyclic theorem in ROUND-11](round-11/radial_winding_two_wild.md). For no triple bad point in either placement, dense R7 §6 decomposes the actual bad partners into finite circuits. The cutoff proof here strengthens both of the earlier Moore normalization conditions:

- [Rim-only cutoff](round-11/rim_circuit_cutoff.md): a circuit can be removed even if its bad components meet the host rim in arbitrarily many points or intervals, provided that its templates avoid the third closed material in every port. The replacement uses a common two-color cutoff and finitely protected routes in every incident actual material, followed by a local non-LC argument. It does not collapse a noninjective rim fiber.
- [Finite return addendum](round-11/rim_circuit_finite_holonomy.md): a nonidentity finite geometric return causes no additional obstruction. Unfold the circuit for its full finite return order and make the cutoffs and protection invariant. The relative group itself need not be torsion-free.
- [Third-contact restriction](round-11/rim_circuit_third_slots.md): the alternating cyclic identity forces any single third-contact slot (and, more generally, any lone germ not carried by the other host lines) to be polygonally determined locally. Cutoff then applies with the third owners unchanged. At any template bad point in the interior of the common host intersection, an actual third contact forces another one of opposite slot parity. The slots here are counted in the full unfold, not just at distinct physical ports. A further [locally polygonal mask extension](round-11/rim_circuit_local_polygonal.md) permits nonconvex free intersections by repainting only active cutoff components. Thus among remaining no-triple circuits, at one common template point at least two third-slot germs must be genuinely nonpolygonal; there is no longer a requirement that the third contacts lie only on the original host lines.

These are paper-level results dependent on the pinned R1/R2 recovery and D7 finite-itinerary statements, not kernel verification. The topology retains the exact old motions, exact compact covers, interior connectivity, and applies to positive-area boundaries. In the no-triple case, a remaining witness needs a circuit with at least two simultaneous nonpolygonal third-slot germs in common template coordinates. Triple bad points and those third-contact configurations remain open. The period cutoff does not address the full-plane dense relative group.
