# Follow-up 08: exact corner-component count and actual polygonality

2026-12-06 JST. Parent independent audit e2b309c7c203c38eaf4a4e0163fff72b0b285cf3.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139.

## Result and prerequisites

Under the residual regime established in FOLLOWUP-05 through FOLLOWUP-07, all three original hypothetical pieces are actual polygons. There is exactly one unicyclic component of the synchronized corner graph; its cycle is the only possible support of angles outside the rational pi/6 grid. This is a conditional structural reduction, not yet the exclusion of the remaining order-twelve mixed-sign glide group. It uses the prior finite residual theorem, actual arc diagram and synchronization, rank exclusion, genus-one reduction and the two nontrivial endpoint holonomies. No polygonal approximation, model enumeration, external polygonal impossibility theorem, or new computational checker is used.

## 1. Count all tree components, not just the visible ones

Use the full synchronized actual corner graph D' of FOLLOWUP-04-SYNCHRONIZED.md. At each physical site there is one graph vertex, with an edge for each retained intrinsic corner occurrence joining its T site to its S site. Every site has degree one, two, or three. All corners of the finite retained partition are included, including angle-pi corners introduced by synchronization. All three T tips are unsplit, and the degree-one vertices are exactly those tips, the unsplit S tips, and the added flat exterior cuts.

Let j_T,j_S be the true exterior junction counts, s the number of split S tips, k the total added exterior cuts, L the total degree-one count, D the total degree-three count, m the number of exterior return pairs, c the number of exterior endpoint classes. The previous results give

    L = 7-s+k,
    D = 8-j_T-j_S,
    2m = 7+j_T+j_S-s+k,
    c = m-2.

The first three identities use only the actual port budgets and the synchronized outer intervals; the last is the genus-one condition. All components of D' are trees or unicyclic by FOLLOWUP-05-RANK-AND-PLANAR.md. For a connected component H with l leaves and d degree-three vertices, l-d=2 for a tree and l-d=0 for a unicyclic component. Thus the TOTAL number t of tree components is

    2t = L-D = j_T+j_S-1-s+k = 2m-8,
    t = m-4.                                             (1)

In particular no tree component is invisible on the exterior: it has at least two degree-one sites, all of which are exterior vertices.

## 2. Saturate the exterior endpoint classes

The actual ribbon neighborhood of a tree is a disk, with exactly one boundary circuit. The actual boundary circuits of the component neighborhoods are either exterior endpoint classes or closed internal slot circuits (FOLLOWUP-04-SYNCHRONIZED.md §3). The tree has an exterior vertex by §1, hence its unique circuit is an exterior endpoint class. Every exterior endpoint class belongs to just one component. Consequently all t trees supply precisely t distinct exterior endpoint classes.

The two nonidentity rotational holonomies belong to the same unicyclic component H_* by FOLLOWUP-06-GENUS-ONE.md, and its actual ribbon neighborhood is an annulus with precisely those two exterior endpoint classes by the holonomy/ribbon lemma of FOLLOWUP-06-PLANAR.md. Thus H_* contributes two additional distinct exterior endpoint classes.

Their total is

    t+2 = m-2 = c.                                      (2)

Every exterior endpoint class has now been accounted for. Define a component to be visible if it contains an exterior endpoint class. Exactly the t trees and H_* are visible, and every boundary circuit of each of these components is an exterior circuit. Every other component is unicyclic and invisible, and all its boundary circuits are closed internal slot circuits. The argument does not presume such invisible components do not exist.

## 3. Propagate visibility along the actual owner boundary

In the synchronized full retained diagram every arc has a whole congruent copy and every internal arc has a whole shared twin. This includes the W residual arcs and the subdivided selected straight arcs. As in R5, the finite occurrence graph with alternating C/I involutions has two types of connected components: paths with two exterior leaves, and closed cycles with no leaves. An endpoint slot can follow the same path or cycle, transporting its actual endpoint through C/I. There are no unmatched internal run leaves after synchronization.

If an occurrence belongs to an exterior-to-exterior path, both its slots lie on exterior endpoint circuits: follow either slot along the path to an exterior endpoint; the local switch through the exterior gap is part of that exterior circuit. Both slots are therefore in visible D' components. Conversely if an occurrence belongs to a closed occurrence cycle, both endpoint slots lie on closed internal slot circuits (the underlying orbit may exchange the two slots, in which case go around twice). By (2), neither slot can lie in a visible component, since such a component has only exterior circuits. Both slots then lie in invisible components.

It follows that visibility of the corner component is constant between the two slots of every retained arc occurrence. At an intrinsic retained corner, the two slots of the adjacent arcs belong to the same physical corner site in a placement, hence to the same D' component. Propagate this equivalence around each owner's SINGLE finite cyclic boundary partition, and across actual congruence. Every original owner contains its own sole T tip with incident exterior arc. Thus every retained arc of every owner has visible endpoint slots. Every actual corner edge is incident to such slots, so there is no invisible D' component.

We have proved simultaneously:

    Every retained arc belongs to an exterior-to-exterior occurrence path.
    D' consists of exactly m-4 trees and one unicyclic component H_*.
    There is no closed internal slot circuit and no closed occurrence cycle. (3)

The W residual arcs are whole-matched to W arcs in both placements, disjoint from the selected straight skeleton. A W occurrence cannot belong to an exterior-to-exterior path because exterior leaves are all selected straight arcs. If any W arc existed, its occurrence component would be a closed cycle, contradicting (3). Therefore W is empty. The entire actual boundary of each original Jordan disk is the finite concatenation of its retained straight subsegments. It is a simple closed polygonal curve, and the original disk is its bounded closed Jordan region. In particular this is actual polygonality of the hypothetical pieces, not an approximation or a replacement construction. The positive-measure-boundary possibility has been ruled out in this residual regime, not assumed away at the start.

## 4. All non-grid corner angles lie on the single cycle

Orient every D' edge from its T site to its S site and put weight (theta-pi)/(pi/6) on the actual intrinsic corner, where theta is its first-exit sector angle (now a real polygonal angle). The incidence equations at the sites have integer right-hand sides: every complete local link has total wedge 2pi for an interior site, pi for an open-side exterior site, pi/3 for a T tip, or pi/2 for an S tip; subtract one pi for each incident retained corner. The change of sign on the S vertices turns these equations into a directed incidence balance.

If an edge is a bridge, summing the balance equations on one side of the bridge gives its weight as a signed integer. All edges of the tree components and every edge off the unique simple cycle of H_* are bridges. Along that cycle the incidence equations force successive signed weights to differ by integers (equivalently, in the fixed T-to-S edge orientation, consecutive weights sum to an integer after the bridge contributions are subtracted). If one cycle weight is an integer all are; otherwise none is. Thus any non-grid sector is on that unique cycle, and if there is one, every edge of the cycle is non-grid.

In the remaining mixed-sign order-twelve family, use the prior alignment by a preserving exterior return word. Its effect is to place all exterior unit rays in the group U_12 of twelfth roots of unity. The preserving relative rotations lie in U_12, and the reversing relative linear parts act by z -> lambda^j mu conjugate(z), where mu is outside E0=Q(zeta_12) (FOLLOWUP-03-SPLIT-FIELD.md, FOLLOWUP-07-ANNULUS-COHOMOLOGY.md). Every straight retained arc is on an exterior-return path by (3); transporting its chord direction along that path shows its unit rays are in the disjoint two sets U_12 and mu U_12. Two actual straight germs have an angle in the pi/6 grid exactly when their rays lie in the same one of these sets. If every corner angle were on the grid, propagation through the connected raw planar seam incidence graph from the rational exterior directions would put every physical germ in U_12 in both placements, and a reversing motion would take a T tip germ to a germ outside U_12, a contradiction. Therefore all cycle edges of H_* and only those edges represent corners with different direction classes on the two incident germs.

In particular the residual diagram has one cycle supporting all non-grid angles, no curved internal arcs, no invisible corner components, and no closed edge-matching orbits. This is a more restrictive polygonal problem than the unrestricted polygonal dissection lower bound.

## 5. What remains

The complementary-annulus and singleton restrictions of FOLLOWUP-07 are unchanged. The mixed-area identity Q-ref in FOLLOWUP-04-SYNCHRONIZED.md and the exact field E0(a) remain necessary. The last mixed-sign family has not yet been contradicted directly. In particular polygonality is not itself an enumeration-free contradiction: the existing polygonal lower-bound route may involve a separate finite verification. The new structural reduction makes that external route available if one wants it, but no use of it is made here.

The next specific question is whether the single non-grid cycle with every other angle on the pi/6 grid, all arcs on exterior-return paths, and the half-turn singleton constraints is incompatible with the seven exterior side-length equations and the actual Euclidean closure/containment of the three polygonal pieces. No new full elimination of the remaining singleton configurations or mixed-area identity is established in this note. No Lean implementation, kernel verification, finite enumeration, or literature-priority search was performed.
