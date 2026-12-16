# Finite branching is tame when triple contacts do not cut bad components

**Conditional paper theorem.** In the regularized three-core problem let \(B_{P,i}\) be the compact closed bad tag of core \(i\) in placement \(P=S,T\), transported by the actual isometry \(f_i\). A physical bad edge is a label-\(i\) edge between corresponding points of \(B_{S,i}\) and \(B_{T,i}\). Put \(D_P=\bigcup_i B_{P,i}\) and \(Q_P=\bigcap_i B_{P,i}\). Every point of \(D_P\) has at least two bad tags by WILD-LOCUS. There are no Jordan curves in any bad tag. The branch sets here are **triple-bad** sets, not all full closed triple contacts.

Assume:

1. \(Q_S,Q_T\) are finite.
2. For every nondegenerate connected component \(C\) of every \(B_{P,i}\), \(C\setminus Q_P\) is connected.
3. Every point of \(Q_P\) belongs to a nondegenerate connected component in each of its three bad tags.

Then every physical bad orbit is finite. There need not be finitely many connected components of any full tag, and the added third branch at \(Q_P\) need not be clopen as in [R12 separated branching](../round-12/separated_branch_language.md). The proof does not bound all affine frames in a physical orbit that contains a branch point.

If there is also no good-owner leakage at the bad loci, every physical **closed-owner** orbit of a bad point is finite, so the finite-physical-orbit conclusions of [R16](../round-16/physical_orbit_collar.md) and [its exterior affine-balance theorem](../round-16/charged_orbit_infinite_bad.md) apply. This added premise is essential to that implication.

## 1. The main partner of an entire nondegenerate component

At any \(x\in C\setminus Q_P\) there is precisely one other bad label. The two possible partner predicates, restricted to \(C\setminus Q_P\), are mutually disjoint, closed there and cover it; hence each is clopen in that subspace. Connectivity gives a single constant partner \(j\). Since \(Q_P\) is finite and \(C\) has no isolated point, \(C\setminus Q_P\) is dense in \(C\). Thus \(C\subset B_{P,j}\).

In fact \(C\) is a whole connected component of that partner tag. The component \(C'\) of \(B_{P,j}\) containing \(C\) is also nondegenerate. Apply the same argument to \(C'\), and use a point of \(C\setminus Q_P\) to identify its constant partner as \(i\). Thus \(C'\subset B_{P,i}\), so \(C'=C\) by maximality. Each whole component, transported to the other placement by its own label, is paired there in the same way. Call these pairings **main switches**. Only at a point of \(Q_P\) can there be an additional switch not prescribed by its entered component.

## 2. Compact hyperspace dynamics, with no bound on the number of components

For \(d>0\), let \(X_d\) be the disjoint union over source labels \(i\) of the compact hyperspaces of subcontinua \(E\subset B_{S,i}\) of diameter at least \(d\), with their tag and the Hausdorff metric. Compactness follows from compactness of the nonempty compact-set hyperspace, passage of connectedness to Hausdorff limits and continuity of diameter. On \(X_d\) take two switches:

* switch in the source, changing \(i\) to its main partner and retaining the physical set \(E\);
* switch in the target, changing \(i\) to its main partner \(j\) there and returning to source coordinates as \(f_j^{-1}f_i E\) with tag \(j\).

They are involutions by §1. Their branches are characterized by closed inclusion predicates \(E\subset B_{S,j}\) and \(f_iE\subset B_{T,j}\). For an input of diameter at least \(d\), exactly one of the two predicates holds at the specified placement: \(E\) lies in one nondegenerate component and cannot be contained in the finite triple set. Hence in each tag the branch domains are disjoint compact sets. There is a uniform positive separation between any two nonempty such domains.

Actual branches are Euclidean isometries, hence preserve Hausdorff distance between inputs in the same branch. Two sufficiently close sets of the same tag therefore have identical forward symbolic itineraries under alternating switches, including the choice of which placement to use first. This follows inductively using the same separation at each step. By compactness only finitely many complete symbolic futures occur in \(X_d\). The successive tails all occur in this finite list (include switch parity); hence each symbolic sequence is eventually periodic.

Let \(H\) be the actual affine map of a period after the initial transient. Its repeated iterates keep the current \(E\) in one bounded closed bad tag. A nonzero translation or glide reflection cannot do so. An irrational rotation would force a full circle in that tag by iterating any point of the nondegenerate \(E\) other than its center. Hence \(H\) has finite affine order. In particular each entire nondegenerate component, entered at any of its points, gives only finitely many actual frames along its main alternating walk, with a uniform bound for entered components of diameter at least \(d\). Reversing the walk has the same proof. This uniformity does not concern entries into components with diameters tending to zero.

## 3. Physical finiteness at the branch points

For any branch point there are finitely many possible initial tag/direction choices, all attached to nondegenerate components by hypothesis 3. Their main walks are finite by §2. Every other switch has a physical vertex in the finite set \(Q_S\sqcup Q_T\). Cut any finite path from a branch point at the last such vertex; the remaining suffix follows a main walk for one of its finitely many entered tags. The finitely many branch vertices and the finitely many principal walks from them therefore contain the full physical orbit. This argument counts distinct physical points, not affine return words through a branch.

For example hypothesis 3 is automatic if every triple-bad point is an **actual non-locally-connected** point of every core containing it in its bad tag. The [R2 boundary-bumping proof](../ROUND-02.md), §4.2, gives a nondegenerate limit continuum containing such a point \(p\) whose part inside the chosen ball consists of actual non-LC points. Applying boundary bumping in a smaller ball gives a nondegenerate subcontinuum through \(p\) in that part. This conclusion need not hold at points belonging only to the **closure** of the non-LC locus. Another sufficient case is that each bad tag has finitely many components: a singleton component would then be isolated in that tag, whereas the same boundary-bumping result makes the closed bad locus perfect. Hypothesis 2 holds, for instance, for dendrite components when the removed branch points are endpoints: each unique joining arc between retained points avoids all endpoints except its own tips.

## 4. Bivalent recurrence and the physical-disk argument

A simple infinite physical bad ray must approach the finite branch set arbitrarily closely. Otherwise its tail stays in compact bad sets at a fixed positive distance from \(Q_S,Q_T\). Every vertex there has just two bad labels. Specify the entering label, so the successor must use the other label. On this compact safe region the two choices of other label are disjoint closed predicates (each requires membership in the corresponding bad tag), giving a uniform positive separation, exactly as in §2 but now for points. For close safe states of the same entering label and placement, isometry of each step keeps the distance fixed and all their future safe itineraries agree. A finite cover and repeating symbolic tails give eventual periodicity, with the actual affine period map. A nonzero translation or glide reflection contradicts boundedness; a finite-order return repeats a physical state. An irrational rotation either has the reference point at its center (already a repeated physical point) or forces a full circle in the closed bad frontier, also impossible. This proves recurrence and uses no perturbation or framed-finiteness claim at a rotation center. If there are no branch vertices, the same proof forbids an infinite ray outright.

The branch points, however, have finite physical bad orbits by §3. About the finitely many positions of any such orbit place small equal-radius disks, disjoint within each placement and clear of every unlisted **bad** tag at their centers. Choose them clear also of the remaining points of the finite set \(Q_S\sqcup Q_T\) not among the center positions in their placements. Along a listed bad edge, the actual motion maps the entire disk onto its mate, preserving the distance to its center. Thus any physical bad path once entering these disks remains in them and keeps that fixed radius from the current center. A path entering at a center stays in the finite center orbit. All other entering paths keep a strictly positive uniform distance from all branch points, both from their current center if it is a branch and from all other branches by the finite clearance. This contradicts the preceding recurrence for a simple infinite ray, which must enter some such disk by finiteness of the branch set. A locally finite graph with an infinite connected component has a simple infinite ray, for example by applying König's lemma to a breadth-first spanning tree. Therefore all physical bad orbits are finite.

This disk argument is why points lying in singleton components away from \(Q_P\) need not be assigned a positive-diameter support in §2. It also explains why finite **physical** orbits at branch vertices suffice, even if their angular return groups are not finite.

## Scope

Connectivity after deletion of \(Q_P\) is a restriction on the bad supports, not a consequence of a finite number of full closed triple components. The singleton-triple same-square obstruction has a good owner at an isolated wild triple, so finite bad graph dynamics there would not imply finite physical closed-owner dynamics. A genuine distinct-host theorem still needs to handle bad components split by triple-bad contacts, infinitely large branch sets or good-owner leakage.
