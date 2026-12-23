# True hinges, a quarter-turn ledger on actual finite bad components, and the end directions of the pure-tripod arc

The following are necessary conditions for hypothetical regularized three-core dissections of the equilateral triangle and the equal-area square, in all poses, including reflections. In particular no polygonal walls, null boundaries, existence of angular densities at arbitrary sites, or finiteness of full physical components are assumed. The counting of forced hinges and the formulation of the quantitative quarter-turn test are joint with the independent auditor.

## 1. Finite genuine branching forces exact hinges

Put \(K_H=\bigcap_{i=1}^3 A_i^H\), \(Z_H=\bigcap_{i=1}^3 B_i^H\) in either tag \(H\). Both true triples are nonempty connected and interior. Suppose for this section that neither \(Z_H\) contains a nondegenerate continuum. Then they are both finite, and [R35](../round-35/finite_triple_cycles.md) says that all actual bad-only graph components are finite. By the [single good colour theorem](triple_arc_good_colour_and_inaccessible_pair_impression.md), every nondegenerate \(K_H\) is a Jordan arc, one fixed good label on its whole relative interior, triply bad sites only possibly at its two ends. It need not be a polygonal arc. [R34](../round-34/no_triple_bad_normalization.md) rules out \(Z_S=Z_T=\varnothing\).

First suppose both \(K_H\) are nondegenerate. Write \(z=|Z_S|+|Z_T|\). Counting odd degrees in the finite bad-only components through these finitely many branch sites gives even \(z\): every degree is two or three, also with parallel labelled edges. Thus \(z=2\) or \(4\). By the [triangle-tip first-arrival theorem](triangle_tip_first_triples_and_corner_scattering.md), each of the three exclusive tips reaches, in finitely many actual steps, a true triple with a good incoming material and an exact polygonal material sector. The arriving sites are distinct: two paths arriving at one physical site would come by different labels, whereas a nondegenerate triple component has at most one good owner at the site. At most \(4-z\) of the arrivals can use good ends of the two arcs. Thus at least
\[
                       z-1
\]
arrivals are **different interior hinges**. At each such point both local half-arms of the true triple are positive-length straight segments. They are not parallel: the interior angle of the arriving material is \(30^\circ\) modulo \(90^\circ\) on the triangular tag, and \(60^\circ\) modulo \(90^\circ\) on the square tag. The smaller opening of either pair of rays is in \(\{30^\circ,60^\circ,120^\circ,150^\circ\}\). These are bona fide bends in the physical triple, not just an angular sector of a material touching the triple from outside.

In particular if **both true triples are nondegenerate straight segments**, a hypothetical witness necessarily has a nondegenerate straight segment of simultaneous three-material closed badness. Indeed the finite-\(Z\) alternative just proved is then impossible, and any nondegenerate continuum of the contrary alternative contained in a segment is itself a segment. This does not presume that a general true triple is a segment or even path connected.

If just one true triple is a singleton and \(t\) of the three first arrivals use it, let \(z_*\) be the number of triply bad points on the opposite nondegenerate arc. The number of bona fide interior hinges on that arc is at least \(\max(0,1-t+z_*)\). If \(t>0\), the singleton has a good arrival, so is not in \(Z\); evenness and nonemptiness then give \(z_*=2\). All \(3-t\) arrivals on the arc are actual hinges. If \(t=3\), this makes no such hinge claim; §3 deals separately with the possible pure tripod.

## 2. A componentwise angular identity without boundary-area hypotheses

Now fix the **triangle as \(S\)** and square as \(T\). Let \(C\) be *any finite actual bad-only component*. No other bad component has to be finite in this section. An incidence at an \(S\)-site is precisely a central bad edge if the corresponding named material is bad there; such an edge transports to a bad incidence at its \(T\)-site. Besides its two or three bad incidences, a site can support at most one other owner, which if present is the good third slot of a genuine triple. Let \(G_S(C),G_T(C)\) be these single extra slots. We do not count a true singleton with no incident bad labels.

Take any [true-core-supported area splitting](../ROUND-08.md#21-core-supported-allocation) \(\mu_i\) in \(S\) and \((f_i)_*\mu_i\) in \(T\). Thus the tag sums are area on the hosts, the measure of each label is supported on its true closed core and equals area on its open interior. For \(x\in G_H(C)\) write
\[
       m_x(r)=\frac{\hbox{mass of the good third label in }B(x,r)}
                       {\pi r^2}\in[0,1].
\]
Choose \(r>0\) sufficiently small simultaneously for the finite \(C\): balls distinct within each tag are disjoint, all centrally absent labels miss their balls, and the true polygon sectors are exact. Let \(d_H(x)\) denote the true sector angle at a site divided by \(2\pi\) (interior one, ordinary side \(1/2\), square corner \(1/4\)). The masses of all bad edges cancel **edge by edge**, since each prescribed motion maps a whole centered ball to its mate. Consequently for every such positive \(r\),
\[
 \sum_{x\in G_S(C)}m_x(r)-\sum_{y\in G_T(C)}m_y(r)
    =\sum_{x\in C_S}d_S(x)-\sum_{y\in C_T}d_T(y)
    \quad\in\tfrac14\mathbb Z.                                      \tag{1}
\]
No triangle corner occurs in the right sum: each true tip is owned by just its one material (two tips are farther apart than the square diameter), whereas every bad site is at least doubly bad. All other true host sectors have quarter-integral normalized area. Formula (1) is exact even if good Jordan boundaries have positive area. It neither requires a limiting density nor assumes that any incident edge has positive limiting mass.

At a true triple with an exactly straight-sided good sector of angle \(\gamma\), its normalized weight is exactly \(\gamma/(2\pi)\) for every sufficiently small \(r\), since only the two bounding rays are ambiguous for this label. Thus each distinct triangular-tip first arrival on a **nondegenerate** true triple in \(C\) contributes \(+1/12\bmod\tfrac14\mathbb Z\) to the left side of (1): the angle is \(30^\circ\bmod90^\circ\) in \(S\), and the signed negative of \(60^\circ\bmod90^\circ\) in \(T\). Other boundary angles are not being assigned this value.

In particular if exactly one or two of the three tip arrivals occur in \(C\), all these being distinct good-third slots, the other good-third slots \(D\) in that component obey
\[
             \sum_{q\in D}\operatorname{dist}
                     \big(m_q(r),\tfrac14\mathbb Z\big)\ \ge\ 1/12      \tag{2}
\]
at every sufficiently small radius. Indeed the signed sum of their values must cancel \(1/12\) or \(2/12\) modulo \(1/4\), both at distance \(1/12\) from that subgroup, and the distance to an additive subgroup is subadditive. There must be at least one more actual good-third site in \(C\), and for a fixed such site the limsup of this distance at zero is at least \(1/(12|D|)\) by finiteness. When both triples are nondegenerate and all three arrivals have finite bad-only components, either all three belong to the **same bad-only component** or an additional true triple slot in an arrival component cannot even have limiting good-third weight in \(\frac14\mathbb Z\) for the chosen splitting. Quarter-turn sectors and ordinary smooth straight-wall half-disks cannot be that slot. This is not an inference that the good frontier necessarily has a corner there: a missing or nonquarter density is allowed.

## 3. Pure tripod: opposite terminal directions are parallel or perpendicular

In this section \(S_0\) denotes the *singleton* tag and \(T_0\) the *arc* tag, regardless of which is the triangle. Assume the pure tripod of the first-arrival theorem, and no straight simultaneous triple closed-bad interval anywhere. By the [finite-orbit singleton alternative](finite_polygonal_triple_forces_straight_bad_or_bilateral_trees.md), [bilateral length transfer](singleton_triple_straight_tree_and_bad_rim_flux.md), and the [one-arc theorem](triple_arc_good_colour_and_inaccessible_pair_impression.md), \(K_{S_0}\) is the all-good singleton of finite full orbit, and \(K_{T_0}\) is a finite polygonal Jordan arc whose two ends are exactly its triply bad points. Every physical bad-only component is finite. One good label \(i\) is good on the entire relative interior of \(K_{T_0}\), filling the same signed bank throughout. Neither extra label nor regularity has been imposed as an input.

Orient this arc so that its good side is to the left. For an internal point \(y\) let \(\gamma_y\) be the interior angle of the good material at its local polygonal wall, taking \(\gamma_y=180^\circ\) on a straight portion. Because the *entire* local wall agrees with the two half-arms at every relative interior point, this is an actual exact planar sector, even for reflex \(\gamma_y\). All extra good slots in any bad-only component are of this form in \(T_0\); there are none in \(S_0\), including at its all-good singleton (which has no bad edge). Define \(\kappa_y=180^\circ-\gamma_y\), the signed turn at the bend. Let \(b_Q(C)\) count the actual true square corners in that bad component. At such a corner there are two bad owners; the true triple is interior, so there are not three. Other geometric shared square corners with two *good* owners are **not** counted.

The ball identity (1), equivalently with the tags interchanged, gives locally
\[
       \sum_{y\in C\cap \operatorname{relint}K_{T_0}}\kappa_y
                       \equiv 90^\circ b_Q(C)\pmod{180^\circ}.          \tag{3}
\]
Indeed in unnormalized degrees the sum of the extra \(T_0\) sectors is the sum of the \(T_0\) host sectors minus the \(S_0\) host sectors. Reduce modulo \(180^\circ\), discard all disk and ordinary half-disk sectors, and use that no true triangular tip is bad. A square corner contributes \(90^\circ\) regardless of the tag sign modulo \(180^\circ\); replacing \(\sum\gamma\) by \(\sum\kappa\) also changes at most that sign. This coefficient is a count of actual sites, not of frames in a stabilizer.

In particular **each bend whose turn is not a multiple of \(90^\circ\) requires another nonquarter-turn bend in the very same finite physical bad-only component.** Summing (3) over the finitely many components containing polygonal bends or bad true square corners gives
\[
 \arg(t_{\rm last})-\arg(t_{\rm first})
     \equiv 90^\circ \cdot\#\{\text{bad shared true square corners}\}
                                      \pmod {180^\circ}.                \tag{4}
\]
Here the oriented terminal tangent vectors are in the order of traversal; the usual signed turns telescope modulo \(360^\circ\), which suffices. Consequently the two end supports of the arc are **parallel** when the displayed corner count is even, **perpendicular** when it is odd. Arbitrary relative rotations and glides are permitted. More generally, when both true triples are nondegenerate finite polygonal arcs with all four ends triply bad, the same proof gives the *difference* of their net turns (each traversed with its good material on its left) congruent to the right side of (4) modulo \(180^\circ\). Polygonality of an arc alone is not substituted for knowledge of the missing good half-arm at a good endpoint.

## 4. Actual right-angle launches at the square

Remain in the pure-tripod finite-bad branch of §3. Let \(e\) be the number of exclusive true square corners, at least two, \(s\) the number of singleton pair-switch intervals on the three true triangular sides, and \(t\) the number of exclusive square corners whose first subsequent full triple is on \(K_{T_0}\). Then
\[
          e-t\ \text{is even},\qquad (e-t)/2\le s ,
\]
and the \(t\) arrivals give at least \(t\) **distinct internal right-angle bends** of the arc (good opening \(90^\circ\) or \(270^\circ\)).

To check the hypotheses of the earlier [square first-terminal proof](triangle_tip_first_triples_and_corner_scattering.md#4-the-true-square-corners-impose-additional-real-switches-when-there-is-no-straight-triple), take the genuinely exclusive square vertex, which launches a \(90^\circ\) filled sector along its unique edge. Strict bivalent interior switches complement the opening; at an ordinary bivalent true rim only the \(90^\circ\) incoming wedge fits, leaving exactly a \(90^\circ\) second wedge and real exclusive true-rim germs. A bivalent true square corner cannot hold a \(90^\circ\) incoming wedge and another positive material there. A triangular true vertex accepts neither \(90^\circ\) nor \(270^\circ\). The layer-return argument from the named exclusive rim germs ensures a finite next true terminal each time; successive bivalent rim visits are genuine, distinct, and from the finite set of singleton switches. The path therefore finishes at another exclusive square corner or at a full triple. It cannot enter the already exhausted finite pure tripod or its three triangular leaves.

In the former case the two leaves constitute one full bivalent path. Before any bivalent rim visit, its arriving angle is \(90^\circ\) on the triangle and \(270^\circ\) on the square, because the only switches were at interior complementary sectors. It must visit an ordinary bivalent triangular rim site before it can reach another square corner. There its positive exclusive half-arms are on the two different colors, so this is a singleton actual pair-switch interval of that true triangle side. Distinct paired leaf paths cannot share such a site. In the latter case the receiving good label on the arc is unique, and the arc ends are triply bad, so this is an actual internal bend with the indicated exact opening. Different leaf paths cannot reach the same point by the same last label (bivalent reverse uniqueness), nor by different last labels (only one good owner). This accounts for all \(e\) launches.

If all three triangular true side overlaps are nondegenerate, there must therefore be at least two actual right-angle bends. If the opposite arc is a *single straight segment*, \(e\) is even, \(s\ge e/2\), and the number of bad shared true square corners is even by (4). These are additional necessary conditions; neither straight segments in general nor the finite-junction pure-tripod branch has been excluded. No Lean verification is claimed.