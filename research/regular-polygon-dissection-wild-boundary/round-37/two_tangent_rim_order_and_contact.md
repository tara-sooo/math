# Directed beginnings of exclusive rim arcs, and two tangent square poses

This is a necessary-condition lemma in the **actual** three-core triangle/square model. It does not assume finite length, local connectedness, zero-area interfaces, or that the maps preserve orientation. It gives analytic reductions for two of the pose classes in the [two-tangent ledger](two_tangent_directed_edge_ledger.md); the scope of each computational exclusion is recorded there separately.

Let the closed square be Q=[0,1]², write V_i for the three exclusive source vertices, y_i for their target images, W_i=f_i S for their finite target triangle masks, and A'_i for their true closed cores. Write E_i for the open part of the square rim belonging exclusively to i. A tangent landing means that a ray of the transported *source* 60-degree sector is along the square rim. The source length and height are L=2/3^(1/4) and H=3^(1/4).

## 1. A tangent apex orients its entire exclusive region

For a tangent landing at an ordinary square-rim point y_i, E_i is a single nonempty open arc with y_i as an endpoint and with its initial direction given by the tangent ray. In particular y_i itself is not exclusive; no other nonexclusive point of the rim can be passed while continuing on E_i.

In fact the exclusive source assignment at V_i gives a full triangle sector in an open ball there. Its image at y_i gives a true 60-degree sector. A sufficiently short *open*, forward rim interval immediately after y_i is exclusively i: at each point of this interval a full relative half-ball in Q lies in this sector and its interior is the open i-material. The other closed materials are closures of their interiors, so are absent there. The same interval going backwards is absent from even W_i because all its rays point forward on its tangent axis. The 60 degrees cannot fill the square's 180-degree germ, so y_i is nonexclusive by closed coverage. Finally [Round 14, §2, exclusive-locus paragraph](../round-14/finite_contact_ledger.md) makes every nonempty E_i a *single* open rim arc, since the other two closed materials meet. These facts prove the assertion.

In particular, for distinct ordinary tangent landings y_0,y_1 let I_i be the open arc going from y_i to y_(1-i) in the tangent direction at y_i. Then E_i is contained in I_i, and the complement of I_i in the square rim is covered by the **other two true closed cores**. An ordinary rim point at which i is impossible (or where a rival is known to occur) is a further barrier in that same direction. On each source side the two true traces incident to its endpoints are closed prefixes by [the six physical arms, §§1–2](triangle_square_physical_source_arms.md). These directed tests need only positive closed misses or certified occupancies; they are not an assertion that every point of an actual arm is exclusive.

A separate rim test: [Round 14, §2, final paragraph on pair blocks](../round-14/finite_contact_ledger.md) gives the number of components of a nonempty true pair contact P_ij disjoint from the rim as exactly the number of its two named materials which miss the rim. Thus for the two landing labels, **each component of P_01 meets the square rim**, and in particular at least one point of the rim belongs to both closed cores. If the third core meets the rim, each of the three pairs has this property. If it does not, the first two true cores cover the entire rim. This last dichotomy holds even with no tangent landings when formulated as: all three cores meet the rim and all three pairs have rim contacts, or two cores cover the rim. It concerns full closed pair contacts, not the location of individual bad points in those contacts.

## 2. Opposite sides, arrows in opposite physical directions

Normalize y_0=(a,0) pointing right and y_1=(1-b,1) pointing left. Then
$
                 a+b < 1-1/\sqrt3.
$
Indeed the two triangle masks satisfy, respectively,
$
  x-y/\sqrt3\ge a,\qquad x-y/\sqrt3\le 1-b-1/\sqrt3 .
$
They have a true pair contact so the weak inequality is necessary. At equality the supporting lines coincide, are incident to both rim apexes, and the entire common mask is on this common oblique supporting line. Inside the square this line is exactly the segment [y_0,y_1]; the two root points are distinct and all other points of the segment are in the open square (this also holds when a=0 or b=0). Pick any true pair point z. Its inverse in each participating source triangle lies on an original true side incident to the corresponding source vertex, not merely on an extension. By the exact prefix property [y_0,z] and [z,y_1] are both subsets of actual transported true-side frontiers. Their union is a proper square crosscut in the **physical seam**. This contradicts [Round 16, slit cells and crosscuts, §1](../round-16/slit_contact_dynamics.md): no physical seam arc from one true rim root to another has its open part in the host interior, since such an arc together with one rim subarc is a Jordan loop different from the whole true rim. This is a strict exclusion at equality even for z equal to one landing.

## 3. Adjacent sides, both arrows away from the common corner

Normalize y_0=(a,0) pointing right and y_1=(0,c) pointing up, with 0<a,c<1. The closed set
$
  P=Q\cap\{x-y/\sqrt3\le a\}\cap\{y-x/\sqrt3\le c\}
$
belongs to the *third* true closed core. Its relative interior in the open square (with both inequalities strict) is exclusively third. Indeed the first inequality, when strict, excludes W_0, and the second, when strict, excludes W_1. P has nonempty interior, and strict interior points are dense in P: mix any point with a sufficiently small strictly positive diagonal point satisfying both strict inequalities. Closed coverage proves ownership of P. In particular the full axis rectangle [0,a]×[0,c] is in that material, and its open interior is exclusive.

When the two oblique supporting rays meet within Q, their intersection is
$
  p_* = ((3a+\sqrt3\,c)/2,(\sqrt3\,a+3c)/2).
$
The two near rays are segments from y_0,y_1 to p_* (the formulas give positive displacements for a,c>0). If p_* lay in both actual A'_0 and A'_1, both segments would be actual source-side prefixes. When p_* is interior their union is a forbidden proper seam crosscut. When p_* is on the rim but distinct from the two apexes, either one of the two segments already gives such a crosscut unless it lies in the rim; its oblique direction rules that out. Thus p_* is **strictly absent from at least one of the two competing true materials**, in addition to belonging to the closed third material. If the supporting rays meet outside Q, only the clipped polygon conclusion is made. The third target apex may be interior and no regularity of its entire boundary is needed.

The same proof gives a useful local rule in other charts: two actual source-side prefixes whose distinct roots land on the true rim cannot meet while traveling along two interior rays from those roots unless their joined trace avoids a proper crosscut. In particular transverse interior intersections of such rays are forbidden. One must use *actual prefixes*, not the mere intersection of their mask-supporting lines.
