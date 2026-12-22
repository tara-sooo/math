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
They have a true pair contact so the weak inequality is necessary. At equality the supporting lines coincide, are incident to both rim apexes, and the entire common mask is on this common oblique supporting line. Inside the square this line is exactly the segment [y_0,y_1]; the two root points are distinct and all other points of the segment are in the open square (this also holds when a=0 or b=0). Pick any true pair point z. Its inverse in each participating source triangle lies on an original true side incident to the corresponding source vertex, not merely on an extension. By the exact prefix property [y_0,z] and [z,y_1] are both subsets of actual transported true-side frontiers. Their union is a proper square crosscut in the **physical seam**. This contradicts [Round 16, slit cells and crosscuts, §1](../round-16/slit_contact_dynamics.md): no physical seam arc from one true rim root to another has its open part in the host interior, because it cuts the host into two Jordan cells, both containing a material interior, so one cell contains a sole connected material interior and its closure would be a Jordan core. This invokes the full-seam *crosscut* statement, not a claim about arbitrary loops meeting the rim tangentially. This is a strict exclusion at equality even for z equal to one landing.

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


## 4. In the opposite-arrow chart, a *tangent* label holds a prescribed elbow

Continue with §2, both y₀=(a,0) and y₁=(1−b,1) in the relative interiors of their sides. Name the square corners A=(0,0), B=(1,0), C=(1,1), D=(0,1). Then either label 0 holds the whole east side BC exclusively, or label 1 holds the whole west side DA exclusively (or both). In the former case the entire boundary chain y₀–B–C, except y₀, is exclusive to 0; in the latter the corresponding y₁–D–A chain, except y₁, is exclusive to 1. The exclusive arc extends slightly beyond the last corner. The endpoint of the incident source trace along the winning tangent is therefore *exactly known*, not only bounded.

**Proof.** Label 0 misses the west side altogether and label 1 misses the east side, by their fixed cone directions and the ordinary-apex assumption. Label 2 cannot own both endpoints of a horizontal side. For example if it owned A and B, it would own neither C nor D by the square non-opposite theorem (including its finite-cutoff clause if its own apex were one of these corners). Hence C would belong to 0 and D to 1. Both other materials then have a mark on the opposite open arc outside the A,B domino, so the [four-point gap lemma, §1](actual_square_rim_dominoes.md) makes the whole bottom side a subset of 2. This contradicts the exclusive forward interval at y₀. The top case is the same with the roles interchanged. Together with the diagonal prohibition, this shows that the set of true corners in 2 (possibly empty) lies on a single vertical side. The opposite vertical side has both endpoints exclusive to the only geometrically possible fixed tangent label. The same exclusive-domino lemma makes the whole intervening side exclusive, and exclusive endpoints have full relative collars by closedness. Section 1 identifies the preceding exclusive arc all the way back to the corresponding tangent apex.

By exchanging the two source tips and applying a target half-turn, one may thus normalize 0 as a winner on the east side. The entire determinant and angle ranges are retained in this normalization. In source units the true side ray mapping to the bottom tangent runs exactly $1-a$ from $V_0$ before reaching $w=f_0^{-1}B$. All preceding open points on that side are exclusive to 0 in the source too: the square half-ball in the material pulls back to the correctly oriented host half-ball. After $w$ the ray is outside the inverse square, so it misses 0. Since this is an incident true source side, the other endpoint label owns $w$ and the whole continuation to its own source tip, by the closed two-prefix theorem. It cannot own an earlier point on the open exclusive 0-prefix. At $w$, material 0 has the exact square-corner 90-degree germ inside the straight source half-plane; there is no inference here that the same rival must fill the complementary quadrant without a separate exclusion of the last label.

## 5. If the two winning-chart tangencies are reciprocal on their source side

In the above 0-winning normalization, suppose the two physical tangent rays are the images from opposite ends of the **same** true triangle side $V_0V_1$. (In the fixed checker these are $s_0=+1$, $s_1=-1$.) Then the third material contains another completely prescribed chain on the target square:
$$
             y_0\ -\ A\ -\ D\ -\ (t,1), \qquad
             t=2-L-a-b.
$$
In particular it owns the entire west vertical side, and it owns D exclusively. Its apex cone must therefore see A,D. When the third apex is interior, its bisector is within 30 degrees of the left normal, with the exact two-endpoint aperture inequality in the [checker note, §1](two_tangencies_on_one_square_side.md). The east side here is exclusive to 0, whereas exclusivity of the whole *west* chain is not asserted.

For the proof, the label 1 trace on $V_1V_0$ starts at $V_1$ and has length exactly $L-(1-a)$ by §4. The top true side meets $W_1$ only along the image of this source side. Thus its complete top trace is exactly the closed segment with x-coordinate between $t$ and $1-b$. By §2, $t>1+1/\sqrt3-L>0$, and $t<2-L<1/2<1/\sqrt3$. The first strict geometric inequality $L<1+1/\sqrt3$ follows from $L^2=4/\sqrt3<4/3+2/\sqrt3$ (equivalently $\sqrt3>3/2$); $L>3/2$ follows from $L^4=16/3>81/16$. Thus label 1 misses D and every top point with $0\le x<t$. Label 0 on that edge requires $x\ge a+1/\sqrt3>t$. These points are therefore exclusive to 2 and their entire closure belongs to 2. On the west side and the bottom before $y_0$, label 0 is absent. Label 1 cannot be exclusive there: its exclusive component starts at $y_1$, goes left along the top, and cannot pass the non-1 point D. Hence those rim segments belong to 2 by closed coverage and passage to the endpoints. This proves the stated chain without claiming any new global exclusion for a fractional assignment.


## 6. Strict winner interval and a marked piece of its opposite-bank wall

Still normalize 0 as the winner. The inverse of the east bar, $w(t)=f_0^{-1}(1,t)$ for $0\le t\le1$, is in its physical frontier. The point $w(0)$ is on the source-side tangent. The segment immediately after it enters the source interior: the winning triangle cone boundaries have angles 0 and 60 degrees at $y_0$, and the vertical line $x=1$ from $(1,0)$ initially satisfies both cone-side inequalities strictly as well as the opposite-side cutoff. The latter is strict since $1-a<1<L$. Convexity of the triangle gives $w(t)\in\operatorname{int} S$ for all $0<t<1$. If $w(1)$ were also on the rim, the east bar itself would be a forbidden proper source crosscut by Round 16. Thus $w(1)$ is **strictly interior** too, and the two scalar bounds for 0 to capture its far corner become strict:
$$
       1-(2H-1)/\sqrt3<a<1-1/\sqrt3 .
$$

Label 0 has a straight half-plane germ at each $w(t)$ for $0<t<1$ because the whole square edge is exclusive in its square placement. Wherever $f_1(w(t))$ strictly misses $Q$, label 2 is then the *actual* owner on the complementary source bank: a neighborhood avoids 1 and the two remaining regular-closed materials fill it. The same closed ownership holds at limiting endpoints. The following explicitly locates a nondegenerate such interval for the three nonreciprocal sign choices.

Use the checker normalization $V_0=(0,0),V_1=(L,0),V_2=(L/2,H)$, write $R$ for rotation by 60 degrees, and $C(x,y)=(x,-y)$. The first linear part is $I$ for $s_0=+$ and $RC$ for $s_0=-$; the second is $R$ for $s_1=+$ and $C$ for $s_1=-$. In the $(+,+)$ case the x-coordinate of $f_1(w(t))$ is
$$
       (3-L-a-2b-\sqrt3\,t)/2.
$$
It is negative for every $t>(3-L-a-2b)/\sqrt3$. This threshold is strictly below 1 throughout the winner region, since $a\ge0$, $L>3/2$ and $\sqrt3>3/2$. Thus label 2 owns $w(1)$ and the closed upper end of this bar past the threshold (intersected with $[0,1]$).

For $(-,+)$ the same x-coordinate is $(1+a-L-2b+\sqrt3\,t)/2$, and for $(-,-)$ it is $(3-2L-a-2b+\sqrt3\,t)/2$. Both are strictly negative at $t=0$: for the former, $a<1-1/\sqrt3<L-1$ (use $L>3/2$ and $1/\sqrt3>1/2$), and for the latter $2L>3$. Hence label 2 owns a positive lower interval and has the exact complementary 90-degree source germ at $w(0)$. In particular for both negative first signs the prescribed 2-trace from its own $V_2$ to the exact source switch is followed by an actual right-angle elbow along the east-bar inverse. These are physical incidences and not merely intersections of geometric masks. In the reciprocal $(+,-)$ case the east wall maps instead to $x=2-L-a-b$ under the other tangent motion for all heights and the top/left/bottom chain of §5 is the useful independent alternative.


## 7. An exact forward switch also survives on adjacent sides

For either *head-to-tail* or *away-from-the-common-corner* adjacent ordinary tangent arrows, at least one of the two tangent materials holds its own forward square corner **exclusively**. Thus the corresponding true source-side prefix ends exactly at that corner's preimage, and its length is precisely the distance from the tangent apex to the forward square corner, by the argument in §4.

For the head-to-tail case set $y_0=(a,0)$ pointing right, $y_1=(1,b)$ pointing up. Here $A$ is owned solely by 2: 0 lies strictly east and 1 strictly north of that corner. At $B$ only 0 and 2 are possible. If $B$ is not exclusively 0, label 2 owns both $A,B$ and hence neither $C,D$. Because 0 misses all the west side, $D$ is exclusively 1. If $C$ belonged to 0 then both rival labels of 2 would have marks outside its bottom domino, forcing its whole bottom side and contradicting the forward exclusive interval of 0. So $C$ also belongs exclusively to 1. In that case the entire top side $CD$ and the incoming true-rim arc from $y_1$ through $C$ are exclusive to 1. In the other case $B$ was already exclusively 0. Swapping the two distinguished tips handles the other presentation of the same unordered relation.

For the outward-adjacent case use the coordinates of §3. The two forward corners are $B$ and $D$. The second tangent material cannot reach $B$ (its entire cone is above $y=c>0$); the first cannot reach $D$ (it lies to the right of $x=a>0$). The remaining material cannot own both $B,D$, which are opposite. Thus at least one indicated tangent material owns its forward corner exclusively. This is an analytic restriction independent of the exhaustive computation for this adjacent class.


## 8. A fixed foreign rear corner for the third label in *every* winner chart

For the opposite-arrow class of §§2,4, normalize 0 as the east-side winner. Then in **all four determinant pairs** the third material contains the true rear corner $A=(0,0)$ and the closed target chain
$$
                  (a,0)\ -\ (0,0)\ -\ (0,1/10).
$$
It has an exclusive point on the west side. Thus the two fixed labels cannot both hold the whole respective east and west sides, and every target core has an exclusive target rim point. The same is true on the source by the three exclusive original apexes, so the exact R14 pair/triple formula makes every full closed pair and the triple connected in *both* placements. This last conclusion is not a claim about closed-bad components.

Section 5 proves the chain (and more) for the reciprocal signs $(+,-)$. For the other signs suppose temporarily that the second material holds the west side consecutively downwards from the top-left corner $D$ to height $1-t$. Set $u=1-a$, $v=1-b$. A source coordinate calculation gives the two straight physical bars: the east bar is $r_0+t_0 d_0$, with $t_0$ measured upwards on the east edge from $B$, and the hypothetical west bar is $r_1+t_1d_1$, with $t_1$ measured downwards on the west edge from $D$:
$$
\begin{array}{c|cc}
 &r&d\\\hline
0+ &(u,0)&(0,1)\\
0- &(u/2,\sqrt3\,u/2)&(\sqrt3/2,-1/2)\\
1- &(L-v,0)&(0,1)\\
1+ &(L-v/2,\sqrt3\,v/2)&(-\sqrt3/2,-1/2).
\end{array}
$$
These are just the inverses of the four anchored isometries in §6. The two roots are distinct ordinary source-rim points in each nonreciprocal case: their associated source sides are different, and both roots are strictly inside their own sides ($0<u,v\le1<L$).

The supporting bars cross at interior parameters given by
$$
\begin{array}{c|cc}
(s_0,s_1)&t_0&t_1\\\hline
(+,+)&(\sqrt3\,v-t_1)/2&(2L-v-2u)/\sqrt3\\
(-,-)&(2L-2v-u)/\sqrt3&(\sqrt3\,u-t_0)/2\\
(-,+)&(L+u-2v)/\sqrt3&(L-2u+v)/\sqrt3.
\end{array}
$$
All displayed $t_i$ lie strictly between 0 and $9/10$. For elementary rational bounds, $3/2<L<31/20$, $17/10<\sqrt3<7/4$, $a,b\ge0$, $a+b<1-1/\sqrt3<43/100$, and $u,v>57/100$. The fractions in the first two rows have numerators $2L-3+2a+b$ or $2L-3+a+2b$, strictly positive and less than $0.96$; dividing by $\sqrt3$ gives less than $0.57$. The complementary expression $(\sqrt3\,u-t)/2$ or $(\sqrt3\,v-t)/2$ is positive (even $1.7\cdot .57>.57$) and less than $7/8$. In the last row the numerators are $L-1-a+2b$ and $L-1+2a-b$, between $0.07$ and $1.41$, giving each parameter below $0.83$.

At the crossing the east bar lies in the open source triangle (§6). If the west bar were actual all the way through this first crossing point, the joined initial portions from $r_0,r_1$ would form a proper source crosscut in the full physical seam: the line directions are different, and the open west initial part is in the source interior by convexity using its interior endpoint. This is impossible by the all-three-non-Jordan crosscut theorem. It follows that somewhere on the true target west side between $D$ and height $1-t_1>1/10$ label 1 is absent, possibly already at $D$. Label 0 is absent from the entire west side. Thus this is an exclusive point of 2. The directed exclusive arc of 1 starts at its apex on the top side and goes left, so cannot pass that point. At every remaining west-side point down to $A$, and then along the bottom arc from $A$ up to (but not including) $y_0$, label 0 is also absent. Such a point cannot be exclusively 1, and hence is actually owned by 2. Closure supplies $y_0$. This proves the result with no assumptions on the shape of the bad set.


## 9. One square-corner endpoint in the opposite-arrow chart

The *closed-ownership* consequences used for verification (the east bar, exclusive entering tip-to-$B$ prefix, exact source switch, fixed rear target elbow, and forced third source wall points) cover square-corner endpoint degeneracies as well. One must not assert that the far corner of the winning bar is exclusive in this additional case.

A parameter $a=1$ or $b=1$ is impossible: its forward tangent ray would leave $Q$ immediately. If $a=b=0$, the two tangent masks at opposite corners cannot reach one another's far corner by the finite cutoff; each own 60-degree sector requires an additional label to cover its 90-degree corner. The third would have to hold two opposite square corners, impossible. If exactly one parameter is zero, interchange the two source labels and apply a target half-turn if needed to start with $a=0$, $0<b<1$.

With $y_0=A$, the far true corner $C$ misses its finite triangle mask (diagonal projection exceeds $H$), and misses the second cone because $b>0$. Thus $C$ is exclusively in 2. Its opposite $A$ is not in 2, while 0 has only its exact 60-degree sector there; coverage forces $A\in A'_1$. If $D$ belonged to 2, it would own the top domino $C,D$. Both other cores own $A$ on the exterior rim arc, outside 2. Hence the whole top side would belong to 2 by the four-point gap lemma (the same exterior mark suffices for both labels). This contradicts the positive forward exclusive arc at $y_1$. As 0 misses $D$, this makes $D$ exclusive to 1. Now label 1 owns the adjacent pair $A,D$. A point on the open west segment between them missing 1 would belong to 2, since $W_0$ meets that full side only at $A$. But 2 also contains $C$ on the opposite arc outside 1 (the entire east side misses $W_1$). This is precisely the forbidden same-rival gap from the four-point lemma. Thus 1 actually contains the **whole west side**, and its forward tangent rim interval from $y_1$ to $D$ is exclusive except at its origin.

Swap labels 0 and 1 by the source reflection and apply the target half-turn. In the winning normalization we now have $0<a<1$, $b=0$: the east side is entirely in 0, $B$ is exclusive to 0, the forward interval $y_0B$ is exclusive except at $y_0$, while $C=y_1$ is **not** exclusive to 0. The mass/germ arguments at the switch $w(0)=f_0^{-1}B$ in §§4–5 still apply without change. Section 6 still gives $w(t)\in\operatorname{int}S$ for $0<t\le1$ by the proper-crosscut argument using the *closed* east bar. Where $f_1(w(t))$ misses $Q$, $w(t)$ lies in the closed third material: since $w(t)$ is on the **frontier** of 0 in the interior source, another actual owner must occur there. This suffices for every closed source point used in the interval contractor; a half-plane germ on all of the east bar is neither required nor inferred here.

In the reciprocal branch §5 uses only the $B$ switch and the fact that $E_1$ starts at $C$ along the top. That directed-beginning fact is true at the corner too: the 60-degree sector fills a forward relative collar on the top, leaves the preceding east-side interval empty, and does not fill the 90-degree square corner itself. In the three other branches the bars and parameter bounds in §8 permit $b=0$ verbatim. The west root may be distance 1 from its triangle apex but is strictly before the next true triangle vertex since $1<L$. The distinct-source-rim crossing therefore still supplies the west-side barrier. All closed third-material inclusions used for computing the winner family hold on this endpoint stratum also. The continuous parameter boxes can be closed; no infeasible endpoint is required to satisfy an exclusivity condition that was only proved in the ordinary case.


## 10. How the independent winner-domain contractor uses these theorems

The [fixed rear-corner checker](check_opposite_tangent_rear_corner.js), commit `e46ddade4766d793d8629574e47c12ec9ce5aaf1`, works only in the normalized opposite-arrow **0-winning** choice established above. The older [uncontracted directed-edge checker](check_two_tangent_square_apexes.js) does not need §§4–9 and remains an alternative. The mere presence of a runnable option is not a declaration that its search has completed. A complete run must report zero unresolved leaves, zero remaining stack entries and exit status zero.

The new checker retains all four signed rational rotation charts and all eight triples of determinants for the entire free third pose. Its underlying host signed distances, compulsory arms, recursive closed-frontier/ordinary tests, cut codes, nominal matrix roundoff and integer scale $N=2^{20}$ are the [original audited algorithms](two_tangencies_on_one_square_side.md). Before these tests it narrows the first two apex ranges by the weak versions of §§2,6, and constrains the third center in two ways:

* Known target points in $A'_2$ must lie inside the finite triangle $f_2 S$. Use $A$, $(a_{\rm lo},0)$ and $(0,h_{\rm lo})$, where $h_{\rm lo}$ is the guaranteed remaining western height from §8. In the reciprocal case use all the way to $D$ plus a lower-bound top parameter from §5. In the other cases substitute outward interval endpoints in the explicit $t_1$ formulas of §8 and take $h_{\rm lo}=\max(1/10,1-t_{1,\rm up})$, rounding down the proposed points. The exact normal vectors of the two wing constraints are the third signed rotation of $(\pm\sqrt3/2,-1/2)$ and the finite opposite cutoff is in the transported apex-axis direction. Frozen at the box midpoint they give three linear inequalities in the unknown third target center. If $du$ is the half-width of the rational half-angle parameter in the scale $N$, the true angle change is at most $2du/N$. Its dot-product error on the square is at most $2\sqrt2\,du$ scale units. The implemented $3du+64$, plus any input-point uncertainty, safely covers that and the integer truncations of the matrix and normals.
* Conversely the source wall points required in §6 must map into $Q$ under the third motion. In $(+,+)$ use the top of the wall and an upper enclosure of its threshold. In $(-,\pm)$ use the stem and a lower enclosure of its positive threshold. In the reciprocal case the whole triangular source cap above height 1 is forced to 2, since the other two maps have target y-coordinates $y$ and $1-y$; its base endpoints at $(1/\sqrt3,1)$ and $(L-1/\sqrt3,1)$ are used by closure. Their rigid images give lower and upper bounds on each translation coordinate at the nominal third angle. The angular error is at most $2L\,du<4du$ scale units since all source points are within distance $L$ of $V_2$. Add the translation of the known point (at most the first tip-position half-width for a moving wall point) and 64 scale units. The additional endpoint pads in the code dominate the floor errors in $L,\sqrt3$ and the source wall positions. The denominators for the positive thresholds use a lower approximation to $\sqrt3$ for an upper quotient, and an upper approximation for a lower quotient. Terms used in those comparisons are positive on the feasible first-two-apex domain, as shown by §8; indices are clipped inside the physical wall only in the direction that keeps a known forced point.

For clarity, contraction of a target linear inequality $A x+B y\ge c$ over a box uses its upper slack $v=A x_{\rm max}+B y_{\rm max}-c$, at the signs' maximizing endpoints. Negative slack (after an added nonnegative rounding allowance) is contradictory. For $A>0$ one retains $x\ge x_{\rm max}-v/A$ and analogously for the three other signs/coordinates, rounding **outwards** before assigning a bound. The geometry forces the original real solution to lie in each retained subinterval. Nominal $A,B$ are truncated fixed-point integers of magnitude at most $N+2$; products with square coordinates and their sums are smaller than $2^{53}$, hence exactly represented as JS integers. Each real quotient has a further two-unit outward buffer. Only a fixed three sweeps are taken; stronger convergence of the contractor is not postulated. An empty box is rejected, otherwise subsequent true-site interval tests are exactly as in the shared checker, with the winner switches/eastern wall of §§4–5 additionally required. None of these contractions supposes integer-only poses.
