# Sharp two-foreign-tip distance for one rigid triangle at a square

Let \(Q=[0,1]^2\) and \(S\) be an equal-area equilateral triangle. If an arbitrary rigid motion sends its nominated tip to \(Y\in Q\), and its other tips to \(P_-,P_+\), then
\[
\max\{\operatorname{dist}(P_-,Q),\operatorname{dist}(P_+,Q)\}
 \ \ge\ r_*=\sqrt{(3^{1/4}-1)^2+(3^{-1/4}-\tfrac12)^2}
          \simeq .40916667.
\]
This is **sharp for a single mover**, independently of other maps or any matching hypothesis. Equality, up to the square symmetries, is exactly \(Y=(0,\tfrac12)\) with its \(60^\circ\) bisector pointing horizontally right. In square-circumradius-one units the sharp distance is \(\sqrt2 r_*\simeq.57864906\).

## Proof

Put \(l=2/3^{1/4}\). By the dihedral symmetries of the square the angle \(\alpha\) of the forward bisector is in \([0,\pi/4]\). Both wing directions have positive horizontal component, and lowering the \(x\)-coordinate of \(Y\) to 0 cannot increase either endpoint distance to the square: in the resulting position neither endpoint lies to the left of \(Q\). Write \(c=\cos\alpha,\ s=\sin\alpha\).

If \(s\ge1/6\), the horizontal excess in the lower wing alone is
\(l\cos(\alpha-\pi/6)-1>.41>r_*\).
Indeed the minimum cosine over the remaining interval is at an endpoint, and both \(\cos(\arcsin(1/6)-\pi/6)=(\sqrt{105}+1)/12\) and \(\cos(\pi/12)\) exceed .93. Also \(1.519<l<1.520\), \(1.316<3^{1/4}<1.317\), \(.759<3^{-1/4}<.760\), all by integer powers.

Assume \(0\le s<1/6\); here \(c>.986\). Both horizontal excesses
\(u_-=l\cos(\alpha-\pi/6)-1,\ u_+=l\cos(\alpha+\pi/6)-1\)
are positive. The vertical endpoint separation is \(lc\), so the two nonnegative distances to the unit vertical interval have sum at least \(v=lc-1>.497\). For any such pair of vertical distances, lowering one or both until their sum is \(v\) only decreases the maximum squared endpoint distance. Its lower envelope is therefore at least
\[
 \min_{0\le t\le v}\max\{u_-^2+t^2,\ u_+^2+(v-t)^2\}
   =\tfrac12(u_-^2+u_+^2)+\tfrac14v^2+
               \frac{(u_-^2-u_+^2)^2}{4v^2}. \tag{1}
\]
Indeed \(\delta=u_-^2-u_+^2=ls(\sqrt3lc-2)\) lies between 0 and .162, smaller than \(v^2\), so the two terms equate at \(t=(v^2-\delta)/(2v)\) inside the allowed interval.

The first two terms on the right in (1) give
\[
 A(c)=l^2/4+(3l^2/4)c^2-(\sqrt3+1/2)lc+5/4.
\]
At \(c=1\) this is \(r_*^2\). On our interval,
\[
 A(c)-A(1)
 =(1-c)\{(\sqrt3+1/2)l-(3l^2/4)(1+c)\}
 \ \ge - .08(1-c).
\]
In contrast \(v<.520,\ \sqrt3lc-2>.59\), so the last term in (1) is at least
\(l^2(.59)^2 s^2/(4(.520)^2)>.7s^2\) for \(s>0\). As \(s^2=(1-c)(1+c)\), the total is strictly larger than \(r_*^2\) except at \(\alpha=0\). The stated decimal inequalities can use \(1.732<\sqrt3<1.733\) and the preceding rational bounds on \(l,c\); they are slack inequalities, not rounded minimizers.

At \(\alpha=0\), equality requires the minimal horizontal distances (so \(Y_x=0\)) and equal positive vertical endpoint excesses (so \(Y_y=1/2\)). Conversely these values attain the formula. The equality orientation at an ordinary true rim has no wing tangent to that rim; in a *genuine* three-core triangle–square pose, [the rim-tangency theorem](square_rim_tip_must_be_tangent.md) therefore makes the single-mover inequality strict.

## Consequences and scope

In square-circumradius-one units form an arrow \(i\to j\) when the closed foreign inverse square at \(j\)'s source tip is within \(\rho\), i.e. \(\operatorname{dist}(f_iV_j,Q)\le\rho\). For every \(\rho<\sqrt2r_*\), **each mover has at most one outgoing arrow**, purely geometrically. If every source tip has an incoming arrow, these must form one directed three-cycle. For genuinely connected cores the same holds even at equality by the preceding non-tangency argument. This extends the allowable *combinatorial* cutoff far beyond .30. It does not extend the independently certified [existence of a fully protected tip of radius .30](one_compulsory_triangle_tip_sector_of_radius_three_tenths.md) to .5786: the remaining three-cycle would still have to be excluded at that larger radius, and need not have all three opposite masks strictly uncut.

There is another quantitative distinction when actual mask supports geometrically hit their triangle bases. For one such mover, let \(\theta\) be its bisector's tilt from the maximizing radial square axis, \(|\theta|<22^\circ\). In circumradius units the two foreign distances each exceed .30 by the [earlier support estimate](hit_slots_clear_both_foreign_tips_and_exactly_partition_two_caps.md). **One exceeds .66**: the farther wing's angle to its nearest axial radius is \(\delta=\min(30^\circ+|\theta|,60^\circ-|\theta|)\ge30^\circ\). One square facet normal gives the lower support excess \((L/\sqrt2)(\cos\delta+\sin\delta)-\sqrt2>.66\), \(L=2\sqrt2/3^{1/4}\). When the hit slot also physically holds a nonapex adjacent square corner, \(|\theta|\ge15^\circ\); then \(\delta>38^\circ\) and this far distance exceeds .71. Finally in any two-hit layout neither hit mover has a .30 arrow, while the uncut mover has at most one. Thus at least **two entire source tip sectors** of radius .30 are one-color protected, including the uncut mover's own tip. These flux-free elementary inequalities do not exclude a dissection.