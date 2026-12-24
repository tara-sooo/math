# The exact physical colours and areas of every geometrically clipped corner cap

Consider an actual putative three-core equilateral-triangle/square dissection. The square has circumradius 1, \(h=\sqrt{2\sqrt3}\), and each of the independently direct or reversed labels \(i\) has target apex \(Y_i\), forward bisector \(b_i\), and \(60^\circ\) cone \(C_i\). Suppose the largest base excursion of this label is \(\Delta=b_i\cdot(z-Y_i)-h\ge0\), at the true square corner \(z\). Define the **closed cap** \(T=Q\cap\{b_i\cdot(x-Y_i)\ge h\}\). This result includes a single hit of arbitrary size and no orientation restrictions. It strengthens the [previous two-hit cap partition](hit_slots_clear_both_foreign_tips_and_exactly_partition_two_caps.md), not by assuming a second hit but by using the now positive **physical** corner count of every clipped label. It does not yet exclude a single geometric hit.

## The cap now fits within every source-tip protection radius, wherever its apex lies in it

By [the zero-corner theorem](every_geometric_clip_must_own_a_real_square_corner.md), fixed 78a3349c9088e65ec92404891d3db53d3a3b2f60, and absence of actual square-corner apexes, the hit holds precisely one true square corner and it is adjacent to \(z\). Write \(b_i=z e^{\mathrm i\theta}\), taking \(15^\circ\le|\theta|<22^\circ\), and \(c=\cos\theta,\ s=|\sin\theta|\). The two perpendicular cap wings have lengths \(\sqrt2\Delta/(c+s)\) and \(\sqrt2\Delta/(c-s)\). Its diameter is therefore
\[
  2\Delta/(2c^2-1)\ \le\ 2(2c-h)/(2c^2-1)
       \ \le\ 2(2\cos15^\circ-h)/\cos30^\circ\ < .164 .
\]
Indeed the derivative in \(c\) of the middle rational function has the sign of \(4c(h-c)-2>0\) for \(c\in[.93,.967]\) (use \(h>1.8612\)). For \(x\in T\), write \(x=z(1-u+\mathrm iv)\), with \(0\le u\) and \(|v|\le u\); the cap requires \((c-s)u\le\Delta\). Consequently every point also satisfies
\[
  0\le u\ \le\ \frac{2\cos15^\circ-h}{\cos15^\circ-\sin15^\circ}<.100,
  \qquad |v|\le u.
\]
For the last inequality as a function of \(\alpha=|\theta|\), the derivative of \((2\cos\alpha-h)/(\cos\alpha-\sin\alpha)\) has the sign of \(2-h(\cos\alpha+\sin\alpha)<0\); compare at \(15^\circ\). Simple strict rational bounds \(h>1.8612,\ \cos15^\circ<.96593,\ \sin15^\circ<.25883,\ \cos15^\circ-\sin15^\circ=1/\sqrt2>.7071,\ \cos30^\circ>.8660\) verify all the numerical inequalities. The [universal protected-sector estimate](large_geometrically_protected_source_tip_in_every_triangle_square_pose.md), fixed 18a2b0594d691aa4d2fbda31b66a3aa928a33695, supplies \(.13\sqrt2>.183\) at **each of the three** source tips in these circumradius units. This is why the diameter, not just a circumscribed radius, now suffices.

## Exact measurable areas, even for the physical closed materials

Use [the clipped-wing theorem](clipped_corner_caps_have_a_single_foreign_rim_owner.md), fixed d0e3fd350b8708543ac0e2e69e69de78c44b2517. Let \(j\) be the actual owner of the two connected outer wings, and \(k\) the actual nonapex owner of \(-z\). Material \(i\) misses the **entire closed** \(T\), including its base by zero physical opposite contacts. The two outer wings of \(T\) are at positive distance from \(C_k\). If \(Y_k\notin T\), then \(C_k\cap T=\varnothing\), so the entire closed cap is physically exclusive to \(j\). In this case its area is \(\Delta^2/\cos(2\theta)\).

If \(Y_k\in T\), all of \(T\) is strictly closer to \(Y_k\) than the protected radius of \(k\). Every point in \(T\cap C_k\) is therefore in the closed actual material of \(k\), and every point in its angular interior is exclusive to \(k\) (with the apex treated only as closed membership). Every point in \(T\setminus C_k\) is exclusive to \(j\). The only possible shared points in \(T\) are on the two explicit rays of \(C_k\), including their common apex. No zero-area statement about the *ambient material boundaries* is used.

Put \(t=b_i\cdot(Y_k-Y_i)-h\ge0\) and let \(d_-,d_+\) be the two unit rays of \(C_k\). Both \(b_i\cdot d_\pm<0\) since no cone ray can reach the two outer wings of \(T\). The intersection of \(T\) with \(C_k\) consists exactly of the triangle from \(Y_k\) to the two exit points on the base line, with ray lengths \(t/(-b_i\cdot d_\pm)\). At \(t=0\) this triangle degenerates to one point. Thus the exact amounts for closed physical materials \(A_j,A_k\) in the target are
\[
 \begin{aligned}
 |A_k\cap T|&=\frac{\sqrt3\,t^2}{4(b_i\cdot d_-)(b_i\cdot d_+)},\\
 |A_j\cap T|&=\frac{\Delta^2}{\cos(2\theta)}-|A_k\cap T|.
 \end{aligned}
\]
There is no unmeasured fractal deficit inside this specific cap: the possible overlaps in this region lie on those two rays. At \(\Delta=0\) the cap is the single true corner, which the wing theorem already assigns to \(j\). These are physical-area necessities on actual motions. They do not assert full Hall feasibility, do not require general boundary-nullity, and do not rule out an apex in a geometrically allowed cap.