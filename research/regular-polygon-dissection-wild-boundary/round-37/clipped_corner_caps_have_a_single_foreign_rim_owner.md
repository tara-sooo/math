# A clipped square corner has one actual owner along both wings

Consider a hypothetical three-connected-core equilateral-triangle / equal-area square dissection with independent rigid motions. Use the circumradius-one square \(Q=\operatorname{conv}\{1,i,-1,-i\}\), source side \(L=2\sqrt2/3^{1/4}\), source height \(h=\sqrt{2\sqrt3}\), transported true tips \(Y_i=f_iV_i\), their forward unit bisectors \(b_i\), and **infinite** closed 60-degree cones \(C_i\). This is a necessary condition, not a general exclusion. In particular it applies to a *single* geometric hit without supposing any second hit exists.

Suppose \(\max_Q b_i\cdot(x-Y_i)\ge h\). By the [diameter-pair reduction](two_geometric_hits_force_adjacent_clips_and_physical_bar.md), the unique maximizer is a true vertex \(z\), its diameter opposite \(-z\) uniquely minimizes the same functional, and \(\angle(b_i,z)\le\arccos(h/2)<22^\circ\). Set
\[
 \Delta=b_i\cdot(z-Y_i)-h,\qquad
 T_i=Q\cap\{b_i\cdot(x-Y_i)\ge h\}.
\]
If \(\Delta>0\), \(T_i\) is a genuine triangle with vertex \(z\) and base ends on the two incident true sides. At equality it is the singleton \(z\).

**Entire two-sided ownership.** There are *distinct* labels \(j,k\ne i\) such that:
1. The whole two-wing arc \(E_i=T_i\cap\partial Q\), including both base ends, is physically exclusive to \(j\). The competitor cone \(C_k\) is disjoint from \(E_i\) with positive separation. The *whole triangle* \(T_i\), not just its outer vertices, is contained in the finite mask \(f_j S\).
2. Label \(k\) owns the antipodal vertex \(-z\) nonapically, and \(\operatorname{dist}(z,C_k)>1/160\). Thus \(T_i\cap\overline B(z,1/160)\) is physically forced to \(j\). If \(\Delta\le3/1280\), this applies to **all** of \(T_i\).
3. If \(Y_k\notin T_i\), then even \(C_k\cap T_i=\varnothing\), and the **entire** cap belongs only to the physical \(j\). This remains true for arbitrary \(\Delta\). The only exceptional case has \(Y_k\in T_i\). In it every nonzero forward ray direction \(d\) of \(C_k\) satisfies \(b_i\cdot d<0\), so the two bisectors make an angle greater than \(120^\circ\). The open subcap strictly farther forward than \(Y_k\) is again forced to \(j\). The sector \(C_k\cap T_i\cap B(Y_k,L-2)\) belongs physically to \(k\), by its exclusive source-tip sector. No claim that this last disk covers the whole cap is needed.

**Proof.** At any \(x\in T_i\), \(b_i\cdot(x-Y_i)\ge h\) and \(|x-Y_i|\le2\). Hence the angle to \(b_i\) is at most \(\arccos(h/2)<30^\circ\): the whole cap is strictly between the walls of \(C_i\). Its *physical* material \(i\) cannot be present anywhere, even on the cutting line: a strictly forward point is outside the finite \(f_iS\), and an equality point pulls back to the actual opposite source side, forbidden by [the physical zero-contact theorem](triangle_square_all_actual_opposite_contacts_excluded.md). By the [all-three infinite angular-window theorem](three_infinite_triangle_cones_are_rim_essential.md), there is no triple of infinite cones on \(\partial Q\). Thus every point of \(E_i\) belongs to exactly one of the two foreign cones and to its physical label. The intersections with these closed cones are disjoint and cover the connected \(E_i\); a single one, \(j\), covers the whole arc. Compactness gives positive clearance from \(C_k\). Since \(f_jS\) is convex and contains the three vertices of the cap, it contains \(T_i\).

At \(-z\), \(i\) cannot be a nonapex owner (bisector minimum). Label \(j\) already owns \(z\) and cannot own its antipode: a finite triangle containing both opposite vertices is impossible here, including the own-apex exception, as in the diameter-pair reduction cited above. Every square vertex has some nonapex physical owner. Thus \(k\) owns \(-z\) nonapically. The [protected-sector diameter estimate](uniform_angular_anchors_and_two_clear_square_sides.md) for that very label gives \(\operatorname{dist}(z,C_k)>1/160\), not just distance from the finite \(f_kS\).

Write \(\theta=\angle(b_i,z)\), \(c=\cos\theta\), \(s=|\sin\theta|\). The two distances from \(z\) to the base ends are \(\sqrt2\Delta/(c\pm s)\). Here \(c>.93,\ s<3/8,\ \sqrt2<10/7\), so \((c-s)/\sqrt2>3/8\). Each distance is at most \(8\Delta/3\), strictly less if \(\Delta>0\), proving the thin-cap assertion.

For the last part maximize the linear function \(b_i\cdot x\) on the convex polygon \(C_k\cap Q\). Each vertex is on the true rim or is the actual apex \(Y_k\): the only pair of supporting lines not from the square is that of its two cone walls. Since every rim vertex lies outside \(T_i\), entry into the cap requires \(Y_k\in T_i\). Every generating ray from \(Y_k\) has a positive length inside \(Q\), because the protected radius \(L-2>0\) sector fits, including when \(Y_k\in\partial Q\). If a direction had \(b_i\cdot d\ge0\), following it to the far rim would put a point of \(C_k\) on \(E_i\), impossible. The angle bound and apex-depth rule follow. The local forced sector is just the positive exclusive sector at the triangular source tip, transported by \(f_k\) with its closure.

**Size, and the two-hit consequence.** Uniformly \(x\cdot z\ge\sqrt{\sqrt3-1}\) for \(x\in T_i\). Indeed \(b_i\cdot(x+z)\ge h\) because \(-z\) is its square minimum. If \(x\cdot z<0\), the diamond would give \(|x+z|^2\le2\), impossible. Writing \(x=u z+v\,iz\) hence \(u\ge0,\ |v|\le1-u\), gives \(h^2\le|x+z|^2\le2+2u^2\). The cap is contained in \(\overline B(z,\sqrt2(1-\sqrt{\sqrt3-1}))\), a radius strictly less than \(0.205\). Its hypotenuse has length
\[
       2\Delta/\cos(2\theta)\le 2(2\cos\theta-h)/\cos(2\theta)
                                \le 2(2-h)<0.278 .
\]
For the last comparison put \(c=\cos\theta\) and simplify
\(2c-h\le(2-h)(2c^2-1)\) to \(2(1-c)((h-2)c+h-1)\ge0\);
the factor in parentheses is at least \(2h-3>0\). Thus the cap fits a disk of radius \(2-h<L-2\); its center is not necessarily \(Y_k\).

If two different slots hit, their clipped corners \(z,z'\) are adjacent. Each clipped slot has its own apex in the matching \(0.205\)-neighborhood of the *opposite* true vertex by the reflected version of the same bound (or by §1 of the diameter-pair reduction). Neither clipped apex lies in either cap. The one remaining apex cannot lie in both disjoint caps. Therefore **at least one whole clipped cap is physically forced to a single foreign label**, including both edges and its base; the other obeys the precise apex alternative above. This is a reduction of actual poses, not a two-hit exclusion or a fractional-only theorem.
