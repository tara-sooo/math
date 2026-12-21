# Higher endpoint moments force both side vectors into the offset field, including triangles and mirrors

**Theorem.** Suppose the normalized motion data have the [one-offset form](endpoint_flag_moment_and_infinite_corners.md)
\[
             z\mapsto a z+b\quad\hbox{or}\quad z\mapsto a\bar z+b,
       \qquad b\in V=\beta K,\quad \beta>0,\quad |a|=1,\ a\in K,
\]
where \(K\) contains the complex cyclotomic field and is stable under ordinary conjugation. For two regular hosts of **any distinct side counts \(n,m\ge3\)**, a finite polygonal allocation by these motions, even with arbitrarily many polygonal components per label, forces
\[
                         d_S s_n,\ d_T s_m\in\beta K .                  \tag{1}
\]
Here \(d_S,d_T\) are unit complex tangents of actual sides and \(s_n,s_m\) their positive lengths. This then holds for every side since the other directions differ by polygonal roots of unity. The same conclusion holds for finite polygon-step fractional densities by the rationalization in the preceding note. Neither a negative conjugate nor a hypothesis on the algebraic degree of the angular parameters is required in this theorem. It includes \(\{3,6\}\) and \(\{4,12\}\); (1) is a **necessity**, not a contradiction when both vectors do belong to the field line.

For the remaining three-motion problem one can center at a nonidentity direct relative rotation and fix the phase of the other offset so it is real positive. With all direct motions the intrinsic field can be taken as \(K=\mathbb Q_{\rm cy}(u,w)\), where \(u,w\) are the two angular multipliers. With a reversing second generator, orient axes first to write it as \(\bar z+t\); after making its offset positive real the second coefficient is \(r=\bar t/t\), and \(K=\mathbb Q_{\rm cy}(u,r)\) works. A general glide's \(r\) is **not** determined by the order of the rotational image. Zero offset and all-translation degeneracies have their earlier fractional exclusions; the reducing problem with full-plane-dense translations has such a nonidentity direct relative rotation after relabeling if necessary.

For fixed side counts, common area, and these fixed intrinsic unit coefficients, \(K\) is countable. Thus for a finite polygonal allocation the joint triple consisting of the positive offset scale \(\beta\) and **both actual host orientations in this intrinsic frame** belongs to a countable set: for some \(k_S,k_T\in K^\times\),
\[
            \beta=s_n/|k_S|,\qquad d_S=k_S/|k_S|,\qquad
                 d_T=k_T/|k_T|,\quad |k_T|/|k_S|=s_m/s_n.
\]
The host centers need not form a countable set and no such restriction on them is claimed. Failure of (1) gives a nonzero endpoint-marker discrepancy. The [marked sector-current theorem](marked_corner_sector_current.md) then forces an infinite actual physical component through a true corner, with density oscillation, in an actual compact witness. Its argument about a nonzero marker uses only finitely many flag incidences and vanishing at \(p\in V\), so it applies to the higher moments below just as to the second moment. If either chosen host-side direction has **no nonzero vector of \(V\) parallel to it**, a charged orbit can be chosen at that very direction, hence nontangential for the actual translation subgroup. The [whole infinite-rim interval result](corner_to_infinite_rim_interval.md) applies. A translated side vector accidentally belonging to \(V\) is not being treated as sufficient for any dissection.

## 1. All even endpoint moments and the reversing chart

Use the enlarged direction group \(\mathcal H=H\rtimes\{1,\mathrm{conj}\}\) of the [endpoint note](endpoint_flag_moment_and_infinite_corners.md), with \(H\) containing the actual unit coefficients and all roots of unity. Choose a reference unit \(d\) in one orbit of unoriented side directions. The vector space is \(W=\mathbb C/(d^{-1}V)\) over \(K\). In any positive **even** degree \(k\), assign a starting/ending flag at \(p\), after transporting its direction to \(d\mathbb R\) by a chart \(A\), the signed tensor
\[
             \det(A)[d^{-1}A p]^{\odot k}\in\operatorname{Sym}_K^k W .
\]
As before multiply by \(+1\) for the CCW start and \(-1\) for the end. The ambiguity \(\pm I\) disappears in even degree. When a reversing stabilizer exists, \(d^2\in K\), \(W\) is conjugation-stable, and one projects by \((I-J)/2\) for induced conjugation \(J\). This makes the \(-J\) chart change immaterial. Additivity under polygonal subdivision and invariance under all allowed motions follow exactly as for degree two.

Write \(\xi=\zeta_r\) for a regular \(r\)-gon. After a chart its CCW first side points along \(+d\); the center \(c\) and radius vector \(\alpha=s_r/(\xi-1)\) are in the complex \(d\)-coordinate. Before the optional conjugation projection, the total tensor in degree \(k\) is
\[
  r(1-\xi^k)\sum_{r\mid j,\ 0\le j\le k}
              {k\choose j}[c]^{\odot j}[\alpha]^{\odot (k-j)} .       \tag{2}
\]
Indeed the \(h\)-th edge has start \([\alpha]+\xi^{-h}[c]\) and end \(\xi[\alpha]+\xi^{-h}[c]\). Geometric summation kills every \(j\) not divisible by \(r\). A product here is in the symmetric algebra.

If the two side-direction orbits are distinct, the second moment of each host must vanish on its own; as in the preceding note its value is \(i r\cot(\pi/r)[s_r]^{\odot2}\), unchanged by the optional projection. This gives (1). It remains to treat a shared direction orbit. If the second moment is zero, both side classes vanish and we are again done. Suppose otherwise. It suffices to derive a contradiction from selected other even moments. This localization can be used separately on any orbit with a side not in \(V\): that orbit's ledger cannot agree between the hosts. Membership in the original \(V\) is preserved when undoing the chart, including a reversing chart.

Choose a \(K\)-linear functional \(L:W\to K\) so that one of the real side classes is sent to a nonzero real scalar. Without a reversing stabilizer an arbitrary separating functional can be rescaled to send that class to 1. With such a stabilizer use the real fixed subspace of \(W\) over \(K^+=K\cap\mathbb R\) and extend a separating \(K^+\)-linear functional by \(i\)-linearity; \(W=W^+ \oplus iW^+\) over \(K^+\). The resulting \(L\) commutes with conjugation. In both cases the other side class is also sent to a nonzero **real** number: the second-moment equation fixes the square of the quotient to a positive real number. These auxiliary functionals are used on finite ledgers, never integrated over a wild boundary.

For each polygon let \(a=L[\alpha]\ne0\) and \(c'=L[c]\). The scalar \(r(1-\xi^k)a^k\) is purely imaginary (or zero) for even \(k\): since \(L[s_r]\) is real, \(\bar a=-\xi a\). If ordinary tensors were compared one may now take imaginary parts; if the reversing projection was present its scalarization is precisely the imaginary part times \(i\). Consequently the following scalar expressions must agree for the two hosts in **both** cases:
\[
  r(1-\xi^k)a^k\,F_r(k,t),\qquad
  F_r(k,t)=\sum_{h=0}^{\lfloor k/r\rfloor}{k\choose rh}
                              \operatorname{Re}(t^h),\qquad
  t=(c'/a)^r.                                                          \tag{3}
\]
The two complex center parameters \(t\) need not be real and are not assumed to vanish. When the leading scalar is zero, the expression is zero unconditionally. In degree \(k=r\) the leading factor is zero, so the pure center term contributes nothing.

## 2. Both side counts at least four

In degrees two and four the center drops out (for \(r=4\) the whole fourth value is zero). The ratio of the fourth value to the square of the nonzero second is
\[
                    \frac{1+\xi^2}{r(1-\xi^2)}
                         =\frac{i}{r}\cot(2\pi/r).
\]
After the factor \(i\) is removed this is strictly increasing for \(r\ge4\), since \(x\cot x\) strictly decreases on \(0<x<\pi\). Distinct side counts cannot have equal ratios. This covers, in particular, the square–dodecagon pair without invoking a negative algebraic conjugate.

## 3. The triangle against \(m\ne6\)

The triangle gives zero in every even degree divisible by 3. If \(m\ge7\), degree six for the other polygon has a nonzero scalar and \(F_m(6,t)=1\), impossible. The cases \(m=4,5\) are finite calculations retaining possible reversing charts via the real parts in (3).

* For \(m=5\), degree six says \(\operatorname{Re}t=-1/6\). Degree twelve would require \(1+792\operatorname{Re}t+66\operatorname{Re}(t^2)=0\), but its left side is at most \(1-792/6+66/36<0\).
* For \(m=4\), degree six gives \(x=\operatorname{Re}t=-1/15\). Put \(Y=|t|^2\), \(U_0=1,\ U_1=x,\ U_j=2x U_{j-1}-Y U_{j-2}\); thus \(U_j=\operatorname{Re}(t^j)\). Degrees eighteen and thirty require both polynomials
  \[
          P_k(Y)=\sum_{j=0}^{\lfloor k/4\rfloor}{k\choose4j}U_j(Y),
                  \qquad k=18,30
  \]
  to vanish. Here is a short exact coprimality check. The coefficients have denominators prime to 23, and \(x=3\bmod23\). The displayed recurrence gives
  \[
     P_{18}\equiv-8Y^2+8Y+6,\qquad
     P_{30}\equiv-11Y^3-4Y^2+7Y+7\pmod {23}.
  \]
  The remainder of the second by the first is \(Y-10\); the remainder of the first by \(Y-10\) is \(-1\). Their degrees over \(\mathbb Q\) are at most two and three respectively by the recurrence, and the reductions have exactly those degrees. Therefore their resultant is nonzero modulo 23 and also over \(\mathbb Q\). There is no common real or complex \(Y\).

## 4. The triangle against the hexagon

Let \(\omega=e^{\pi i/3}\), \(\zeta=\omega^2\). Write \(a,b\) for the nonzero triangle and hexagon radius scalars, respectively, and \(c',d'\) for their scalarized centers. Put
\[
        t=(c'/a)^3,\quad x=\operatorname{Re}t,\quad Y=|t|^2,\quad
                           z=\operatorname{Re}((d'/b)^6).
\]
The two dimensions and the centers have not been identified. Degree two gives \(b^2=(\omega/2)a^2\). In degree four the hexagon has no center term; substituting this square gives \(1+4x=-1/2\), hence \(x=-3/8\) and \(Y\ge9/64\). At degree eight, after dividing by the triangle leading factor, equation (3) becomes
\[
  1+56x+28(2x^2-Y)=-\frac18(1+28 z).
\]
It follows that \(z=24/7+8Y>0\). Finally degree ten gives
\[
   1+120x+210(2x^2-Y)+10(4x^3-3xY)=\frac1{16}(1+210 z).
\]
The left side is \(829/64-(795/4)Y\le-3839/256<0\); the right side is strictly positive. Contradiction. In particular the proof does not exclude the case by presuming that a third root of 3 is missing from the given field.

This exhausts the distinct side counts and proves (1). No appeal to an equality of the original untransported host centers was made. When (1) fails, one of the finite endpoint valuations used in the argument has nonzero discrepancy. Its nonzero flags outside \(V\) have the same finite-stabilizer and sign properties used in [the infinite sector-current proof](marked_corner_sector_current.md). A nontangential direction gives the [true closed rim interval](corner_to_infinite_rim_interval.md), without requiring a uniform lower bound on its length across different poses. If all true side vectors already lie in \(\beta K\), every tested endpoint family can collapse because adjacent vertices then differ by \(V\); this note gives no all-depth Hall acceptance or unrestricted compact dissection in that regime. 
