# Projected rank two forces positive-area infinite physical orbits

**Paper theorem.** Work in the exact regularized three-core dissection and its D3 stationary law on an actual oriented affine-line orbit \(\mathcal O\). Assume the actual orthogonal image of the motions is finite, and the real projections of the actual translation subgroup on a seed normal generate a group of rational rank at most two. A positive escaping mass on \(\mathcal O\) then forces positive **planar area of points of infinite physical closed-owner orbit in at least one carrying frontier**. In particular, for plane-null frontiers both escaping masses vanish, hence there is exact signed affine-line balance. No mismatch, log-length, log-margin, or finite triple-contact hypothesis is used. If a positive subset of the escaping rays is bad-only, it forces positive planar area in one closed bad tag of points of infinite **bad-only physical orbit**.

The argument derives absolute continuity of a time-averaged limit of the singular countable-line law. It does not identify the original line law with planar Haar measure.

## 1. A linear-scale domination by planar area

Let \(\mathcal O_N\) consist of the oriented line states reached from the finitely many charged true side occurrences in \(\mathcal O\) by at most \(N\) actual label moves. Take a reference line in \(\mathcal O\), with unit normal \(\nu\) and support height \(c\). Fix one finite word carrying it to each seed occurrence, with lengths bounded by \(L_0\). Choose finitely many actual isometry representatives \(r_\sigma\) of all linear parts. Write an actual frame as \(r_\sigma\tau_v\). Along adjacent words, \(v\) changes by one of finitely many actual translations coming from \(r_{\sigma'}^{-1}f_i^{\pm1}r_{\sigma}\). Their normal projections generate a finitely generated subgroup \(H\subset\mathbb R\); it is the projected translation subgroup since every actual group word can be so decomposed. The rank is unchanged between actual orbit normals by conjugacy.

At rank zero or one \(H\) is discrete and only finitely many oriented states in the orbit meet the bounded hosts, after reorientation by the finite representatives. D3 disjoint layers then have no positive escaping mass. At rank two choose a \(\mathbb Z\)-basis \(a,b\) with \(a>0\), so \(b/a\) is irrational. Write the height of a reoriented state as
\[
                      c+ma+nb.
\]
For all states of \(\mathcal O_N\), \(|n|\le M(N+L_0)\) for a finite positive integer \(M\), the maximum absolute \(b\)-coordinate of a projected increment. No bound on \(m\) is needed after test functions restrict the heights.

For any continuous compactly supported \(\phi\ge0\) on the physical plane, undo \(r_\sigma\), and let
\[
  F_\sigma(h)=\int_{\{x:\nu\cdot x=h\}}\phi(r_\sigma x)\,d\mathcal H^1(x).
\]
It is continuous compactly supported, and \(\int F_\sigma(h)\,dh=\int\phi\,dx\). Its periodization \(s\mapsto\sum_{m\in\mathbb Z} F_\sigma(c+s+ma)\) is continuous of period \(a\). For each \(\sigma\) the sum of \(\phi\) along all lines represented by that index is at most the sum of this periodization at \(s=nb\) for \(|n|\le M(N+L_0)\); any duplicate states only increase the bound. Equidistribution of the irrational rotation \(s\mapsto s+b\bmod a\) gives
\[
 \limsup_{N\to\infty}\frac1N
     \sum_{(\ell,\nu_\ell)\in\mathcal O_N}\int_{\ell}\phi\,d\mathcal H^1
       \ \le\ C_{\mathcal O}\int_{\mathbb R^2}\phi\,dx,
 \qquad C_{\mathcal O}=\frac{2M\,|\{\sigma\}|}{a}.
\]
This is a bound for the full affine orbit in the actual bounded-height window, rather than an equidistribution assumption on a selected dynamical path. A positive escape may choose highly nonuniform line states; the bound gives absolute continuity of its Cesàro limits anyway.

## 2. Joint limits retain infinity, not only boundary membership

Fix any measurable positive-mass subset \(E\) of the positive and negative escaping endpoints, with mass \(m>0\), and traverse negative rays backward. Let \(x(\omega)\) be the tagged physical root on a true side and \(y_k(\omega)\) its tagged point at depth \(k\ge1\), with one carrying label \(i_k\) at that depth (take the entered label). Form the finite measures of total mass \(m\)
\[
 \rho_N=\frac1N\sum_{k=1}^N (x,y_k,i_k)_*(\lambda|_E)
\]
on the compact tagged product of hosts and label set. Take a weak limit \(\rho\). Its first marginal is unchanged, dominated by the arclength sum on the finitely many oriented seed sides. Its second marginal lies in the closed carrying frontier \(F_{P,i}\) at each tag. D3's pairwise disjoint measure-preserving escaping layers, with exact line/arclength marginal, bound for each nonnegative continuous test on a carrying tag the second marginal of \(\rho_N\) by the scaled line sum of §1. Thus for each \(P,i\) the limiting second marginal is dominated by \(C_{\mathcal O}\,dx\) on the plane. In particular the second marginal is not just a weak limit supported on a union of null boundary slices: it is absolutely continuous, and at least one tag has positive area.

To show these points have infinite physical orbit, first discard from the root sides the countably many points fixed by any actual isometry not fixing their straight line pointwise. This exception is arclength-null: the group is countable, and every nonidentity isometry not fixing a given line pointwise has at most one fixed point on that line. Away from it the actual root stabilizer is at most the identity and reflection in the line. Infinitely many distinct tagged actual ray frames therefore give infinitely many tagged physical orbit points of \(x\). Thus the first marginal of every \(\rho_N\), and of \(\rho\), has infinite physical orbit almost everywhere.

Write \(R\) for the relation “two tagged physical points belong to one actual closed-owner orbit.” Every sampled \((x,y_k)\) is in \(R\), so any joint limit is supported by its closure. If \(y\) has a **finite** physical orbit \(Q\) and \(x\notin Q\), then \((x,y)\notin\overline R\). Indeed surround the finitely many tagged orbit points by sufficiently small common-radius disks, avoiding every closed label absent at each center. Each legal move out of any disk must be among the incident labels at that center and takes the disk to its mate disk. The resulting disk union and its complement are saturated under the actual bidirectional moves. Choose the radius also to keep a neighborhood of \(x\) outside the disk union. This yields a product neighborhood of \((x,y)\) missing \(R\). Since the limiting first marginal almost surely has infinite physical orbit, its second marginal cannot charge any finite-orbit \(y\). The finite and infinite orbit sets are Borel by the countable legal-word tests for orbit size. Consequently the positive planar area in §1 is area of points of **actual infinite physical orbit**, not merely an area supported on accumulated boundary points.

In particular with \(I_P\) the infinite physical orbit set,
\[
          m_+(\mathcal O)+m_-(\mathcal O)
              \ \le\ C_{\mathcal O} \sum_{P,i}|F_{P,i}\cap I_P|_{\rm area}.
\]
A finite total planar area of bad and good frontiers is automatic in the bounded hosts, but their area need not vanish.

## 3. Bad-only refinement and exact exclusions

For a measurable positive escaping subset using only bad edges, repeat §2 with the **bad-only graph**, which uses the closed transported bad tags as edge domains. The disk isolation proof applies verbatim with these closed domains; the root stabilizer argument is unchanged. The second marginal at each labelled tag is now supported on \(B_{P,i}\) and almost surely in the infinite physical bad-only orbit set. Thus a bad-only escape forces positive planar area of infinite bad-only orbits.

For example, when the full triple contact has no nondegenerate straight interval in the actual orbit's directions, the R16 finite closed-owner trace on each full straight carrier makes the full triple trace finite on that carrier. Pull its points back along countably many actual carriers and words, and discard the arclength-null seed exceptions. Outside full triple contact the D3 pair are the only two closed owners. Double bad coverage and transport give the dichotomy of a wholly good and a wholly bad ray, just as for finite full triple contact. Under these no-straight hypotheses a positive bad escaping mass is therefore impossible if the individual bad sets are plane null. If good frontier portions also have total finite arclength, the original D3 disjoint-layer length bound excludes good escapes, even without assuming finite full triple sets. More generally plane-null full frontiers alone already exclude **all** escapes on rank-at-most-two projected orbits by §2, without any assumptions on the full triple contacts.

Neither the plane-null boundary premise nor projected rank two follows from the general wild-boundary model. The argument does not rule out positive-area infinite physical orbits. Higher projected rank can give superlinear counts of reachable bounded-height lines; in that setting the averaging estimate above is not asserted.
