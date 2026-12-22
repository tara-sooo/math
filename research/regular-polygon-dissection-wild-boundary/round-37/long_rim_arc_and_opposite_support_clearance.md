# A long actual outer arc and the opposite supporting lines

**Scope.** Two regular polygons of equal area, the smaller *number* of sides \(n\ge4\) and the larger \(m>n\). We work in a hypothetical three-core witness with the three actual connected open materials and their regular closures, arbitrary rigid motions/reflections, and no boundary regularity. These are geometric restrictions on such a witness, not the desired contradiction for all pairs.

Write \(P\) for the \(n\)-gon, \(Q\) for the \(m\)-gon, \(C_i\) for the source cores, and \(D_i=f_i^{-1}Q\) for the full inverse feasible masks. Let \(R_n,R_m\) be the circumradii of the two hosts and \(r_n\) the smaller-count host's inradius; thus \(r_n=R_n\cos(\pi/n)\). Parameterize the smaller host's rim by arclength in units of its side.

1. A single actual material always contains **two adjacent true vertices and their full intervening side** for every \(n\ge4\). For \(n\ge7\) one actual closed material contains a contiguous true rim arc of length **strictly greater than \((n-1)/3\)**. Either an arc has length at least \(n/3\), or a core has a vertex-free rim component, or there is an *exclusive* true rim arc containing \(\lfloor n/2\rfloor\) consecutive vertices (with small open end margins).
2. If \(m\ge 2n\), the whole \(D_i\) of **any** core owning two adjacent true vertices misses at least one of the nearest true supporting lines opposite their chord. For even \(n\) the specified opposite line is the unique parallel side line. For odd \(n\) the nearest normals to the reversed chord normal are the two neighboring true normals, and at least one of the two corresponding lines is missed. The clearance is strictly positive. This is a support restriction on one of the original moves, not an arbitrary cut of the labels.
3. For the square the corresponding opposite true side's *infinite support line* is missed already for **every** \(m\ge5\). In side-one coordinates the height of the entire \(D_i\) measured toward the opposite side from the held unit edge is at most \(2/\sqrt5\) for \(m=5\) and at most \(R_m+\sqrt{R_m^2-1/4}<1\) for \(m\ge6\).
4. More generally fix \(\lambda>\sqrt2\). For all sufficiently large \(n\) and all \(m\ge\lambda n\), one of the long-arc owners in (1) misses a nearest opposite true supporting line of the chord of approximately \(n/3\) full consecutive sides that it owns. No angular-group hypothesis is used. No uniform finite Hall rank is claimed.

## 1. Forcing the arc

The equal-area circumradius satisfies
\[
 R_k^2=\frac{2|P|}{k\sin(2\pi/k)} .
\]
It decreases strictly with \(k\ge3\), by \(\sin x/x\) strictly decreasing on \((0,\pi)\). Hence any one actual core is inside a closed disk of radius \(R_m<R_n\), possibly translated. Its set of true \(P\)-vertices lies in an *open* semicircle: if \(p\) is such a vertex and \(c\) the disk center relative to the true polygon center, \(2c\cdot p\ge R_n^2+|c|^2-R_m^2>0\).

The [actual finite-contact ledger, §2](../round-14/finite_contact_ledger.md) shows that each nonempty \(T_i=C_i\cap\partial P\) has at most two components, closed arcs or points. If all \(T_i\)'s are connected or empty, at least one has length at least \(n/3\) by coverage. Suppose instead a \(T_i\) has two components. Its two open complementary gaps belong **exclusively** to the other two colors, one per gap. Indeed by that same ledger \(\operatorname{int}P\setminus C_i\) has precisely the two connected components \(U_j,U_k\). No gap point can have both \(j,k\): a small relative half-disk missing \(C_i\) would connect points of both interiors. Nor can the two gaps be assigned to the same color. Join one point of either gap by an interior crosscut through that color's open domain using its exclusive collars. The two rim arcs between the crosscut ends meet different components of \(T_i\), so this crosscut would disconnect the connected \(C_i\) that avoids it. Convexity gives the same proof at a host corner using its sector in place of a half-disk.

If one of the two \(T_i\)-components is vertex-free it has length strictly less than one: it is compact and contained in one open true side. The other component and the closures of the two gaps are three actual monochromatic closed arcs whose lengths sum to more than \(n-1\). Otherwise both \(T_i\)-components contain true vertices. In a closed semicircle complementary to the open semicircle just proved, choose a consecutive block of \(\lfloor n/2\rfloor\) true vertices, all missing \(C_i\). None of the rim path from the first to the last through these vertices can belong to \(T_i\): its component would be trapped strictly between two successive missing vertices and so would have no vertex. The entire block is contained in a single exclusive open gap, which extends beyond both end vertices. For \(n\ge7\), \(\lfloor n/2\rfloor-1\ge(n-1)/3\). Each of the three alternatives proves the asserted strict length bound except that a connected full cover gives the even stronger \(n/3\). An arc of length greater than two contains a full side together with its endpoints, proving the adjacent assertion for \(n\ge7\).

Here is a separate, shorter proof that **a full true side** is owned, including all small cases \(n=4,5,6\) where the length bound alone might not imply this. Suppose no one owns a whole true side. Then a single connected rim component of any \(T_i\) can contain at most one true vertex: a connected rim arc containing two would also contain an entire edge between successive true vertices. Since three labels cover at least four true vertices, some label owns at least two of them, hence has exactly two rim components, both vertex-bearing. Apply the exclusive-gap argument above: since \(\lfloor n/2\rfloor\ge2\), one other material owns a whole side after all. This argument avoids any assumption of uniqueness of the marked-vertex owners.

## 2. Outer disk calculation

Center \(P\) at zero. Take two owned vertices separated by \(d\) steps along a true polygonal arc, with \(t=\pi d/n<\pi/2\) the half-angle. (The semicircle bound forbids antipodal endpoints.) Let \(u\) be the unit normal from the origin to their chord midpoint and let \(c\) be the center of the radius-\(R_m\) disk enclosing \(D_i\). Squaring the distances from \(c\) to both vertices gives
\[
 \langle c,u\rangle \ \ge\
 p(t)=R_n\cos t-\sqrt{R_m^2-R_n^2\sin^2 t}>0.                \tag{1}
\]
If the radicand is negative the pair cannot be held in the first place. Let \(\delta\) be the angular offset of a nearest true normal to \(-u\), either \(0\) or \(\pi/n\). Among the (one or two) nearest true normals choose one \(w\) satisfying
\(\langle c,w\rangle\le-p(t)\cos\delta\): in the two-normal case use the one with negative meridional contribution. Therefore the following *explicit* criterion is sufficient:
\[
                 p(t)\cos(\pi/n)>R_m-r_n.                     \tag{2}
\]
Indeed every point of \(D_i\) has \(w\)-support at most \(R_m-p(t)\cos\delta<r_n\). This is strict geometric clearance for the infinite true support line. One may replace \(\cos(\pi/n)\) in (2) by \(\cos\delta\).

For adjacent vertices set \(t=\pi/n,\ c_0=\cos(\pi/n)\). The left-hand side of (2) is decreasing in \(R_m\) and the right-hand side is increasing. At \(m=2n\), \(R_m/R_n=\sqrt{c_0}\). After division by \(R_n\) it suffices to check
\[
  c_0^2+c_0-\sqrt{c_0}>
                     c_0\sqrt{c_0+c_0^2-1}.
\]
For \(n\ge4,\ c_0\ge1/\sqrt2\), and the radicand is positive. The left side is positive there as well: \(c_0^2+c_0\ge 1/2+1/\sqrt2>1\). With \(y=\sqrt{c_0}<1\), the difference of the squares is \(y^2(y-1)^2(y^2+1)>0\). This proves (2) at \(m=2n\), thus also at every larger count. Monotonicity is only needed where the radicand in (1) stays nonnegative, as it must for the owned pair.

In a unit square the two held true adjacent corners may be taken at \((0,0),(1,0)\). The enclosing disk center \((u,v)\) must satisfy \(v\le\sqrt{R_m^2-1/4}\). For \(m\ge6\), \(R_m\le R_6=\sqrt{2/(3\sqrt3)}<5/8\). This gives the asserted strict upper bound on height because \(5/8+\sqrt{(5/8)^2-1/4}=1\). For \(m=5\) use area instead. The greatest area of a triangle contained in a convex polygon is attained at three true vertices (successively maximize its absolute affine determinant in each variable). For a regular pentagon the cyclic gaps of such a triple are \(1,1,3\) or \(1,2,2\). The area as fraction of the area-one pentagon, by three signed cross products, is at most \((\sin(2\pi/5)+2\sin(4\pi/5))/(5\sin(2\pi/5))=1/\sqrt5\), the \(1,2,2\) choice. The triangle from the two given bottom corners and any inverse-pentagon point of height \(u>0\) has area \(u/2\). This proves \(u\le2/\sqrt5\).

## 3. Fixed-ratio consequence

For large \(n\) the arc of section 1 contains two true vertices separated by \(d_n=\lfloor(n-1)/3\rfloor-1\) consecutive intervening unit sides. Choose that subarc regardless of whether the original one is longer, so \(t_n=\pi d_n/n\to\pi/3\). Set \(x=\pi/n\). At \(m=\lceil\lambda n\rceil\), putting \(r=R_m/R_n\), the formula for the equal-area circumradii and the ordinary sine expansion give
\[
     r=1-\tfrac13(1-\lambda^{-2})x^2+o(x^2),\qquad
     r_n/R_n=1-x^2/2+o(x^2).
\]
Using \(p(t)/R_n=(1-r^2)/(\cos t+\sqrt{r^2-\sin^2t})\) we obtain
\[
 \lim_{n\to\infty}\frac{p(t_n)\cos x-(R_m-r_n)}{R_n x^2}
       =\frac{1-\lambda^{-2}}{3\cos(\pi/3)}
          -\left(\frac16+\frac1{3\lambda^2}\right)
       =\frac12-\lambda^{-2}>0 .
\]
The strict sign and monotonicity in \(R_m\) prove (4) for all sufficiently large \(n\) and all \(m\ge\lambda n\). The bound uses real distances and actual material ownership, not any claim that a long closed rim arc travels on a single infinite word.

**Use and limitation.** The clear line removes one entire candidate label from its true rim and an open strip there. This does not itself exclude transport with two other labels in that strip, supply a signed defect in every pose, or prove the problem for both counts at least four.


## 4. Interior transfer of the long rim arc, uniformly in the motion angles

Take \(r\ge1\) consecutive **complete** smaller-host sides in one actual material, guaranteed with \(r\ge\lfloor(n-1)/3\rfloor-1\) for \(n\ge7\) (and at least one side for \(n\ge4\)). Write \(\Gamma\) for this true polygonal arc, in units of one smaller side. Its first transported image in the larger host meets that host's true rim **at most once**. In particular the entire image, including any isolated rim point and endpoints, has a second *actual* closed owner varying between at most two other labels. This was observed by the research lead. Here is a finite-word consequence with no restriction on the angular group, its algebraic field, or how those vary with the edge counts.

The smaller-count host has strictly greater side length, since \(s_k=2\sqrt{\tan(\pi/k)/k}\) at area one. A full segment of that length contained in the larger polygon cannot meet a true supporting line at any relative interior point: it would be contained in that line and hence in one strictly shorter side. All rim hits of the transported arc are therefore among its vertices. Two successive ones would give a true rim-to-rim crosscut in the full frontier union, forbidden by [R16 §1](../round-16/slit_contact_dynamics.md). At every interior-host point the transported frontier is shared with another closed material. Taking limits along the arc gives the same conclusion even at a possible isolated rim hit.

More generally, in **either** host call a tagged frame a complete smaller-host return if the rigid image of the *entire* smaller polygon in that frame equals the current host. This is only possible on the smaller-host tag, with a genuine polygon symmetry after identifying the initial and current frames. The identity is allowed. Consider any actually carried run \(C\) of \(r\) of the original complete consecutive sides of \(\Gamma\). Unless the current frame is a complete smaller-host return, its contact with the true rim is empty, a point, or a subarc of just **one** current side of \(C\). Indeed, parameterized on an embedded arc in the full frontier union, the closed set of rim hits must be an interval: a relative gap bounded by two hits gives the forbidden proper true crosscut. If that interval contains a true bend of \(C\) in its relative interior, a neighborhood of the bend follows two rays of a *true* host corner. A regular polygon has interior angle below \(\pi\); those two rays uniquely specify the interior wedge, and its angle specifies the side count. Thus the host has exactly \(n\) sides. The coincident vertex, wedge and the specified equal-area side length then determine the whole regular polygon. This gives exactly the excluded complete return. A hit at an endpoint of a side or at an endpoint of \(C\) makes no exception to the interval argument.

Given the arriving material on \(C\), each of the other two materials \(A\) has at most three closed contact intervals/points on \(C\). If the intersection is nonempty, both \(C,A\) are connected, and reduced Čech Mayer–Vietoris injects the reduced degree-zero cohomology of \(C\cap A\) into the first cohomology of \(C\cup A\). The latter has rank at most two: every complementary component contains one of the other three connected open colors (including the true exterior), all of which avoid the seam arc, and their union is dense there. A nonempty intersection is compact, so this bounds the number of its components by three. Outside the one possible rim subarc, the two closed contacts cover \(C\), by genuine local interior-host coverage. Consequently one of at most six contact intervals has length at least \((r-1)/6\), in the original side units. Inside it there are at least \(\lfloor(r-1)/6\rfloor-1\) consecutive complete sides whenever this lower bound is positive. Choose the corresponding other label throughout them and apply its actual motion in the correct direction, obtaining a **nonbacktracking whole-subarc step**. On the first visit to the larger host one may use \(r/6\) in place of \((r-1)/6\), since even the possible singleton rim hit is shared.

For clarity, after the first motion let \(r_0\) be the number of sides still carried (initially no loss). Given any \(d\ge0\) for which the last bound below is positive, one obtains either a complete smaller-host return at a positive word time at most \(d+1\) on the remaining run, or a nonbacktracking word of at least \(d+1\) actual moves carrying the same consecutive complete original sides, numbering at least
\[
 r_d\ \ge\ 6^{-d}\bigl(r_0+13/5\bigr)-13/5 .
\]
This is just \(r_{s+1}\ge r_s/6-13/6\) iterated, choosing nested closed runs. A terminal return still carries the entire currently retained run. No claim of distinct physical orbits, aperiodicity, infinite words, closed-badness, or absence of the symmetry alternative is made. In particular this finite-angle-uniform statement is different from the [fixed angular data, infinite bad packet alternative](../round-34/long_infinite_bad_polygonal_packets.md).
