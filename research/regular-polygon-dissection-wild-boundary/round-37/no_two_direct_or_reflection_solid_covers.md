# Two mutual solid covers are impossible for a direct relative motion, or for a reflection

Let \(S,T\) be distinct-side-count, equal-area closed regular polygons. After composing both target maps with the inverse of the first one, write the retained isometries as \(1,g\). Even the two purely geometric conditions
\[
 S\subset T\cup g^{-1}T,\qquad T\subset S\cup gS                                      \tag{1}
\]
are incompatible if \(g\) is orientation preserving or is an ordinary reflection. This does **not** assume a partition, an area allocation, disjoint interiors of masks, regularity of pieces, or a generic stance. A nonzero glide reflection is *not* covered by this proof.

Equivalently one of the true rims has a nonempty open subarc at strictly positive distance (after shortening to a compact subarc) from both opposite retained shapes. Indeed, if two closed convex sets cover a convex polygon's entire rim, they cover its interior as well: either one covers the rim or the two rim traces meet by connectedness; cone from a common point to the rim. Apply this separately to both inclusions. Any actual three-material witness must therefore use the omitted material *exclusively against even the two solid masks* on an open rim interval in at least one placement. When all three motions have the same orientation sign, the conclusion applies separately to each omission. This strengthens the incidence conclusion of [R36 outer contributions](../round-36/extreme.md) for these motion types, and does not replace its quantitative allocation estimates. The tag of the forced interval may vary with the omitted material. It does not by itself exclude a three-material witness.

Interchanging the hosts replaces \(g\) by \(g^{-1}\); we may take \(3\le n<m\) with \(S\) the \(n\)-gon. Denote circumradius, apothem, edge length by \(R_k,r_k,s_k\) at fixed area \(A\), and put \(\alpha=\pi/n,\ \beta=\pi/m\). Thus \(s_k^2=4A\tan(\pi/k)/k\) strictly decreases and \(r_k^2=A/(k\tan(\pi/k))\) strictly increases to \(A/\pi\). The angle \(\pi-2\pi/m\) is strictly larger than \(\pi-2\pi/n\).

## 1. Two elementary widths

For an odd polygon with a specified horizontal upper side the vertical width is
\[
 H_k=R_k(1+\cos(\pi/k)).
\]
At equal area this width decreases strictly with \(k\), and exceeds \(2\sqrt{A/\pi}\). In fact its square is \((A/\pi)\,a(1+\cos a)^2/(\sin a\cos a)\), \(a=\pi/k\). Its logarithmic derivative with respect to \(a\) is
\[
 (1/a-\cot a)+(\tan a-2\tan(a/2))>0.
\]
Here \(\tan a>a\), and \(\tan a-2\tan(a/2)=\sin a(1-\cos a)/[\cos a(1+\cos a)]>0\). Its limit as \(a\downarrow0\) gives the asserted width comparison. For an even polygon supported on a horizontal side its vertical width is instead \(2r_k<2\sqrt{A/\pi}\).

## 2. Translation

For \(g=1\) the inclusions identify the polygons. For translation by a nonzero vector \(v\), project perpendicular to \(v\). The projected intervals must coincide. At either endpoint of this interval the two exposed faces are either both edges or both singletons: one segment cannot be covered by two points. In the singleton case each exposed vertex has exactly one possible matching vertex among the two copies in each direction, because \(v\ne0\). By positive distance from the other copy the two actual host germs, hence their interior angles, coincide, which is impossible. If both exposed faces at both endpoints are edges, both polygons are even, their parallel-side widths \(2r_n,2r_m\) differ, and the same conclusion follows.

## 3. Rotation

Let \(g\ne1\) rotate about \(O\). Both maximum radii about \(O\) agree by (1); they are positive. Denote by \(S_*,T_*\) the two finite sets of maximizers. They consist of true vertices. At each \(y\in T_*\) both candidate source vertices \(y,g^{-1}y\) must occur in \(S_*\). A missing candidate leaves a neighborhood in which the larger target cone is to be covered by just one smaller source cone, impossible. Conversely \(S_*\subset T_*\cup g^{-1}T_*\).

If \(O\) is the target center, all \(m\) vertices belong to \(S_*\), impossible. Otherwise \(T_*\) has one vertex or two adjacent vertices (maximize the scalar product with the direction away from \(O\) in the target circumcenter coordinates). Two adjacent target vertices are only \(s_m<s_n\) apart, and cannot both be vertices of \(S\). Thus \(T_*=\{y\}\) and \(S_*=\{x,y\}\) where \(x=g^{-1}y\ne y\). In particular \(O\) is not the source center and \(x,y\) are adjacent. The source circumcenter and \(O\) lie on the perpendicular bisector of \(xy\); \(O\) lies strictly on the ray from the source center *away* from the midpoint of its farthest edge \(xy\). Therefore the smaller angle \(\omega=\angle xOy\) lies in \((0,2\alpha)\). Up to mirroring the drawing put \(xy\) horizontal at the top, \(x\) at its left end, \(y\) at its right end; \(g\) rotates clockwise by \(\omega\).

The target sector at \(y\) is **exactly** the union of the \(S\)-sector at \(y\) and the \(gS\)-sector at \(y=gx\). Inclusion in that union is (1). The reverse germs follow because \(T_*\) has just the one point: at each of the two source extremals only the candidate going to \(y\) is available, locally as well. The two source sectors of width \(\pi-2\alpha\) have their inward bisectors at relative angles \(\pm(\alpha-\omega/2)\) about \(yO\). Their outer boundary rays are the segment towards \(x\) and its reflected counterpart towards \(gy\) (these are the two decorated copies of the far source edge). Since their union is the target sector its width gives
\[
 \pi-2\beta=(\pi-2\alpha)+(2\alpha-\omega),\qquad \omega=2\beta.
\]
In particular the inward target bisector is \(yO\). The orbit of \(y\) is the vertex set of a regular \(m\)-gon \(W\) of side \(s_n=|xy|\). The target is exactly the positively homothetic copy of \(W\) centered at its vertex \(y\) with ratio \(s_m/s_n\): it has that vertex, that inward bisector and the given length. Its copy \(g^{-1}T\) is the corresponding homothetic copy at \(x\). Thus the two target copies are *horizontal translates* whose horizontal upper sides sit respectively at the right and left ends of the same source side \(xy\). Likewise \(S\) and \(gS\) have at \(y\) true edges lying on the two target edge lines there.

If \(n\) is odd, the source vertical width \(H_n\) is larger than the common vertical width of these horizontally translated target copies (either \(H_m\) or \(2r_m\), by §1). This contradicts the first cover.

If \(n,m\) are even, the vertex of \(T\) opposite \(y\) is at inward normal distance \(2r_m\) from **each** of the two target edge lines at \(y\). Each covering source copy is supported by the respective line and reaches depth only \(2r_n\). This vertex belongs to neither.

For even \(n\) and odd \(m\), write \(c=\cos\beta\). The midpoint \(q\) of the target edge opposite \(y\) is at distance \(R_m(1+c)\) from \(y\) along the inward bisector. Consequently its depth below either of the two incident support lines is \(R_m(1+c)c\). As before (1) requires
\[
             R_m(1+c)c\le 2r_n.                                           \tag{2}
\]
Now use the source vertex vertically below \(y\), the right end of the *bottom* source side. Its depth below \(xy\) is \(2r_n\). Each of the two odd target copies has a unique bottom vertex, vertically below its top-side midpoint, with depth \(R_m(1+c)\). The horizontal displacement of that bottom vertex from the right-hand vertical is \(s_m/2\) for the right copy and \(s_n-s_m/2>s_m/2\) for the left. A bottom-incident supporting side rises at angle \(\beta\) above the horizontal on each side of a bottom vertex. Thus every point in either target copy on the given vertical is at depth at most
\[
 R_m(1+c)-(s_m/2)\tan\beta=R_m(1+2c-1/c).
\]
For the first cover, \(2r_n\) must not exceed this upper bound. But the left side of (2) minus this upper bound is \(R_m(1-c)^2(1+c)/c>0\). This finishes the rotation argument.

## 4. Ordinary reflection

Let \(g\) reflect in a horizontal line. The two inclusions imply
\[
 S\cup gS=T\cup gT.
\]
The leftmost and rightmost abscissae coincide for the two hosts. At each one both exposed faces have the same type, edge or vertex, since reflecting a singleton can produce at most two points. If both extremities are edges, both polygons are even with distinct widths \(2r_n,2r_m\). If exactly one extremity is an edge, both polygons are odd with distinct widths \(H_n,H_m\).

It remains that all four extremities are single vertices. At each target extreme point the larger angle needs both candidate source sectors. The extreme source vertex is unique, so the two candidates coincide at a point of the reflection axis; both hosts thus share the same left and right axis vertices. For a regular \(k\)-gon their joining horizontal chord is of length \(2R_k\) for even \(k\), or \(2R_k\cos(\pi/(2k))\) for odd \(k\): the angles of the two extremal radius vectors are opposite when \(k\) is even and differ from opposite by exactly \(\pi/k\) when odd, by uniqueness of each directed maximizer. At either end, the angle between the inward bisector and the horizontal chord is therefore 0 or \(\pi/(2k)\), respectively. The union of the vertex sector with its reflected sector is a single sector (in the triangle limiting case the sectors share a boundary ray). Its opening is \(\pi-2\pi/k\) for even \(k\), \(\pi-\pi/k\) for odd \(k\). Equality of the two reflected unions forces equal openings; for \(n<m\) the only possible counts are odd \(n\), even \(m=2n\). But at equal area \(R_{2n}=R_n\sqrt{\cos(\pi/n)}\), whereas \(\cos(\pi/(2n))>\sqrt{\cos(\pi/n)}\). The two horizontal chords then have different lengths. This contradiction completes the proof.

**Scope.** A positive rim interval in one of two placements is a local geometric fact, not a positive signed defect, a full triangle–square exclusion, or a four-component proof. In a mixed triple the same-orientation pair always gives one such forcing; an orientation-reversing relative map that is a genuine glide is a separate question.