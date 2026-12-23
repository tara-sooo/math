# An actual opposite-side hit leaves its rear square corner clear of the other tip images

**Triangle–square theorem.** Normalize the common area so the square is \(Q=[0,1]^2\). Suppose one realized material \(i\) meets the closed side opposite its own equilateral-triangle vertex. The image \(y_i\) of this vertex is in a small tile near a unique square corner \(O\), called its *rear corner*, and an actual opposite-side hit maps into the diagonally opposite tile. **Neither of the other two tip images is within Euclidean distance \(1/10000\) of \(O\).** In particular, if a different material's triangle tip lands at a true square corner, that corner cannot be the rear corner of \(i\). This conclusion does not require the other material to be remote, to send its tip exactly to the rim, to have a tangent supporting ray, or to have a prescribed orientation. It is independent of the combined three-interior-tips and single-rim-tip exclusions; it is not a proof that every opposite-side contact is impossible.

We give an elementary proof, without a continuous parameter sweep. The only material-topological input beyond disjoint interiors and the unique owner of each tip is the source-arm degeneracy lemma: if \(i\) is remote, the other two cores intersect only in \(i\). Mirrors of every slot are allowed.

## 1. The two compelled sectors

Write \(h=3^{1/4}\), \(L=2/h\) for the source altitude and side. Apply a square symmetry so \(O=(0,0)\). Put \(y_i=(s,t)\) and \(n=(a,b)=(\cos\theta,\sin\theta)\) for the unit inward axis of the \(60^\circ\) source cone in the target. The [one-remote source-cap lemma, §§1–3](triangle_square_distinct_remote_corner_tiles.md) gives
\[
 a,b>0,\qquad as+bt\le \Delta=a+b-h,\qquad (s,t)\in[0,\infty)^2.
\]
Indeed the image of an actual opposite-side hit has inward-axis projection \(h\) from \(y_i\); both endpoint coordinates therefore differ by at least \(\sqrt{h^2-1}\). This gives the two corner tiles, and an axis of nonpositive coordinate could not supply the needed height from this rear tile. In particular \(a,b>.39\): subject to \(a^2+b^2=1\), \(a+b\ge h\), their smaller possible value is \((h-\sqrt{2-h^2})/2>.39\). Also
\[
                 |(s,t)|<.145.                                      \tag{1}
\]
For example \(\Delta<.145a,.145b\) by Cauchy–Schwarz and \(\sqrt{1+.855^2}<h\); test the two nonzero extremities of the triangular offset region for the Euclidean norm.

The actual open material at \(y_i\) contains its entire open \(60^\circ\) sector of radius
\[
               d_0=L-\sqrt2>.105.
\]
Each other inverse square contains its own source vertex and has diameter \(\sqrt2\). For *each other* apex \(y_j\) its own \(60^\circ\) sector is compulsory to radius
\[
               R>.215.                                               \tag{2}
\]
Precisely one may use \(R=L\min\{\cos(\theta-\pi/6),\sin(\theta+\pi/6)\}-1\), as in the cited cap lemma (the parameter there may be measured from the other axis; the minimum is symmetric). Each square-support cap about the other vertex is entirely its own material, since it is a connected component outside the remote inverse square and the two nonremote cores cannot meet there. This is why (2) is about an *actual* remote, not just an intersecting geometric mask. The estimates on the compulsory radii involve no perimeter or boundary measure of a material.

## 2. Nominal ray crossing

Write \(u=(u_x,u_y)=(\cos(\theta-\pi/6),\sin(\theta-\pi/6))\) for the lower true ray of \(i\). Its intersection, with the line through the origin of angle \(\pi/3\), has signed forward length
\[
        d=\frac{t-\sqrt3 s}{2a},\qquad x_{\rm hit}=s+d u_x.          \tag{3}
\]
This uses \(\sqrt3u_x-u_y=2a\). In particular
\[
 d\le\frac{\Delta}{2ab}
      =\frac{x-h}{x^2-1}\le\sqrt2-h<.099,\qquad x=a+b\in[h,\sqrt2].
 \tag{4}
\]
The last ratio is increasing there: the derivative numerator is \(-x^2+2hx-1=h^2-1-(x-h)^2>0\). The following bound holds on the **entire** offset triangle, even for negative signed lengths:
\[
                 2(s+d u_x)<.198.                                  \tag{5}
\]
The expression is affine in \(s,t\). It is zero at the origin, less than \(.198\) at \((0,\Delta/b)\) by (4), and at \((\Delta/a,0)\) equals \((\Delta/a)(2-\sqrt3\,u_x/a)\). Here \(u_x\ge1/2\), \(a\le1\), and \(\Delta/a<.145\), giving an upper bound below \(.165\), also when the coefficient is negative. The reflected statement holds with both coordinates exchanged.

At an exactly coincident rear corner, any inward \(60^\circ\) cone lying in the square quadrant contains every direction strictly between \(30^\circ\) and \(60^\circ\). Formulas (3)–(5), and their reflection, express the positive slack in reaching that central angular sector from the remote cone. We give numerical slack for nearby tips also, since strict clearance is more useful than just excluding the corner itself.

## 3. Perturb the second apex without any tangency assumption

Suppose \(|y_j|\le.0001\). Every bounding unit ray \(w\) of its forced sector (2) satisfies \(w_x,w_y\ge-.0001/.215\), by taking closed limits at radius \(.215\) inside \(Q\). Thus its arc of directions is inside \([-.001,\pi/2+.001]\), angles in radians. Its length is exactly \(\pi/3\); in particular its **interior** contains every direction from \(\alpha=\pi/6+.002\) to \(\beta=\pi/3-.002\), inclusive.

Take a step \(.0005 n\) from \(y_i\) into the interior of its cone. In coordinates relative to \(y_j\) the resulting vector is \(z=(s,t)+e\), \(|e|\le.0006\). Its two coordinates are strictly positive since \(a,b>.39\). If its direction is between \(\alpha\) and \(\beta\), this point is in the interiors of the compulsory sectors of both labels, by (1)–(2), which is impossible. If not, exchange the coordinates if necessary so that its angle is above \(\beta\); all the previous bounds hold after exchange. Move forward along the lower ray direction \(u\) to the line from \(y_j\) at angle \(\beta\). Put \(m_\gamma=(-\sin\gamma,\cos\gamma)\). The travel length and its nominal comparison are
\[
       d'=\frac{m_\beta\cdot z}{\sin(\beta-\theta+\pi/6)}>0,
       \qquad d=\frac{m_{\pi/3}\cdot(s,t)}{a}.
\]
The denominator in \(d'\) is at least \(a-.002\); the two numerators differ by at most \(.145\cdot.002+.0006=.00089\), and the denominators differ by at most \(.002\). Since its perturbed numerator is positive we have \(d>-.00089/a\), and (4) gives \(|d|<.099\). In particular
\[
             |d'-d|\le\frac{.00089+.099\cdot.002}{.39-.002}<.0029 .
\]
The path uses less than \(.0005+.099+.0029<.105\) from \(y_i\). Its endpoint is strictly inside the remote cone because the initial step was along the inner axis and the later displacement is along its closed lower ray. The endpoint relative to \(y_j\) has positive \(x\) coordinate \(z_x+d'u_x\). Its direction is exactly \(\beta\), strictly inside the other cone, and \(\cos\beta\ge1/2\). Hence its distance from \(y_j\) is at most
\[
       2(z_x+d'u_x)\le 2(s+d u_x)+2(.0006+.0029)<.205<.215
\]
by (5). The point is in both different material interiors. This contradiction proves the stated closed \(1/10000\) exclusion. The radius is not optimized.

In a search with one remote and a different genuine corner-landing tip this removes all choices of that tip's orientation at the rear corner at once, without a forward-corner allocation, signed angle, or a Hall test. It cannot exclude a different corner or a remote whose companions lie well away from the rear.
