# Angular concentration refinement to bad support dispersion

Use the notation and assumptions of [quantitative bad overlap dispersion](bad_overlap_dispersion.md). Let \(d_P=\operatorname{diam}(\operatorname{conv}B_P)\), \(L=d_S+d_T>0\), and
\[
 e_{P,i}=\frac{1}{2\pi}\int_0^{2\pi}\delta_{P,i}(\theta)\,d\theta,\qquad
 A_0=\sum_{P,i}e_{P,i}.
\]
Each deficit satisfies \(0\le\delta_{P,i}\le d_P\) since a point of \(B_{P,i}\) is within \(d_P\) of every maximizer from \(B_P\). If \(d_P=0\), all the corresponding deficits vanish and terms with this diameter are simply omitted. At most one deficit is positive for each direction, so \(A_0\le L\). If \(L=0\), equality of the bad hulls would already give a common fixed point in contradiction to the displacement bound.

For any nonnegative angular function bounded by \(d>0\) and of mean \(e\), its largest possible first harmonic in a chosen direction is obtained by putting the value \(d\) on the centered arc of length \(2\pi e/d\), and zero outside it. This follows directly by subtracting the cutoff value of the cosine when comparing two equal-integral functions: the cosine-minus-cutoff is positive exactly on that arc. Choosing the direction of the harmonic itself, the Steiner shift is therefore at most
\[
          \frac{2d}{\pi}\sin\!\left(\frac{\pi e}{d}\right).
\]
At a center-displacement maximizing label \(i\ne1\), apply this bound to labels \(1,i\) in the two placements exactly as in the dispersion note. Weighted Jensen for the concave sine on \([0,\pi]\), with weights \(d_P\) for each of the two labels, and the monotonicity of the sine up to \(\pi/2\) give
\[
 \varepsilon_*
      \le \frac{4L}{\pi}\sin\!\left(\frac{\pi A_0}{2L}\right),\qquad
 A_0 \ge \frac{2L}{\pi}\arcsin\!\left(\frac{\pi\varepsilon_*}{4L}\right)
            > \frac{\varepsilon_*}{2}.
\]
If an arcsine argument would exceed one, the first inequality already excludes that configuration. This is only a sharpening of the bad convex-hull dispersion test, not a new assertion about seam area.
