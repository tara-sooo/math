# Sharp arithmetic limitation of \(1/t\) Fourier almost-periods

The Fourier direction and support-height arguments use a sequence of frequencies whose translation phase errors are \(O(1/t)\) on a near-normal ray. In a full quartic cyclotomic translation module this bounded-product sequence exists **exactly in aligned directions**. Thus this particular proof cannot be extended to arbitrary directions merely by improving a lattice-point selection. The result does not obstruct Fourier methods that need a weaker phase rate coupled to stronger decay or another identity for actual allocations.

Let \(K=\mathbb Q(\zeta_q)\), \(q\in\{5,8,10,12\}\), and suppose the actual translation module \(\Lambda\subset vK\), \(v>0\), is finitely generated and spans \(vK\) over \(\mathbb Q\). Fix any \(\mathbb Z\)-basis \((\lambda_i)_{i=1}^4\) of \(\Lambda\), and put
\[
 \delta(\xi)=\max_i\left\|\frac{\xi\cdot\lambda_i}{2\pi}\right\|_{\mathbb R/\mathbb Z}.
\]
The choice of basis changes only constants. If \(|\xi_j|\to\infty\), \(\xi_j/|\xi_j|\to\eta\), and \(|\xi_j|\delta(\xi_j)\) is bounded, then \(\eta\) is parallel to a nonzero element of \(K\), equivalently \(\eta^2\in K\). Conversely every such \(\eta\) has an exact-ray sequence with that bound by the projected-rank-two argument. In particular in any unaligned limiting direction the product \(|\xi|\delta(\xi)\) necessarily tends to infinity.

## 1. Dual embeddings and the real unit

Set \(O=\mathbb Z[\zeta_q]\) and choose a positive integer \(D\) with \(DvO\subset\Lambda\), possible by comparing rational bases of the two rank-four modules. The phase errors for a fixed basis of \(DvO\) are at most a constant times \(\delta\). Let the two nonconjugate complex embeddings of \(K\) be the physical one and the other embedding \(x\mapsto x'\). The embedded group \(\{(a,a'):a\in O\}\subset\mathbb C^2\) is a full lattice: its integral basis embedding matrix is invertible, for example by the distinct embeddings of the powers of \(\zeta_q\). Its ordinary real dot-product dual is also a full lattice. More explicitly this dual consists of the points \((2b,2b')\) with \(b\) in the fractional trace-dual \(O^\#=\{b\in K:\operatorname{Tr}_{K/\mathbb Q}(\bar b\,O)\subset\mathbb Z\}\). The two coordinate pairings add to exactly that trace. The formula gives the whole dual by nondegeneracy of the trace pairing over \(\mathbb Q\); a fixed positive integer makes \(O^\#\) integral.

The four dot products of \((Dv\,\xi/(2\pi),0)\) with the basis elements of the embedded lattice lie within \(C\delta(\xi)\) of integers. Taking nearest integers in these four real coordinates and inverting the fixed basis matrix gives a dual lattice point \((x,y)\) with
\[
        \big|x-Dv\,\xi/(2\pi)\big|+|y|\le C'\delta(\xi).
\]
In particular \(|x|\) is comparable to \(|\xi|\) at large frequencies.

Choose a unit \(u>1\) in the real quadratic subfield with \(|u'|=u^{-1}\) and with \(u,u^{-1}\in O\). Use \((1+\sqrt5)/2\) at \(q=5,10\), \(1+\sqrt2\) at \(q=8\), and \(2+\sqrt3\) at \(q=12\); the formulas from \(\zeta_q+\bar\zeta_q\) (or the primitive order-five root for \(q=5,10\)) show membership in \(O\), and their quadratic norms are \(\pm1\). The map \((x,y)\mapsto(u x,u' y)\) preserves the dual lattice, since multiplication by \(u\) preserves \(O\) in the trace pairing. Normalize by a power so \(1\le|u^k x|<u\). The new \(|(u')^k y|\) is at most \(|x||y|\), which is \(O(1)\) if \(|\xi|\delta\) is bounded. Only finitely many dual lattice points lie in that compact box. The physical direction is preserved by the normalization, so any limit of \(\xi/|\xi|\) is the direction of one of their nonzero first coordinates in \(K\). This proves necessity. Sufficiency follows from \(\eta\cdot\Lambda\subset (v/|w|)K^+\) for \(\eta=w/|w|\), hence projected rank at most two. The equivalence \(\eta\parallel K^\times\Longleftrightarrow \eta^2\in K\) is the elementary calculation in the support-height note.

## 2. Quantitative obstruction for rational-angle normals

Let \(\xi=t\eta+s\tau\), where \(t\to+\infty\), \(\tau\perp\eta\) is unit, \(s\) is bounded and \(\theta=\eta^2\notin K\) is a root of unity. Put \(m=[K(\theta):K]\ge2\). With constants depending on the module and direction, at large \(t\) one has
\[
                 (|s|+\delta(\xi))\,(t\delta(\xi))^m
                      \ \ge c\,t. \tag{3}
\]
In particular a bounded transverse strip requires \(\delta(\xi)\gtrsim t^{1/m-1}\), and if \(s\to0\) and \(\delta\to0\) then \(t^{1-1/m}\delta\to\infty\).

Indeed normalize the dual lattice point as in §1, with physical magnitude between 1 and \(u\) and internal magnitude \(O(t\delta)\). Represent it by a number of \(O^\#\) and multiply by a fixed integer to get an algebraic integer \(a\in K\). Its physical magnitude is bounded above and below by positive constants. The angular error of its physical direction from \(\eta\) is \(O((|s|+\delta)/t)\). The nonzero algebraic integer \(z=\theta\bar a-a\) in \(K(\theta)\) has physical absolute value at most \(C(|s|+\delta)/t\); nonzero follows because otherwise \(\theta=a/\bar a\in K\). Its physical conjugate has the same absolute value. Among the other embeddings, the \(2m\) restricting to the internal pair of complex embeddings of \(K\) have magnitude \(O(t\delta)\), since all conjugates of the root of unity \(\theta\) have modulus one and the field is cyclotomic with commuting conjugation. The remaining physical embeddings are bounded in absolute value independently of \(t\). The absolute algebraic norm is a nonzero integer, so
\[
       1\le |N_{K(\theta)/\mathbb Q}(z)|
         \le C\left(\frac{|s|+\delta(\xi)}t\right)^2
                     \max\{1,t\delta(\xi)\}^{2m}.
\]
The product \(t\delta\) tends to infinity by §1 for this direction, giving (3).

For the charged \(C_5\) example with \(\eta=e^{i\pi/4}\), \(\theta=i\) and \(m=2\) (the fifth cyclotomic field's only quadratic subfield is real). Thus even this concrete rational-angle unaligned normal has a \(t^{-1/2}\) lower bound on phase error in a bounded transverse strip; the \(1/t\) Fourier certificate is not available. This is a limitation of the certificate, not of the desired geometric theorem.
