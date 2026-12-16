# Generic hexagon arithmetic cannot prune an open shift box

This is an obstruction to a proposed elimination strategy, not a dissection or a claim that the supported allocations exist. Use the normalized proper-nondiscrete model of R5 and the generic nonhorizontal phase of R6/R8. Work in units of the period d, so the actual maps are id, (x,y)↦(x+a,y+1), and (x,y)↦(x+b,-y), and the translation subgroup is
\[
 \Lambda=\{(r a+2 s b,j):r,s,j\in\mathbb Z,\ r\equiv j\pmod 2\}.
\]
The full group's element with horizontal difference \(r a+s b\) has vertical linear sign \((-1)^s\) and vertical integer shift congruent to \(r\) mod 2.

## 1. Realize the arithmetic conditions for every proposed generic geometry

Let \(J,Y\) be the positive integers with \(J>3Y\), \(J\equiv Y\pmod2\) in R6, and let \(k\ge1\) be admissible, i.e. \(12 k^4<D^2\), where \(D=J^2+3Y^2\). Thus \(d^2=9/D\). Put
\[
 \alpha=\sqrt3/6,\quad G=\gcd(J+3Y,2J),\quad \beta=G\alpha,\quad B=D/G,\quad
 u=\sqrt{D\alpha-k^2}.
\]
The common square area is \(A'=D\alpha\) in these units and its distinguished side is \(t=(u,k)\). The two independent hexagon tiling normals in the R8 orientation are
\[
 n_0=((J+3Y)\alpha,(J-Y)/2),\qquad n_1=(2J\alpha,-Y).
\]
To see the formulas, the first three normalized vertices can be taken as
\[
 (\sqrt3 Y/3,J/3),\quad
 (\sqrt3(J+Y)/6,(J-3Y)/6),\quad
 (\sqrt3(J-Y)/6,-(J+3Y)/6),
\]
then add each successive pair. These normals generate the standard translation lattice in R8 §3.2.

The integer \(B\) is even. Write \(J=g j,Y=g y\) with \(j,y\) coprime. If both reduced numbers are odd, then \(j^2+3y^2\equiv4\pmod8\) while \(\gcd(j+3y,2j)\) has 2-adic valuation 1. If one is even the gcd and \(j^2+3y^2\) are odd, but \(g\) is even by \(J\equiv Y\pmod2\). In both cases integrality follows from the identity below. Set \(q_0=(J+3Y)/G,q_1=2J/G\) and \(y_0=(J-Y)/2,y_1=-Y\). Then \(q_0,q_1\) are coprime and
\[
 q_1 y_0-q_0 y_1=D/G=B.
\]
Since \(B\) is even, there is a unique \(\epsilon\in\{0,1\}\) with \(y_i\equiv \epsilon q_i\pmod2\).

Choose positive integers \(L\equiv\epsilon\pmod2\) and \(M\), and define
\[
 a=\beta/L,\qquad
 b=\frac{u-(k+B)a}{2kM}.
\]
The ratio \(a/b\) is irrational: \(a^2\) is positive rational and \(u^2=D\alpha-k^2\) is irrational, so \(u/a\) is irrational. In particular \(b\ne0\). Both \(n_i\) have horizontal coordinate \(Lq_i a\), with parity \(Lq_i\equiv y_i\), and belong to \(\Lambda\). Moreover
\[
 t=((k+B)a+2kM b,k)\in\Lambda,\qquad
 \lambda=(La+2LMb,L)\in\Lambda,
 \qquad \det(t,\lambda)=BL a=B\beta=D\alpha=A'.
\]
Thus \(\lambda\) equals \(w+\rho t\) with \(w\) the other perpendicular square side chosen so that \(\det(t,w)=A'\). Also \(A'/2=(BL/2)a\) has integral horizontal coefficient, as required by R5. Taking large \(L,M\) shows that these arithmetic data even allow both shifts arbitrarily close to zero.

The parent-level opposite-edge interval matching is also realized. Hexagon sides pair by their normal translation. For the square, sides parallel to \(w\) pair by \(t\). The sides parallel to \(t\) pair by \(\lambda+z t\), \(z\in\mathbb Z\), choosing the shift along each side modulo its side length; there are at most two subintervals after reducing \(\rho\) modulo one. The matchings are actual group translations, independent of the center placements. The paired edges are not claimed to be return paths of the three specified actual moves through dissection pieces. In particular arbitrarily small shifts may violate original planar Hall or cover constraints.

## 2. A dense family of arithmetic-compatible shift pairs

Let \(\Gamma(2)=\{U\in\mathrm{SL}_2(\mathbb Z):U\equiv I\pmod 2\}\), acting on the column \(v=(a,b)^\top\). Replacing \(v\) by \(Uv\) preserves the horizontal integer span and preserves both coefficients modulo 2, because \(U^{-1}\equiv I\pmod2\). It therefore preserves the full actual relative group, including \(\Lambda\) and its reversing coset, and every invariant in §1. It need not preserve the given three individual allowed moves.

For an irrational ratio \(a/b\), two consecutive continued-fraction approximation errors give rows of integral determinant \(\pm1\) whose products with \(v\) simultaneously tend to zero. Change the sign of one row if necessary to obtain determinant 1. Pass to a subsequence with one residue in \(\mathrm{SL}_2(\mathbb F_2)\), and multiply all matrices on the left by the inverse of one fixed representative. This yields \(U_n\in\Gamma(2)\) with \(U_n v\to0\). Their second coordinates are nonzero by the irrational ratio. The even horizontal shears \((a',b')\mapsto(a'+2m b',b')\) now show that the orbit closure contains the entire horizontal axis: round \(m\) to the required real displacement divided by \(2b'\). The closure is \(\Gamma(2)\)-invariant, hence contains the lines in every primitive integer direction \((p,q)\) with \(p\) odd and \(q\) even. Indeed complete that column to determinant 1 by Bézout (the lower entry of the second column is then odd), and add a multiple of the first column to make the upper entry of the second column even. Such line directions are dense, so the closure is \(\mathbb R^2\).

Consequently for each individual generic \((J,Y,k)\) the arithmetic, determinant, and parent-side pairing tests just listed cannot exclude any nonempty **open** rectangle of horizontal shifts. They can still eliminate isolated or lower-dimensional exact cases when intersected with stronger geometric constraints. This is a proof that one must retain some physical information about the specified three moves, such as the R11 exact section-cover tests or connectedness; it is not evidence of a physical witness.
