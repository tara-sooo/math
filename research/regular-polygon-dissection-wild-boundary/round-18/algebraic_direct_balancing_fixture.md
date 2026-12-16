# Exact arithmetic balancing models with algebraic direct angles

**Arithmetic-only model, not a dissection.** The exclusion in the [transcendental direct field](transcendental_direct_angle_charge.md) cannot simply be extended to algebraic angles. For any two even regular polygons and any choice of their phases whose unit normals have algebraic coordinates, one can choose three direct isometries with distinct linear parts, a torsion-free cyclic linear group, and a plane-dense actual translation group such that the opposed sides of each host are matched by full normal translations. Every actual signed oriented-line charge is therefore zero. There is no claim that these motions carry three pieces or admit an allocation.

Let \(D\) range over the two polygons in algebraic axes after a common rescaling, \(r_D\) be its apothem, and \(\eta\) range over its outward unit normals, so all the vectors \(2r_D\eta\) have algebraic coordinates. Choose a finite real number field \(F\subset\mathbb R\) containing those coordinates and \(\mathbb Q(\sqrt[3]2)\), so \(F\) is not totally real. Choose a nonzero real primitive element \(s\) of \(F\) such that \(s^2\) is also primitive: starting with any primitive element, a rational shift outside a finite set makes its conjugate squares pairwise distinct. Put
\[
                    \alpha=\frac{1+is}{1-is}.
\]
Then \(is=(\alpha-1)/(\alpha+1)\), so \(s^2\in\mathbb Q(\alpha)\), hence \(\mathbb Q(\alpha)=F(i)\). The multiplier \(\alpha\) is not a root of unity, since the real subfields of a cyclotomic field are totally real and \(F\) is not. The same argument works for every rational shift of the primitive element except the indicated finite set; such \(s\) are dense in the real line, giving a dense set of allowable \(\alpha\).

Every prescribed normal translation vector is in \(\mathbb Q(\alpha)\). Clear its rational denominators as a polynomial in \(\alpha\), for all the finitely many vectors at once, to get a positive integer \(D_0\) with
\[
                   D_0\,2r_D\eta\in\mathbb Z[\alpha,\alpha^{-1}].
\]
Take \(v=1/D_0\), an integer \(k\notin\{0,1\}\), and the actual motion list
\[
          \mathrm{id},\quad g(z)=\alpha z,\quad h(z)=\alpha^k z+v.
\]
The translation by \(v\) is \(hg^{-k}\), and conjugating by powers of \(g\) gives every translation vector in \(v\mathbb Z[\alpha,\alpha^{-1}]\). Conversely these translations together with \(g\) contain the generators, and their normal form shows that this is exactly the actual translation subgroup. Its closure is the whole plane: it contains the vectors \(v\alpha^\ell\), whose closure is the circle of radius \(v\), and differences of that circle include all vectors of length at most \(2v\). The linear group is infinite cyclic and the three actual linear parts are distinct.

Now the opposite side of an even regular host is carried to the given side by \(2r_D\eta\), with coincident full intervals and opposite signed outward incidence in the oriented-line ledger. Pair them for every true side in each host separately; all signed affine charges cancel. For any prescribed open first and second angle intervals, choose \(|k|\) so large that \(\theta\mapsto k\theta\) maps the first interval onto the second circle, then choose one of the allowable dense \(\alpha=e^{i\theta}\) in the relevant open preimage. Thus even the admissible angle pairs are dense in the angle torus for these fixed algebraic hosts, despite the generic transcendental charge obstruction. This density concerns only the motion data. No positivity or compact-cover constraints beyond the exact arithmetic side matches are established.
