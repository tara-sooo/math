# 第133報補足　A one-lattice finish cannot complete the four sorting bows

This is an obstruction to a specific proposed packing, not a changed numerical lower bound on the unrestricted minimum. It applies even when the material in the inscribed square is re-cut into arbitrarily many polygons. In particular it is not an obstruction to general rotations/reflections of that material, or to arbitrary independent translations not in the given lattice.

## 1. What the proposed construction would imply

Let `n=16t+4`, `t≥1`, `u=π/n`, let `H` have unit circumradius, `L²=(n/2)sin(2u)` be the area, and `S=[0,L]²`. Each R132 primary edge has length either `d=2sin u` or `b=√2`: the first length is one original boundary step and the only other length is the unbroken chord of the last strip of each bow. The argument below applies more generally to *any* such finite family of true polygons in arbitrary individually chosen positions, including rotations/reflections. Shorter collinear segments introduced solely to make a common tiling subdivision do not alter the proof.

Let `Λ=b exp(iβ) Z[i]` be any square lattice. An actual placement in `S` of the uncut main pieces, with residual region a fundamental domain modulo `Λ`, implies the indicator identity on this flat torus (almost everywhere)

`m_S = 1 + Σ m_{M_j}`.

Here `m_P` is the periodization of the indicator of a polygon (including multiplicity). This is necessary in particular if all pieces of the original central square, after one common initial pose fitting that square to a cell of `Λ`, move only by lattice translations. If a model repeats this identity without making any physical dissection, the obstruction applies to the identity itself. It is independent of how many donor pieces or subedges are used.

## 2. Direction-by-direction endpoints

For horizontal segments only, put `V=Q b exp(iβ)+Q ib exp(iβ)+Q d+Q b ⊂ C`, with `d,b` on the real axis. For an oriented horizontal edge `a→c` of a positively oriented polygon take `[a]−[c]` in the group ring `Q[C/V]`; other directions give zero. This assignment is unchanged by subdivision, reverses sign under reversal, and is invariant under `Λ`-translation. Consequently the torus indicator identity gives equality of these sums: choose a generic fundamental parallelogram, cut all finitely many encountered polygon and lattice-cell copies there, and refine all intersecting boundaries. The identity makes the oriented boundary weights equal on every open atom by taking its two one-sided densities. Opposite artificial boundary copies on the cell edges cancel under `Λ`. The constant 1 has zero boundary. The argument also holds if some real edges are parallel to a cell side, by choosing its translate generically.

Every horizontal primary edge has length `d` or `b`, so individually contributes zero. For `S` the sum is `(1−[L])(1−[iL])`, up to overall sign. `C/V` is a rational vector space additively, so any finite calculation lies in a finitely generated torsion-free abelian subgroup; its rational group ring is a Laurent polynomial domain. Thus `L∈V` or `iL∈V`. This step automatically allows leaf periods, and does not assume that a torus horizontal line is embedded as a circle or is aperiodic.

## 3. The field obstruction, for every lattice orientation

Write `m=n/4=4t+1`. The cyclotomic automorphism `ζ_n→ζ_n^(3m−2)` fixes `i` (`3m−2≡1 mod 4`, and `gcd(3m−2,4m)=1`) and sends `L²` to `−(n/2)cos(4π/n)<0`. Hence `L` cannot be in a totally real algebraic number field: if it were, an embedding of its subfield `Q(L²)` giving this negative value extends to that field, where the square of an actual real image is nonnegative.

If `L∈V`, then `L−a d−h b=b exp(iβ)(p+iq)` is real for some rationals `a,h,p,q`. It is therefore `±b√(p²+q²)` (including zero). But `d,b` are in totally real cyclotomic fields and this last square root is in a totally real quadratic or rational field. Their compositum is totally real, contradiction.

If `iL∈V`, taking squared absolute values gives `L²+(a d+h b)²=b²(p²+q²)`. Set `y=√2 sin u=d/√2>0`; then `sin(2u)=y√(2−y²)` and `b d=2y`. Consequently `y√(2−y²)=A+B y²+C y` for rationals `A,B,C`. Squaring produces a nonzero polynomial of degree four with leading coefficient `1+B²>0`. In particular `cos(2u)=1−y²` has degree at most four. For `t≥2` this contradicts `[Q(cos(2π/n)):Q]=φ(n)/2=φ(m)>4`: if odd `m≥9` had `φ(m)≤4`, its only possible prime divisors would be 3 and 5; it cannot contain both or either square, leaving `m≤5`.

The one low case `t=1,n=20` is also excluded directly. Let `x=cos(π/10)`; its degree is four and `16x⁴−20x²+5=0`. Here `y=cos(2π/10)−cos(3π/10)=−4x³+2x²+3x−1` whereas `sin(2π/20)=cos(4π/10)=2x²−3/2`. The squared-length relation *before* squaring says `sin(2π/20)∈span_Q{1,x,y}`. The coefficient of `x³` in the power basis forces the coefficient of `y` to vanish; the nonzero `x²` coefficient then contradicts the relation.

Hence **no orientation of the square lattice works, for any `t≥1`**, even for the torus indicator identity alone. This leaves genuinely free multi-motion donors, or redesigned primary interfaces with new long edge lengths, rather than a one-lattice rearrangement of the given square.

## 4. Why the natural geometric silhouette was not enough

There is a plausible-looking special tilt with `cos β+sin β=L/b` and `0<β<π/4`. The rotated square `D` can be inscribed with one vertex on each side of `S`. In axes of `D` and units of `b`, the four exterior right triangles, translated across opposite cell sides into `D`, have as typical apex `(c²,cs)` and its quarter rotations, `c=cos β,s=sin β`. The left neighbor has apex `(cs,s²)`, and the two adjacent hypotenuse-corner rays coincide until this smaller apex; other adjacent triangles are its rotations, and opposite triangles are disjoint since `cs<1/2`. They fill exactly the complement of a central square of side `c−s`, whose four vertices are those four apices. Thus the torus silhouette one would want to cover with the main pieces really *is* just one minus the indicator of that central square. The endpoint obstruction above shows why this correct area/shape observation cannot be promoted to an actual packing of R132 primaries.

独立監査：トーラス占有、無向体商endpoint群環、全β・全t（n20の四次基底を含む）の限定方法排除を承認。