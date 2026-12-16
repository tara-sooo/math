# Tangent-ball reach variant of the escaping normal spray

One may strengthen the [normal spray estimate](escaping_normal_spray.md) from full half-disk radii to internally tangent **open ball radii**. Use the same actual oriented escape direction and the outward seed normal, transported by the original rigid motions. For a set \(E\) define the empty tangent guard
\[
  \tau_E(x,n)=\inf_{\substack{z\in E\\ n\cdot(z-x)>0}}
                  \frac{|z-x|^2}{2\,n\cdot(z-x)},
\]
with infimum \(+\infty\) when the tested half-plane is empty. This is the supremum of \(r\) for which \(B(x+rn,r)\) misses \(E\); the equivalence follows by squaring the ball inequality. The open balls are nested as \(r\) increases. For the full owner \(j\), use \(\tau_{\mathbb R^2\setminus U_j}(x,n)\); for the absent owner \(i\), use \(\tau_{A_i}(x,n)\). The radii transport exactly along the corresponding original label. At each switch use the exact closed cover identity
\[
 \tau_{\mathbb R^2\setminus U_j}
       =\min\{\tau_{A_i},\ \tau_{A_k},\
                         \tau_{\mathbb R^2\setminus\operatorname{int}P}\}.
\]
The outward seed has empty guard \(+\infty\) because the convex host lies in the complementary half-plane. At a pair-only interior state the two other guards are positive since a positive ordinary distance gives \(\tau_E\ge \tfrac12\operatorname{dist}(x,E)\). At full-to-absent switches the absent tangent guard is at least the incoming full reach, with no condition on the third owner. At a triple absent-to-full, one can still propagate if the third tag and exterior have **positive tangent guards**, even when their ordinary open-half-plane distances vanish (e.g. a set tangent to the dividing line may stay outside a fixed internally tangent ball). If either tangent guard vanishes, this argument does not continue that tracked opening across the switch.

If the maximal full tangent radius at \(x\in F_j\) is \(r>0\), then for every \(0<t<r\) the point \(x+tn\) has **unique** nearest point \(x\) in \(F_j\). Choose an allowed larger \(r'\in(t,r)\): the closed disk \(\overline B(x+tn,t)\setminus\{x\}\) is in the open \(B(x+r'n,r')\) by strict internal tangency except at \(x\). Hence it is in \(U_j\). Thus rods now have length \(r\), not \(R/2\), and rods at different boundary centers are pairwise disjoint at all angles. As in the spray note, the tangent radius is Borel (its superlevels correspond to closed tangent-ball containment in \(A_j\)); counting-times-arclength and disjoint D3 layers bounds the integrated sum of full tangent radii by \(\sum_{P,j}|U_{P,j}|\) in one fixed comparison sign class and by \(2\sum|U_{P,j}|\) across both. The half-disk radius \(R\) always gives tangent radius at least \(R/2\), but very shallow tangent guards can remain positive when the corresponding half-disk guard is zero. The same record-minimum consequence localizes strict new small radii to some third/exterior tangent guard. Since \(\tau_E\ge\tfrac12\operatorname{dist}(x,E)\), a record guard tending to zero still forces a subsequence toward full triple contact or true rim. No quantitative Euclidean separation from the triple set, or general no-escape conclusion, is claimed.
