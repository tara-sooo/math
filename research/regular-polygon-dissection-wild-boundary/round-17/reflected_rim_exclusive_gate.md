# A reflected pair forces a uniformly exclusive exterior gate for the third label

**Geometric consequence.** Fix the two distinct regular side counts and the common positive area. Suppose two nonempty actual labels of an exact dissection are normalized to the identity and a reflection \(h\). Then in **at least one** placement, the third label is forced, by the two host shapes and motions alone, on a straight positive-length true-rim interval. Its length has a positive lower bound depending only on the two side counts and area. There is also a corresponding inward open collar belonging wholly to the third label. This speaks of closed physical membership, not simply the existence or absence of bad rim traces.

Center \(S\) at zero; let \(R_S,R_T\) be the fixed circumradii. Write \(h(x)=R x+t\), with \(R\) an orthogonal reflection and \((I+R)t=0\). Nonemptiness of the identity label gives a point of \(S\cap T\), so the target center \(c_T\) satisfies \(|c_T|\le R_S+R_T\). Nonemptiness of the reflection label gives a point \(x\in S\) with \(h(x)\in T\); hence \(|t|\le2(R_S+R_T)\). These conditions put both orientations, the target center, and the reflection parameters in one fixed compact parameter space. It may contain configurations without any allocation, which is harmless.

For a configuration in this parameter space define its geometric defect
\[
 \begin{split}
 d(S,T,h)=\max\{&
 \max_{x\in\partial S}\operatorname{dist}(x,T\cup hT),\\
 &\max_{y\in\partial T}\operatorname{dist}(y,S\cup hS)\}.
 \end{split}
\]
The function is continuous: the compact host rims, the hosts, and their reflected copies vary continuously in Hausdorff distance. By [the reflected-rim convex-hull exclusion](two_reflected_rim_hosts.md), it never vanishes for distinct equal-area regular side counts. Its minimum \(d_*>0\) on the compact parameter space is consequently uniform. No numerical value for this minimum is claimed.

If the positive term occurs at \(x\in\partial S\), every point within \(d_*/2\) of it lies outside \(T\cup hT\); a point of \(S\) there is in neither of the two specified closed labels, so exact coverage makes it exclusively the third. In the target case use the analogous \(S\cup hS\). Put \(L_*=\min\{\operatorname{side}(S),\operatorname{side}(T)\}\). A rim arc of total length \(2r\) about the chosen point with
\[
                  r=\min\{d_*/4,L_*/4\}
\]
lies within Euclidean distance \(r\) and meets at most one vertex in its relative interior. One straight subinterval therefore has length at least \(r\). Inward points of the host near this interval are in the ambient interior of the third core, because outside the two other closed labels the exact cover fills the local host. In particular the chosen rim interval has no closed bad points of that label in its relative interior.

This applies to the case of exactly two labels with **transported nondegenerate bad rim traces** in the no-interior-straight regime of R16: their common compact rim trace union is preserved by their relative map after normalization. The union lies on at most two nonparallel oriented support lines (the apothem-difference normal equations), and each line comes from the same set in both placements. A nonidentity relative map either preserves a single such oriented line and its bounded trace, or interchanges the two nonparallel oriented lines; in either case it is a reflection. With two preserved nonparallel oriented lines a nonidentity isometry is impossible. The geometric argument here then guarantees a clean exclusive interval for the third label in one placement. It does not force such a gate in **both** placements or imply that the gate can be used to remove all interior bad support.
