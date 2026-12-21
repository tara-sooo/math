# One finite rim budget shared between the two placements

**Classical two-placement necessity.** The actual closed pieces may have infinite topological perimeter, positive-area boundary, and inaccessible rim contacts. Use the perimeters of their **convex hulls**, not of the pieces. The following applies to the exact three-core cover by distinct equal-area convex polygonal hosts. Isometries may reverse orientation. Length always means ordinary arclength on a true polygonal rim.

Let \(S,T\) be the hosts, \(A_i\) the three source cores, and \(f_i A_i\) their target copies. Write \(L_S,L_T\) for host perimeters and \(L_{\min},L_{\max}\) for their minimum and maximum. For \(P=S,T\) let
- \(R_{P,i}\) be the part of the true rim belonging to closed owner \(i\);
- \(e_{P,i}\) be the length with \(i\) the unique owner, \(e_P=\sum_i e_{P,i}\);
- \(t_P\) be the triply owned length.

Measure source and target traces together in the plane of the same source material. Let
\[
 O_i=\mathcal H^1\bigl(R_{S,i}\cap f_i^{-1}R_{T,i}\bigr),\qquad
 O=\sum_i O_i.
\]
These are lengths of **actual same-label contacts**, not a count of affine coincidences. Also set \(B_{ij}=\mathcal H^1(R_{S,i}\cap R_{S,j})+\mathcal H^1(R_{T,i}\cap R_{T,j})\), including triple contact.

Then
\[
 e_S+e_T>2L_{\max}-L_{\min}+t_S+t_T-O. \tag{1}
\]
More precisely, for each permutation \(i,j,k\) of the labels,
\[
 e_{S,k}+e_{T,k}>L_{\max}-L_{\min}+B_{ij}-O_i-O_j. \tag{2}
\]
Thus in the absence of positive direct same-label overlap, **all three labels** are exclusive on some true-rim open subinterval in at least one of their two placements; for a pair of regular polygons their individual combined exclusive lengths are greater than the difference of the two perimeters. No absence of arbitrary longer-word line returns is needed.

**Proof.** The full-dimensional compact convex body \(H_i=\operatorname{conv}(A_i)\) is contained in both \(S\) and \(f_i^{-1}T\). Each inclusion is proper: equality with one host would make it a subset of the other congruence placement, and containment at equal positive area of two convex bodies forces equality, contrary to the host mismatch. For a proper inclusion of convex bodies \(K\subsetneq P\), a strictly separating support direction gives a strict support-function inequality on an open interval. Widths are everywhere monotone, being sums of supports in the opposite directions. The Cauchy perimeter formula \(\operatorname{per}(K)=\int_0^\pi w_K(\theta)\,d\theta\) gives strict perimeter monotonicity. One may obtain the formula from the total projected variation of a convex polygon boundary, \(2w_K(\theta)\), followed by polygonal approximation; no property of \(\partial A_i\) is used. Thus \(\operatorname{per}(H_i)<L_{\min}\).

Both \(R_{S,i}\) and \(f_i^{-1}R_{T,i}\) are subsets of \(\partial H_i\): a pulled-back host supporting line is also supporting at any of its actual contacts. By inclusion–exclusion on this rectifiable convex boundary,
\[
 M_i:=\mathcal H^1(R_{S,i})+\mathcal H^1(R_{T,i})
 \le\operatorname{per}(H_i)+O_i<L_{\min}+O_i .
\]
On either true rim a singly, doubly, or triply owned point has multiplicity \(1,2,3\), respectively. Therefore \(\sum_i M_i=2(L_S+L_T)-e_S-e_T+t_S+t_T\), giving (1). Likewise \(
M_i+M_j=L_S+L_T-e_{S,k}-e_{T,k}+B_{ij}
\), giving (2). Exclusivity holds on a relatively open rim set by closedness of the other cores. In a regular \(k\)-gon with area \(a\), \(L_k^2=4a k\tan(\pi/k)\), strictly decreasing in \(k\); thus \(L_{\max}-L_{\min}>0\) for different counts.

If \(O_i>0\), a source edge and a pulled-back target edge share a common supporting line with positive overlapping extent. They necessarily have the **same outward normal** in these coordinates: opposite closed supporting halfplanes on the very same line would confine the positive-area \(H_i\) to that line. Whether the entire geometric overlap is actually occupied by this label is a separate question.

## Companion normal-angle budget at true vertices

Let the regular hosts have \(n,m\) sides. Denote their exclusive and triple **vertex counts** by \(E_S,E_T,V_S,V_T\), respectively, to distinguish them from the lengths above. Let \(C_S(v)\) be the closed arc of outward unit supporting normals at a source vertex \(v\); its length is \(2\pi/n\). Define \(C_T(w)\) analogously, and write \(Q_i\) for the orthogonal part of \(f_i\). Set
\[
 b_i=\sum_{\substack{v\text{ a source vertex belonging to }A_i\\
                     f_i v=w\text{ a target vertex}}}
       \big|C_S(v)\cap Q_i^{-1} C_T(w)\big|.
\]
Then
\[
 \frac{E_S}{n}+\frac{E_T}{m}\ \ge\
 1+\frac{V_S}{n}+\frac{V_T}{m}-\frac{\sum_i b_i}{2\pi}. \tag{3}
\]
If no actual label carries a true vertex onto a true vertex, the correction vanishes.

Indeed every recorded normal arc belongs to the supporting normal cone of \(H_i\) at its corresponding physical point. Arcs from *different physical points* can intersect only in a set of angular length zero: any common direction is perpendicular to their difference vector. A point can be recorded at most once from each host, so the contacts for label \(i\) consume at most \(2\pi+b_i\) of circle angle counting multiplicity. The source vertex incidences sum to \(2n-E_S+V_S\), and the analogous target count is \(2m-E_T+V_T\). Summing the angular budgets over the three labels proves (3). The cap in (3) is not asserted strict.

These are necessary conditions and an accounting of the exceptional alignments, not a prohibition on full triple straight intervals, a proof of dissection impossibility, or a Lean formalization.
