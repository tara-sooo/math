# Bad-union area imbalance measures actual good leakage

Write \(B_{P,i},B_P,J_P\) for the individual, total, and triple closed bad sets in placements \(P=S,T\). Let \(b_{P},j_P,b_i\) be their planar areas, with \(b_i=\operatorname{area}(B_{S,i})=\operatorname{area}(B_{T,i})\). This note is about Lebesgue area, not arclength, generic root count, or topological equality of the bad unions.

Use the exact supported densities \(\rho_i\) of D2/R8 on source cores \(A_i\): they sum to \(\mathbf1_S\) and their individual rigid transports sum to \(\mathbf1_T\). Define the outgoing and incoming leakage masses of this allocation by
\[
 L_{S\to T}=\sum_i\int \rho_i(x)
    \mathbf1_{B_S}(x)\mathbf1_{T\setminus B_T}(f_i x)\,dx,\qquad
 L_{T\to S}=\sum_i\int \rho_i(x)
    \mathbf1_{S\setminus B_S}(x)\mathbf1_{B_T}(f_i x)\,dx .
\]
Subtract the two marginal integrals of bad membership to obtain
\[
 b_S-b_T=L_{S\to T}-L_{T\to S}.
\]
On any outgoing leakage edge, \(x\in A_i\) a.e. and \(x\notin B_{S,i}\), since \(f_iB_{S,i}=B_{T,i}\). In fact \(x\) is on the good locus of the frontier of the participating material: a boundary of another regular-closed core cannot meet \(\operatorname{int}A_i\), because it is approached by that other core's disjoint open interior. The transported statement holds for incoming leakage. In particular, since \(0\le\rho_i\le1\),
\[
 |b_S-b_T|\le
   \sum_i\bigl(\operatorname{area}(B_S\cap(A_i\setminus B_{S,i}))
       +\operatorname{area}(B_T\cap(f_i A_i\setminus B_{T,i}))\bigr).
\]
The analogous sharper two one-sided inequalities use only the outgoing or the incoming overlays, respectively. Thus a strict area difference forces a positive-area good frontier overlay, not just a single tangency.

Double bad incidence gives the independent signature relation
\[
                  2 b_S+j_S=\sum_i b_i=2 b_T+j_T .
\]
Consequently the triple bad areas are equal if and only if the total bad areas are equal; any strict triple-area imbalance forces leakage of mass at least half that difference. This does not prohibit unbalanced triple areas when good overlays have positive area.

If all these good overlays are planar null, the actual supported allocation splits into bad and nonbad allocations:
\[
 \sum_i \rho_i\mathbf1_{B_{S,i}}=\mathbf1_{B_S},\qquad
 \sum_i (f_i)_*(\rho_i\mathbf1_{B_{S,i}})=\mathbf1_{B_T}.
\]
Indeed at a point of either bad union almost every participating closed owner is in its own bad tag, while no tag contributes off that union. Subtracting from the original marginal equations gives the complementary allocation. This measure-theoretic decomposition does not say that good leakage is absent as a closed contact, or extract a finite support for a surgery. It is compatible with positive-area boundaries and can be combined with the independent overlap dispersion estimate.
