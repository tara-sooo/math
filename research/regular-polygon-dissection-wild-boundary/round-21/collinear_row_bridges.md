# Two exact finite-row mechanisms for collinear exchange bridges

**Constructive partial analysis, not a null-triple positive-area infinite-orbit fixture.** The shifts are \(\mathrm{id},+a,-b\) along horizontal rows, with \(a,b>0\), \(a/b\) irrational and \(L=a+b\). Row allocations below are exact on a common bounded horizontal host interval containing all listed windows; label 1 is assigned elsewhere. Section 1 gives a finite exact row stack with checked cross-rank chamber connections, but the shifted materials' full open sets in that stack are disconnected. Section 2 controls the wrong-label footprint in an optional window but does not on its own give globally connected stacks for all materials.

## 1. A finite-height bridge connecting both shifted materials across two windows

Take \(b<a<2b\) (for example \(b=1,a=\sqrt2\)) and \(0<c<a-b\). For \(0\le e\le a\), define the forward-invariant step set and potential
\[
 A_e=[e,e+c]\cup[e+b,e+b+c]\cup[a,\infty),
 \qquad M_e(x)=\mathbf1_{A_e}(x)+\mathbf1_{A_e+L}(x).
\]
Intervals may be taken half-open for the row equations. Forward invariance by \(+a,+b\) follows because the first interval translated by \(b\) is the second, and all other such translates lie in the tail (\(2b>a\)). Put
\[
 u_2(x)=M_e(x+b)-M_e(x),\qquad
 u_3(x)=M_e(x)-M_e(x-a),\qquad u_1=1-u_2-u_3.
\]
They are nonnegative integers, and their shifted sum has exactly the same row cover:
\[
 u_2(x-a)+u_3(x+b)=u_2(x)+u_3(x).
\]
Indeed the last expression telescopes to \(M_e(x+b)-M_e(x-a)
=\mathbf1_{A_e}(x+b)-\mathbf1_{A_e}(x-a-L)\), which is in \(\{0,1\}\) by forward invariance. Far enough left or right there are no shifted labels. This proves exact matching of the nonstationary allocations and their targets without any semigroup convergence argument.

Each shifted label is the union of an elementary one-level set and its translate by \(L\). Omitting only finitely many row endpoints, the one-level sets are
\[
\begin{split}
 S_2(e)&=(e-b,e-b+c)
 \ \cup\ \bigl((a-b,a)\setminus([e,e+c]\cup[e+b,e+b+c])\bigr),\\
 S_3(e)&=(e,e+c)\ \cup\ (e+b,e+b+c)\\
 &\quad\cup\ \bigl((a,2a)\setminus([e+a,e+a+c]\cup[e+L,e+L+c])\bigr).
\end{split}
\]
At \(c=0\) interpret the two short precursor intervals as empty; then \(A_e=[a,\infty)\). At \(e=a\) the tail also absorbs them. Both terminal configurations are the two adjacent canonical windows each of length \(L\), the first \([a-b,2a]\) and the second its translate by \(L\).

Use the following finite-height stack, with constant bands at its two ends: start canonical; at \(e=0\) grow the precursor width continuously from \(0\) to \(c\); take a positive-height plateau at \(e=0,c\); then sweep \(e\) monotonically from \(0\) to \(a\) at fixed \(c\), ending canonical. The horizontal breakpoints are piecewise affine functions of height if these parameter sweeps are linear. Take regular closures of the open band assignments; the carrier boundaries and joining heights have empty interior. Exact row identities off those boundaries give exact source/target closed covers by density and rigid transport.

Here is connectivity, checked at the level of open chambers. In the \(e\)-sweep the main part of \(S_2\) splits into the three convex parameter regions \(x-e<0\), \(c<x-e<b\), \(x-e>b+c\), intersected with \(a-b<x<a\), \(0<e<a\). The left region meets the canonical band at \(e=a\), and the middle and right regions have open contacts with the plateau at \(e=0\) (their sections \((a-b,b)\) and \((b+c,a)\) are nonempty). These latter regions continue to the canonical band as the precursor width is decreased in the earlier growth sweep. The moving stub of \(S_2\) has open contact with the main canonical interval as \(e\to a\). It persists throughout the fixed-width \(e\)-sweep, so its portions in the growth and plateau also connect to that band.

For \(S_3\) the main regions are \(x-e<a\), \(a+c<x-e<L\), \(x-e>L+c\) with \(a<x<2a\). The first meets \(e=a\), the other two have open sections at \(e=0\), and these continue through the growth sweep to the canonical interval. Both moving stubs merge with the main canonical interval at \(e=a\), since \(a+c<2a\) and \(L+c<2a\). These checks apply also to the translated level. A canonical interval at one end need not coincide with a given chamber's route to the other end; what matters is that the main zones and stubs attach to the end bands and that the next open bridges connect the two ranks.

On the positive-height plateau, \(S_2\)'s right main portion \((b+c,a)\) abuts its translated moving stub \((a,a+c)\); the regular interior contains an open connection across \(x=a\). Also \(S_3\)'s main portion \((a+c,L)\) abuts the translated first stub \((L,L+c)\), giving an open connection across \(x=L\). These are both genuine cross-rank connections. They do **not** make the whole shifted material connected: the chamber graph exposes the missing links.

More precisely for either shifted material, call the bottom two canonical rank bands \(B_0,B_1\), the top bands \(T_0,T_1\), and use the indicated first rank and its translate by \(L\) as ranks 0 and 1. Within each rank the main middle and right regions reach its bottom band, whereas the main left region and all moving stubs reach its top band. Within the \(e\)-sweep those regions cannot join across their intervening holes; the stubs can enter only the left main region when they merge with the main interval. For label 2 the cross-rank plateau contact connects the first-rank right region with the second-rank stub, namely \(B_0\) with \(T_1\). No further cross-rank contact occurs for \(e>0\), because rank 0 ends at \(x=a\) and rank 1 starts at \(x=e+a>a\). For label 3 the second-rank first stub fills the rank-0 hole at \([e+L,e+L+c]\) while those positions lie in the first main interval, and its side contacts are with the first-rank middle/right regions only. The other second-rank portions are to the right of \(2a\). Thus for each shifted label the resulting chamber components are
\[
                             (B_0,T_1),\qquad (B_1),\qquad(T_0).
\]
Simply undoing the same sweep does not supply the missing rank attachments. The exact stack is therefore a constructive bridge piece, not a three-connected-core fixture.

The fixed material below the canonical active interval is the complement of two disjoint moving stubs, with three linear parameter regions which join the left margin via the width-zero band at \(e=0\). Above that, stationary portions are the right margin or holes at \([e+a+L,e+a+L+c]\) and \([e+2L,e+2L+c]\) inside the canonical band \([a-b,2a+L]\). Both holes join the right margin during the sweep because they move through its boundary as \(e\) increases. In the growth band the same holes widen from zero, so each nonempty part continues to the plateau. The left/right margins could be connected by a fully stationary band below the stack; the obstruction above concerns the two shifted labels.

## 2. A tiny-defect alternating-cycle bridge for a movable inlet

Use the optional window \(I=[0,L]\), the active left reservoir \(J=[-L,0]\), and an inactive exterior band \(E=[-2L,-L]\). The baseline matching on \(I,J\) is rotation \(R\) by \(a\) modulo \(L\) using \(+a,-b\); the baseline on \(E\) is identity. Fix any \(x\in(-a,0)\) in the reservoir's rightmost \(-b\) strip. A finite alternating reassignment cycle makes \(x\) an open \(+a\) point while introducing wrong shifted labels in \(I\) only in an arbitrarily tiny prescribed interval immediately to the left of the split \(b\).

Use one new edge followed by one inverse of an old matching edge at each stage:

1. From source \(x\), use \(+a\) to enter target \(I\); the old inverse \(-b\) edge returns to source \(x+L\) in \(I\).
2. Use identity edges in \(I\), each followed by its old inverse rotation, until after \(n\ge1\) such steps the phase \(z=R^{-n}(x+L)\) is in the chosen open seed interval to the left of \(b\). Irrationality gives a finite \(n\). Choose the seed/initial interval so no tested point is a boundary.
3. At \(z\), use the wrong \(-b\) into target \(J\), where the old inverse \(+a\) returns to source \(z-L\) in the reservoir's left strip.
4. At \(z-L\), use the wrong \(-b\) into target \(E\), whose old inverse is identity. The new exterior phase is \(Rz\).
5. Follow \(n-1\) forward rotation steps within exterior \(E\) using \(+a,-b\), always with old inverse identity. The source position at their end is \(x-L\) in \(E\).
6. Use \(+a\) into the reservoir target, then its old inverse \(-b\) to return to the initial source \(x\).

The source points in each band are distinct (irrational rotation), and the old matching makes the corresponding target vertices distinct. Choose a small common interval about the inlet \(x\) whose translated copies avoid all endpoints and do not overlap within the same placement. Flip this alternating cycle of intervals synchronously. In optional \(I\), the only new wrong shifted label is the \(-b\) interval at the seed; other changes there simply replace correct shifted labels by the fixed label. The exterior changes are canonical shifted strips for \(E\) except the final \(+a\) exit at \(x-L\). Reflect the construction and interchange the roles of the two moving labels to make a \( -b\) bridge on the right side of the optional window. The finite hitting-time cover permits overlapping inlet intervals across a compact part of a sweep. This is a statement of exact matching and the inlet's horizontal connectivity in a stack of such rows, not connectivity of every additional chamber created by the flips.

**Why a wrong shift somewhere in the optional window is indispensable.** Suppose in \(I=[0,L]\) a pure row allows only the canonical shift or identity (label 2 only for \(x<b\), label 3 only for \(x>b\)). Then all of \(I\) maps into \(I\). Its exact interval-length contribution already fills the target \(I\) almost everywhere. No open label-2 chamber immediately to the left of \(I\) can send an interval there; similarly for label 3 immediately to the right. Thus there is no across-boundary open bridge while this zero-defect rule holds in every nearby pure row. The alternating cycle above circumvents this with a small localized wrong shift rather than a sweep of large wrong-label intervals inside \(I\).

## 3. Remaining obstacle for a positive-area null-triple example

Fat Cantor heights with alternating active and inactive optional rows would have actual irrational bad itineraries in the optional strip. The fixed material's closure comes from inactive rows and the two shifted labels from active rows. But open interiors of both moving labels must remain connected across all the Cantor heights. Each required local bridge must both join the principal chamber to a genuine permanent reservoir **and** attach every ancillary shifted or identity chamber it creates. The two-window sweep in §1 has a disconnected end-band graph, and moving its wrong-label footprints through the optional window in arbitrarily many collapsing bands can additionally make its full triple set positive-area. The tiny-defect cycle of §2 avoids that footprint difficulty but introduces ancillary exterior strips and stationary strips inside the optional window whose global attachments have not been verified. Neither mechanism alone supplies the requested null-triple positive-area infinite-orbit fixture.
