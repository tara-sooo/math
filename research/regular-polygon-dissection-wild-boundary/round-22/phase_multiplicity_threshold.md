# Phase multiplicity gives a dense-open finite-orbit criterion and a stronger width threshold

**Classical same-host result.** Let a rectangle of horizontal width \(W\) be partitioned exactly by three regular closed cores with nonempty connected interiors, and by their images under a fixed motion and horizontal translations \(+a,-b\), with \(a,b>0\), \(a/b\) irrational. Set \(L=a+b\). The moved union \(C=A_2\cup A_3\) is the same compact regular closed set in both placements: it is the closure of the complement of the fixed closed core in the rectangle. Let \(Y\) be the common closed vertical projection of the two moved cores (if a row had only one nonempty moved label its bounded nonempty section would equal its own nonzero translate). Each moved interior projects to \(\operatorname{int}Y\). No bound on the number of connected components of horizontal sections is imposed.

For height \(y\), let
\[
\kappa(y)=\max_{r\in\mathbb R/L\mathbb Z}
 \#\{x\equiv r\pmod L:(x,y)\in\operatorname{int}_{\mathbb R^2}C\}.
\]
The interior and boundary of \(C\) in this note are **ambient planar** interior and boundary; a boundary slice is \((\partial C)_y\), not the relative boundary of the closed section \(C_y\) as a subset of the line. The integer-valued function \(\kappa\) is bounded by the host width and is lower semicontinuous: the finitely many chosen open slots at a phase persist across a short interval of heights and phases. It is positive on \(\operatorname{int}Y\).

## 1. A complete phase anchor

Suppose \(\kappa(y_0)=k\) and \(\kappa\le k\) on some open neighborhood of \(y_0\). For \(y_0\in\operatorname{int}Y\) take \(k\) moved open lifts at one phase and shrink to a common open phase/height box where all \(k\) remain in the ambient interior of \(C\). No other closed moved lift can occur in that phase arc at \(y_0\): by regular closure any such point can be approximated by moved interior points, which would add a \((k+1)\)-st lift in the box. This uses distinct integer translate slots in a short phase chart. Moreover none of the \(k\) anchored interior lifts can belong to the fixed closed core, because it is the closure of a fixed open set disjoint from \(C\). Hence the residue set of fixed/moved contacts
\[
                  D_y=\pi_L(A_{1,y}\cap C_y)
\]
misses that open phase arc at \(y_0\).

A missed phase arc implies every physical orbit at that height is finite. Fix its irrational phase chain \(r+na\bmod L\). Put the source lifts of phase \(r+na\) and the target lifts of phase \(r+(n+1)a\) in layer \(n\). All moved edges stay in a layer because \(+a\) and \(-b=a-L\) have the same phase increment; each layer is finite. Fixed edges link adjacent layers, and a path can pass between their moved components only at a fixed/moved contact (fixed-only vertices are dead ends). Irrational rotation hits the missing open arc in both directions, giving missing crossings on either side of every layer. The component is finite. Consequently an infinite orbit at an interior active height requires
\[
                        \kappa(y)<\kappa^+(y)
                    :=\limsup_{z\to y}\kappa(z).
\]
In particular the infinite-orbit heights lie in the finite union of boundaries of the open integer superlevel sets of \(\kappa\), so are nowhere dense. This alone does not make them measure zero.

## 2. Every phase has a boundary lift at an infinite row

There is a residual set of heights where the six closed placed core-frontier slices in the horizontal line are nowhere dense: for each rational horizontal subinterval, the set of heights where it is entirely in one closed frontier is closed and has empty interior (else the frontier contains an open rectangle). Fix such a height \(z\). Generic phases whose **all** lifted points along their irrational phase chain avoid these placed frontiers and the true vertical sides form a dense residual phase set, invariant along the chain. At a generic phase all moved closed lifts are actual moved open points, and the two actual moved labels give a bijection between the active source lifts at \(r\) and the active target lifts at \(r+a\); they are the same moved union \(C_z\). Therefore the lift count is constant along each generic phase chain. If \(\kappa(z)\ge k\), simultaneous moved interior lifts give an open phase arc with \(k\) actual lifts. Every generic irrational chain visits that arc, so each generic phase has at least \(k\) moved closed lifts. The at-least-\(k\) closed-lift condition is itself closed in phase: lift coordinates stay in a bounded interval and distinct slots remain spaced at least \(L\). Consequently **every** phase at a clean height has at least \(\kappa(z)\) closed moved lifts.

At \(y\in\operatorname{int}Y\), choose clean \(z_n\to y\) with \(\kappa(z_n)=\kappa^+(y)\): near \(y\) no larger value can occur, by the bounded integer limsup, and each occurrence of that value persists on an open interval meeting the clean set. Closedness of \(C\) and slot spacing give at least \(\kappa^+(y)\) closed moved lifts at every phase of \(y\). At most \(\kappa(y)\) of those are moved interior points. Thus, with \(d=\kappa^+(y)-\kappa(y)\), every phase at any infinite-orbit interior height has at least \(d\ge1\) lifts on \((\partial C)_y\). All those lifts other than points on the true vertical sides belong to the fixed closed core (otherwise a host interior neighborhood would all lie in \(C\)). Only two phases can occur on those true sides. Compactness of \(D_y\) now gives
\[
             D_y=\mathbb R/L\mathbb Z,\qquad
             \mathcal H^1((\partial C)_y)\ \ge\ dL,\qquad
             |C_y|\ \ge\ \kappa^+(y)L\ \ge\ 2L .
\]
The length estimates integrate the respective fiber multiplicities over a phase circle.

Consequences: if \(W<2L\), every interior active height has finite physical orbits. At equality \(W=2L\), an infinite interior active row has \(C_y\) equal to the full horizontal host interval (it is compact with full length), so the fixed open core has no point there; but \(D_y\) is nonempty so its fixed closed section is nonempty. Such a height must be an endpoint of the open vertical projection of the connected fixed interior. Thus there are at most two such active-interior heights at equality, and the infinite-orbit locus is plane null including the two endpoints of \(Y\). More generally at any infinite-orbit interior height the fixed interior section has length at most \(W-2L\).

The same argument works in a wide host wherever \(|C_z|<2L\) on a dense set of nearby heights (no number-of-components bound): compactness makes \(|C_y|\) upper semicontinuous, hence this width inequality is open and can be tested on a dense subset of clean rows. On these clean rows the closed-lift count conclusion forces \(\kappa=1\), and lower semicontinuity forces \(\kappa\le1\) throughout the neighborhood. A single moved open anchor then works at every active height there.

