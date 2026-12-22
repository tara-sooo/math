# Ordinary open gates across an unused motion's true mask wall

**Planar connected-material lemma.** Let \(P\) and \(Q\) be convex polygons with a regular-closed connected-interior dissection under motion labels \(f_0,f_1,f_2\). Let \(U_i=\operatorname{int}A_i\) have nonempty connected interior and \(A_i=\overline {U_i}\). For different indices \(i,j\) set \(M_j=f_j^{-1}(Q)\). If \(A_i\) has a point **strictly inside** \(M_j\) and a point **strictly outside** \(M_j\), there are an ordinary open interval \(I\) of a true side of \(Q\) and a label \(k\ne j\) such that
\[
 f_j^{-1} I\subset U_i,\qquad
 f_i f_j^{-1} I\subset f_i U_i,\qquad
 I\cap f_jA_j=\varnothing,\qquad I\subset f_k A_k .
\]
The symmetric assertion concerns \(f_iA_i\) on both sides of the mask \(f_j(P)\). The gate is not an actual \(j\)-edge: \(f_j\) is used to locate a missing \(j\) at the wall.

**Proof.** By regular closure, take the two points in \(U_i\), still on the two strict sides. A connected open subset of the plane is polygonally path connected and remains so after any finite set of points has been removed (detour around each removed point in a small open disk). Connect them in \(U_i\) while avoiding the finitely many vertices of \(M_j\). The path meets its boundary in the relative interior of a true side. Since \(U_i\) is open it contains a small open interval of that side, and its image \(I_0\) under \(f_j\) is a true rim interval. No point there is in \(f_j A_j\), because \(U_i\cap A_j=\varnothing\). The exact cover assigns every point of \(I_0\) to the other two *closed* labels, so one of them contains a nondegenerate subinterval (finite closed cover of an interval, or Baire). Restrict to an ordinary open subinterval. All claims follow. No assertion that the last owner is exclusive is needed or made. In particular entropy of actual orbits and smoothness of the frontier play no role.

In the triangle-to-equal-area-square problem \(v_i\) is automatically strictly outside every \(M_j,\ j\ne i\): \(f_jv_j\in Q\) whereas \(|v_i-v_j|>\operatorname{diam}Q\). Thus a single actual point of \(A_i\) transported *geometrically* inside \(Q\) by another motion already forces the gate. In particular the true endpoints or marked points of an inverse [whole physical square bar](square_all_labels_exclusive_rim.md), or an inverse mandatory rim prefix, give tests. In the opposite direction an inside and an outside physical anchor are both sufficient. A closed gate endpoint is **not** forced by touching only one side of a mask.

## 1. Continuous one-variable feasibility for a gate

By [the three-arc allocation](square_all_labels_exclusive_rim.md#3-topological-consequences-and-the-full-physical-square-bar), if a rim arc is known assigned to \(j\), the gate avoids it. If the assigned arc decomposition is not fixed, keep the union over the admissible alternatives; a point shared with \(j\) is *not* a gate. For a given ordered rim allocation, one may shrink \(I\) so the assigned color is constant and differs from \(j\), because there are only three switch points and they cannot fill \(I\).

For fixed motions, parameterize a candidate facet \(q(t)=(1-t)q_0+tq_1\). For the above \(k\), necessary conditions at every gate point are
\[
  f_j^{-1}q(t)\in P,\qquad
  f_i f_j^{-1}q(t)\in Q,\qquad
  f_k^{-1}q(t)\in P,
\]
together with physical availability of \(i\) at \(f_j^{-1}q(t)\), of \(k\) at \(q(t)\), and absence of \(j\) at \(q(t)\). Every convex-host half-plane gives **one linear inequality in the same scalar \(t\)**. Thus each facet/label option can be clipped by a single interval even if neither of the underlying poses has a distinguished vertex anchor. Adding necessary inequalities for individual uncertain poses with outward errors retains validity on pose boxes. A finite strict local-demand failure for a named physical owner throughout a subinterval removes that subinterval. For example, if \(e_a\) is a uniform inverse error on the closed square and a conditional forward error when the true image is in the square, a two-step legal composition has endpoint error at most \(e_i+e_j\), in addition to the starting-point radius. Subdivided interval comparisons must include both the spatial radius and the pose error.

This is stronger than simply testing two transverse named arm segments: the potential path is confined to the **entire other-motion polygon** and has to escape through one of its true sides without using that other material. Conversely, a surviving candidate interval is in no way a construction of a material or even a proven true gate. This note establishes a geometric necessary condition, not any additional whole-pose exclusion.