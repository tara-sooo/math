# One ordinary tangent: two opposing double-corner blocks

This is an **actual three-core** triangle–square result with reflecting isometries permitted. Use the [audited ordinary-tangent theorem](one_ordinary_tangent_forces_forward_corner.md) and its five possible chronological selected rim orders. Number the source tips \(V_0,V_1,V_2\) left, right, top. In \(Q=[0,1]^2\), \(I=2\) lands at \(Y=(a,0)\) pointing right. Suppose its selected block contains both \(B=(1,0)\) and \(C=(1,1)\) and another block \(W=1\) contains \(D=(0,1)\) and \(A=(0,0)\). Write \(K=0\) for the third material. These are selected blocks: actual additional ownership anywhere in their traces is permitted.

**Complete exclusion in this version:** the order \((2,2,0)\) is impossible. Here \(I\) is immediately followed by \(W\) as we go \(Y,B,C,D,A,Y\); the exclusive anchor of the zero-vertex block \(K\) lies on the open bottom gap after \(A\) and before \(Y\). This theorem does not in itself exclude a zero-vertex block on the *top* gap, the one-double types, or every solitary tangent. It is independent of whether any actual opposite-source-side contact occurs.

## 1. Two unit bars and a prescribed source switch

In either opposite-double order, \(I\) owns all of \(Y\to B\to C\), and \(W\) all of the west side \(AD\). Its true triangle mask is a \(60^\circ\) cone pointing strictly left on every ray: its interior apex sees both west corner endpoints. Thus \(W\) misses the east geometrically. The east \(I\)-cone has \(x\ge a+y/\sqrt3\) and misses the west geometrically. At height one the finite east \(I\) mask and its cap require
\[
  a_{\min}=1-(2H-1)/\sqrt3\ \le a\le\
  a_{\max}=1-1/\sqrt3,\qquad H=3^{1/4}.
\]
This uses only \(C\in A'_I\). No strict buffer at the endpoints is assumed by the numerical test. The unit bars \(f_I^{-1}BC,f_W^{-1}AD\) lie in the closed source triangle with relative interiors in its interior. Their starting target lines do not contain their owners' respective apices. A coincidence with a source tip-incident line would require this; a coincidence with the opposite source side would force a horizontal axis and altitude \(H\le1\), also impossible. This is the elementary first-image argument of [the one-tangent certificate, §1](one_ordinary_tangent_forces_forward_corner.md).

Let \(j\) be the source neighbor in the tangent direction of \(I\), and \(x=f_I^{-1}B\). The exact sorted ownership on their true source side can be chosen as \([V_I,x]\subset A_I,\ [x,V_j]\subset A_j\). The second closed arm, of known length \(L-1+a\) from its interior-tip label's source vertex, has its open first image in the target interior: the initial line there contains the interior apex and cannot be a square supporting line. There are further compulsory arms from the upper bounds on the geometrically available lengths of their opposite endpoint labels. None of these inclusions is an exclusivity claim.

In the \((2,2,0)\) type specifically, \(I,W\) jointly cover the whole top rim; \(W,K\) cover the bottom from \(A\) to \(Y\); \(K\) actually owns \(Y\); and \(I\) covers the remaining bottom. The top segment from \(D\) to
\[
                       (a+1/\sqrt3,1)
\]
must be in \(W\), by the half-plane inequality of \(I\) and closedness. This top reach and its dependence on the same \(a\) as the fixed source switch are important.

**Transverse crossing is sharply restricted, not automatically forbidden.** In the source, the target east and west bar owners inhabit respectively the supporting half-planes \(f_I^{-1}\{x\le1\}\) and \(f_W^{-1}\{x\ge0\}\). If their actual inverse unit bars intersect transversely in relative interiors, each bar's closed tail going into its rival's open half-plane is intrinsically closed-bad for its own material by [crossing support arms, §§1–2](crossing_support_arms_inaccessible_tails.md). In particular the two corresponding *target* true endpoints are bad for \(I,W\) respectively. Each must be owned by another bad label. \(W\) is absent from the east, \(I\) absent from the west, so the only possible second owner both times is \(K\). Its interior apex cannot see diagonal corners within \(60^\circ\). Thus these inward endpoints must have the same ordinate and both be in the free \(K\) mask. The test only rejects when both inverse line crossings and the relevant endpoint signs are rigorously strict. It does not impose a global prohibition on inverse-bar contact.

## 2. Seven parameters, 32 covering charts for one order

The [fixed checker](https://github.com/tara-sooo/math/blob/a9b179d83305c3b0021910f899765c2815f75ff7/research/regular-polygon-dissection-wild-boundary/round-37/check_one_tangent_opposite_dominoes.js) uses the same exact integer radical setup, outward closed-host tests, mandatory sectors, source end-arm reach and full interval-word continuation as [the missing forward-corner enclosure](one_ordinary_tangent_forces_forward_corner.md), §§2–3; differences are as follows.

The unconstrained \(K\) apex has two full unit-square positional coordinates and arbitrary rotation factor
\[
        e^{iq\pi/2}(1-u^2+2ui)/(1+u^2),\qquad
        q=0,1,2,3,\quad -1/2\le u\le1/2 .
\]
The four overlapping charts cover the circle. Numerator/denominator division uses integer arithmetic. The \(W\) apex is \((1-z,1-b)\); its axis is \(210^\circ-\lambda\), \(\lambda=2\arctan v\). The unit-chord bound gives \(0\le z\le1-1/\sqrt3<7/16\), \(0\le v\le1/\sqrt3<.578\). Positions \(b,a\) range over the unit interval and the above \(a\)-window. All eight independent determinant triples are used. At source top \(V_I\), \(j=0\) if the determinant of \(I\) is positive, \(j=1\) if negative.

In normalized true units the west upper and lower horizontal offsets of boundary-ray impact, measured from its apex towards the left edge, are \(b\cot\lambda\) and \((1-b)\cot(60^\circ-\lambda)\). The top reach derived above therefore forces
\[
      b\cot\lambda \le 1-z-a-1/\sqrt3,\qquad
      (1-b)\cot(60^\circ-\lambda) \le 1-z .
\]
Four contraction sweeps use the same downward cotangent enclosures as the predecessor checker. The \(a\) bounds are rounded outwards, including both angularly marginal cases.

The inverse east and west whole bars are each propagated as a full closed parameter interval through finitely many frontier words, allowing a stop on a potentially coincident support after, but not at, the first move. The certain source arm from \(V_j\) to \(x\) is propagated in the forward direction in the same manner; the additional true compulsory end prefixes of sufficiently large length from \(K,W\) are also checked. Here \(x=V_I+(1-a)(V_j-V_I)/L\). Its nominal scaled endpoint is within \(r_a+12\) of the true endpoint: \(r_a\) is the positional integer half-width at scale \(2^{20}\), the source-direction vector is a true unit vector, and floor radical/coordinate operations contribute fewer than 12 units. For a segment with uncertain ends the word tolerance starts at this bound (6 for the rounded shorter compulsory arms); its displacement tolerance starts at twice this amount, and the bound on its true length is the nominal length plus twice this bound plus 8. No fourth-quarter or determinant relation is suppressed. Potential angular coincidence and closed support strips are treated as in the previous checker. In a \(60^\circ\)-chart or free quarter parameter the variation of angle is at most twice the tangent-coordinate variation. At most nine successive rigid movements are used, with a nominal operator norm at most \(1+4/D\). The additional inherited error after each move is dominated by the +80-unit positional pad: for the prescribed arm the initial uncertainty is at most \(0.19D+13\), and by the deepest step both the angular and other coordinate ranges are smaller than the initial whole box (in particular the old \(4e/D\) estimate remains \(<80\)). For the fully free motion at the broad root \(E\) can initially reach \(3D+80\); below is a direct uniform bookkeeping bound avoiding any unquantified depth sharpening.

The DFS contracts at each node and always bisects the longest of the seven coordinate widths, weighting both angular parameters by 4. Contraction only shrinks. A bound independent of branch order: for any weighted width limit equal to the positive largest current weighted width \(w\), every split on that path occurred at width at least \(w\); in coordinate \(l\) there can be at most \(1+\log_2(W_l/(w-8))\) such splits when its initial width is \(W_l\) and \(w>8\) (the harmless 8 allows the scaled integer-midpoint rounding). In particular at depth \(\ge7\) all weighted widths are \(\le2D+8\): the only initial widths bigger than \(2D\) are one free quarter of width \(4D\) and the west-angle width below \(2.32D\), each requiring just one bisection to get below \(2D+8\). At depth \(\ge16\) every weighted width is \(\le D+8\): to reach that size from the listed initial widths, at most three cuts are needed in either angular coordinate, while every positional width is initially at most \(D\). Consequently during a word with 6–9 maps (used only at depth at least 29) each motion has \(E\le1.5D+96\). All shorter chains, even from a broad node, have at most five steps and \(E\le3D+80\). In either case the positional amplification of the initial and earlier rounding/box tolerance is below the reserved padding. The direction error is controlled separately with the same true vector lengths; \(\ell\le L+2r_a/D+0.001<1.91\) in original units, so norm growth of previous displacement errors and endpoint rounding are covered by the additive +40. Fixed-grid interval union has only outward terminal/merge errors.

## 3. Completed order and exact scope

Run `node check_one_tangent_opposite_dominoes.js 1` for the \((2,2,0)\) order or add the first sign \(1\) or \(-1\) to run one half. The author executed all 4 quarters and 8 sign triples on the shared cloud. With roots, visited nodes, maximum depth, unresolved-plus-stack, the result was
\[
                      (32,\ 1380200,\ 36,\ 0).
\]
The complete cut vector (index zero counts bisections) was

    [690084,6544,362709,273669,0,0,2257,3161,2212,39564].

Both first-sign processes exited 0. This is the actual complete continuous-order exclusion; it is not an interpolation from narrower sampled angles. Mode 0 of the same pinned source uses a **different** selected rim order where \(W\) instead owns the entire left bottom prefix and \(K\) lies on the top gap. A result for mode 1 is not a result for mode 0. The current paper does not claim a complete mathematical triangle–square result or a Lean formalization.


## 4. Audit and the two open endpoints of **any** forward elbow

The independent auditor read this proof and replayed the fixed mode 1 on all 32 covering charts: 1,380,200 visited boxes, depth 36, exact agreement of all ten counters, no unresolved leaf/stack and exit 0. The auditor verified the threshold on the top reach, the shared source-switch parameter, and that only the inaccessible closed-bad tail endpoints justify the two-corner test in a transverse crossing.

There is a useful **strict geometric conclusion for every one of the three orders starting with a double** \((2,*,*)\), independently of this computer elimination. The complete physical elbow \(Y\to B\to C\) is part of the tangent material's actual frontier. The inverse of \(BC\) has \(f_I^{-1}B\) on the incident true source side containing the horizontal tangent. Its relative interior is in the open source triangle by §1. If its other endpoint \(f_I^{-1}C\) were also on the true source boundary, the **whole physical frontier bar** would be a proper source-rim-to-source-rim crosscut in the seam, excluded by [R16 §1](../round-16/slit_contact_dynamics.md). Therefore \(f_I^{-1}C\) is in the open source triangle. Equality at \(a_{\min}\) would put it on the opposite true side, and equality at \(a_{\max}\) on the other incident source side. We have the strict bounds
\[
                    a_{\min}<a<a_{\max}.
\]
In particular \(\max_{q\in Q}(q-Y)\cdot n_I<H\): the *whole* inverse square of the tangent elbow label is strictly clear of its opposite source supporting line. A remote ordinary-tangent material can consequently occur only in one of the two selected orders starting with a single assigned corner, not in any double-first order. If it owns both \(B,C\), then necessarily \(a=a_{\min}\) by maximizing the base height, and its actual east rim trace must omit some relatively open part of \(BC\); knowing just the marked endpoints would not supply the prohibited crosscut. If the remote owns \(B\) alone, \(0<a<a_{\min}\) and \(B\) is exclusive by [the sole-adjacent-corner theorem](single_adjacent_corner_no_second_foreign.md), since the other apices lie in the open square. None of these conclusions promotes a mere mask endpoint to an actual one.
