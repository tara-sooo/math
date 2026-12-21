# From a charged corner flag to a whole infinite-rim interval when its line has no tangent translation

**Classical conditional conversion, not a main-theorem proof.** Use a nonzero-imbalance orbit of endpoint flags from the [second moment](endpoint_flag_moment_and_infinite_corners.md) or the [sector-current proof](marked_corner_sector_current.md). In the selected orbit assume that the actual affine group has no nonzero translation parallel to the marked line. No assumption is made that different host support lines are nonconjugate. Whole sides of the two hosts can be aligned by actual words; the calculation keeps all of them. Then in a hypothetical compact three-core witness **a nondegenerate closed subinterval of a true side consists entirely of points of infinite actual physical component**, including when the angular group is infinite. Off a countable exceptional parameter set, the signed imbalance also forces an ordinary rim point on the finite list of candidate arms to start an infinite physical ray carrying nonzero transverse area-density contrast in each physical move. This does not identify the same charged rim arm for every parameter, or give a uniform interval length.

Write \(G\) for the normalized actual affine group, \(\ell=p+\mathbb R e\) for a charged affine corner line, \(e\) a unit tangent, \(N=R_{\pi/2}e\), and \(\mathcal O=G(p,\mathbb R e)\) for its **unoriented** marked orbit. As before the actual corner flag \(b_P(x,L)\) is \(+1\) for the starting endpoint of the CCW side in direction \(L\) and \(-1\) at its ending endpoint. There is a marker \(\psi\) with sign transformation \(\det Q_g\) and
\[
       \sum_{\mathcal O}\psi(x,L)(b_S(x,L)-b_T(x,L))=D\ne0 .
\]
The nonzero second-moment orbit has **trivial flag stabilizer**: the center is outside the one-scalar offset space so has no nonidentity direct stabilizer, and a reversing stabilizer of this flag would negate the same nonzero marker. This proof only requires that the marked stabilizer be finite and orientation-preserving; if needed its uniform cardinality multiplies the displayed derivative.

## 1. Differentiate a finite list of actual side intervals

Let \(\mathcal F\) consist of all \(g\in G\) sending \(\ell\) onto some true supporting line in either host. The setwise stabilizer of any one such line has at most four elements: the linear part preserving an unoriented direction has at most four choices, and two maps with the same linear part would differ by a translation parallel to that line. Parallel translates in the angular orbit have the same prohibition by conjugation in \(G\). Thus \(\mathcal F\) is finite; do not count a frame twice merely because a support line is shared by both hosts.

For each \(g\in\mathcal F\) and \(P=S,T\) pull the polygon back by \(g^{-1}\). On the reference line parametrize by \(x_s=p+s e\). Put \(j_{g,P}(s)=+1\) on the **open** side intervals of \(g^{-1}P\) supported on \(\ell\) with material locally on the \(+N\) side, \(-1\) on those with material on the \(-N\) side, and zero elsewhere. Endpoints are ignored when taking one-sided limits. Define the signed step function
\[
              d(s)=\sum_{g\in\mathcal F}\bigl(j_{g,S}(s)-j_{g,T}(s)\bigr).
\]
As \(s\) increases through a true endpoint in the pulled-back polygon, the jump in \(j\) is its CCW start-minus-end flag. This holds for an edge oriented in either direction: when it is oriented \(-e\), its interval carries \(-1\) and the left endpoint is the CCW *end*. A reversing \(g\) reverses the CCW order upon pulling back. Consequently
\[
  d(0^+)-d(0^-)=
    \sum_{g\in\mathcal F}\det Q_g\,
        \bigl(b_S(gp,Q_g\mathbb R e)-b_T(gp,Q_g\mathbb R e)\bigr)
       = \psi(p,\mathbb R e)D\ne0                                      \tag{1}
\]
for the normalized \(\pm1\) marker and trivial flag stabilizer. Each nonzero actual corner incidence in the orbit occurs exactly once. Thus on a nonempty open interval \(I\) immediately to one side of zero, \(d\) is a constant nonzero integer. Shrink it so that every contributing \(j_{g,P}\) is constant there. At least one such true ordinary side is present; the signs need not all agree.

## 2. The area current for almost every point of this interval

Except for a countable subset of \(s\in I\), the following both hold:

* If \(a x_s\) is on a true rim, \(a\ell\) is its supporting line and \(a\in\mathcal F\); \(a x_s\) is not a corner. A transverse intersection gives at most one exceptional \(s\) per frame and supporting line.
* The full ambient stabilizer of \(x_s\) is trivial. A nonidentity affine element fixes at most one point on \(\ell\) unless it fixes \(\ell\) pointwise, in which case it would be the reflection in \(\ell\), incompatible with the nonzero original marker.

For such \(s\), index every point \(a x_s\) of its ambient orbit by the **unique** frame \(a\). Attach the ordered unit normal \(Q_a N\) there. Its transport to \(f_i a x_s\) is exact for each original motion, including reflections. In each tag and for each actual density take its area averages on two opposite fixed-opening cones centered on the positive and negative marked normals inside a shrinking disk. Use the same angular opening, strictly between \(0\) and \(\pi/2\), on all sites. Pass to a common convergent subsequence of radii for the countable collection of averages at this fixed \(s\). Their positive-minus-negative difference gives a signed edge current, agreeing on the two ends of each allowed label; zero edges can be dropped. At rim incidences the **host** jump across the marked normal has precisely the sign \(j_{a,P}(s)\), since the attached line is tangent. At all other sites the host jump is zero (interior or exterior). Therefore the current has only finitely many charged nodes and net charge \(d(s)\ne0\).

The [finite-cut/reachability argument](marked_corner_sector_current.md#2-a-fixed-opening-current-measuring-real-area) produces a directed simple ray from a positive-charge ordinary true-rim node after a possible global sign reversal. The selected charged node need not be the same frame or host for all \(s\). Freeness makes the ray physically simple with its host tags retained. A nonzero edge gives positive ordinary upper density of its actual supported label in the two-dimensional ball, and nonzero mean oscillation there; every actual node on the ray is carried by an original motion. There are only finitely many rim nodes in the entire tagged orbit at this \(s\), so eventually two distinct active labels oscillate at each *interior* site. No uniform lower bound on the size of those oscillations or common choice of radii across different \(s\) is used.

## 3. A closed true-side interval, including at irrational angles

There are only finitely many possible starting pairs \((P,g)\) of a true tag and charged frame, all sending \(I\) into ordinary side intervals of their host. For each define \(E_{P,g}\subset I\) by: for every positive integer \(k\), there exists a legal actual closed-owner word of length \(k\) from the tagged \(g x_s\) for which the **tagged affine prefix frames** are distinct. The latter is a combinatorial condition on the affine transformations, not a pointwise inequality on their images. At each fixed \(k\) legality for any such word is a closed condition on \(s\), and there are only finitely many words. Hence \(E_{P,g}\) is relatively closed. At a point of \(E_{P,g}\), a locally finite prefix tree supplies an infinite word with distinct tagged prefix frames. For each nonexceptional \(s\) from §2 some \(E_{P,g}\) contains \(s\). Their finite closed union contains the dense complement of a countable subset and hence equals \(I\). By Baire, some \(E_{P,g}\) contains a nondegenerate subinterval.

Even for infinite angular image there is at most **one** possible point on \(\ell\) with infinite full point stabilizer. In fact if \(x\ne y\) on \(\ell\) are centers of rotations in \(G\) with respective multipliers \(u,v\ne1\), their commutator is translation by \(t=(1-u)(1-v)(x-y)\), up to an immaterial reversal of the commutator convention. Since translations are closed under addition and conjugation by those rotations and their inverses, there is also a group translation by
\[
           (1-u^{-1})(1-v^{-1})t=|1-u|^2|1-v|^2(x-y)\ne0.
\]
This is parallel to \(\ell\), forbidden. Any infinite subgroup of isometries fixing one point contains a nonidentity direct rotation: the direct subgroup has index at most two and a translation fixing a point is the identity. Shrink the subinterval furnished above to a nondegenerate *closed* interval avoiding the at-most-one such center. Every point there has finite stabilizer, as do its group images. Distinct tagged prefix frames therefore visit infinitely many distinct tagged physical locations even at the other exceptional \(s\) omitted in §2. The corresponding \(g\)-image gives the announced whole closed interval on a true side.

This result allows actual words mapping different given supporting lines to one another and does not assume any of the interval's points is exclusive. With a dense tangent translation subgroup the list \(\mathcal F\) is no longer finite and the discrete derivative calculation is not justified. An infinite actual rim interval is still consistent with the outstanding wild case. These are classical necessities, not a full proof or a Lean formalization.
