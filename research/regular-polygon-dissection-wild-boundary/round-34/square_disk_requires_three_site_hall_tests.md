# A square versus a disk, or any regular m-gon with m≥25: two-site Hall tests genuinely do not suffice

**Uniform exact counterexample to a proof route, not to the four-component theorem.** Center an area-\(\pi\) square \(S=[-a,a]^2\) at zero, \(a=\sqrt\pi/2\). There is **one fixed triple of isometries**, allowing a reflection and having plane-dense relative translations, for which the full geometric allowed graph between \(S\) and **every** closed target satisfying
\[
             B_{184/185}(0)\subseteq T\subseteq B_{186/185}(0)
\]
has the following two properties. In either tag, all finite Hall tests of size one or two pass on the complement of a fixed saturated null set. Yet the same three positive target disks of radius \(1/100\) have their entire source neighborhood in just two such disks. Hence there is no fractional allocation for this pose. The family includes the disk and every centered equal-area regular \(m\)-gon with \(m\ge25\), in every orientation. The two-site result is for the geometric graph, not for a hypothetical preselected set of material guards. Exceptional exact coincidences of two rigid maps on a line need not be regarded as distinct physical neighbors.

In particular the [disk curvature proof for the triangle](triangle_disk_and_large_regular_hosts.md) and its [two-to-one strengthening](equilateral_disk_two_to_one_shield_certificate.md) cannot transfer unchanged to the square: already on a common infinite family, no obstruction using only one- or two-site allowed-neighbor counts can exclude all poses. This is *not* a fractional arrangement or a dissection of two regular hosts. Compare the [single square/dodecagon exact example](positive_word_capacity_and_hall_rank_three.md).

## 1. Fixed rational isometries

For a rational \(t\), write \(R(t)\) for rotation with cosine \((1-t^2)/(1+t^2)\) and sine \(2t/(1+t^2)\). Let \(J(x,y)=(x,-y)\). Use
\[
\begin{aligned}
c_0&=(3/2000,97/200),& f_0(x)&=x-c_0,\\
c_1&=(-2/25,-163/500),& f_1(x)&=R(19/15)(x-c_1),\\
c_2&=(289/1000,-53/125),& f_2(x)&=R(17)J(x-c_2).
\end{aligned}
\]
After normalizing by \(f_0^{-1}\) the first relative move is an infinite-order direct rotation: its two-cosine value is rational and not an integer, whereas a root-of-unity rotation would give an algebraic integer. The reverse move squares to a nonzero translation, as checked exactly below. Rotating this translation by the powers of the first rotation shows that the closed translation subgroup contains the entire circle of vectors of the same length, hence a disk of differences and the whole plane.

## 2. The finite certificate that *all* generic two-point tests pass

The stand-alone [signed rational checker](check_square_disk_uniform_rank_two.mjs), immutable commit **a13d0b4ae4406e101246528595273aad48a4245b**, uses only reduced BigInt fractions. There is no sampled grid assumption, nonlinear solver, or floating-point decision. The approximate search was only used to find the candidate. Put \(a_L=88622/100000,\ a_U=88623/100000\); for instance the familiar \(3.14159<\pi<3.14160\) gives \(a_L<a<a_U\) by squaring. Set \(r_L=184/185,\ r_U=186/185\).

To understand the test, let \(x\) be a candidate root in the square. At least one \(i\) is verified with \(f_i x\) in the **inner** disk, so \(x\) has a legal neighbor for every admitted target. A possible target neighbor \(f_i x\) cannot rely only on \(x\) if either (a) it is outside the **outer** disk, hence no neighbor at all, or (b) \(f_j^{-1}f_i x\) lies strictly in the **inner** square \([-a_L,a_L]^2\) for some \(j\ne i\). In (b) there is a different physical source neighbor except on a coincidence of two distinct affine maps. The checker proves at least two of the three indices safe in this sense. Hence at most one target vertex can have \(x\) as sole neighbor. The same test is performed at each root \(y\) of the target using the larger outer disk for the root, the inner/outer squares for first-step tests, and the inner disk for alternate targets. Delete the word saturation of the finitely many pairwise coincidence sets of rigid maps/inverses, a countable union of proper affine fixed loci, so the alternatives are indeed different sites at every point of each retained component.

This proves the claimed Hall statement: a deficient set of at most two, in a bipartite graph without isolated vertices, has to consist of two different vertices whose only neighbor is one and the same vertex. The two root checks rule this out in both directions.

Concretely subdivision starts with a square of half-width \(a_U\) or \(r_U\) as appropriate; a target box completely outside the outer disk may be skipped. For a box of half-width \(h\) all its points are at most \(2h\) from its center, a rational conservative buffer. Every single-map and two-map word used in a test preserves this distance. For example positive square membership is certified by \(\|z\|_\infty<a_L-2h\), and positive disk membership by \(r_L>2h,\ |z|^2<(r_L-2h)^2\). Negative tests use the outer thresholds with buffer added. These uniform tests are applied before subdividing the box into four; a depth cutoff throws an error, never accepts. The executed exact result, independently of the orientation of the chosen target polygon, was:
- source: 841 visited boxes, 631 certified leaves, maximum depth 12;
- target: 754 visited non-skipped boxes, 547 certified leaves, maximum depth 16.

## 3. A uniform positive 3-to-2 violation, and the regular polygon range

Take the target center \(y=(-1/5,3/5)\). Its eligible source centers are exactly \(x_1=f_1^{-1}y,\ x_2=f_2^{-1}y\). Take two further target centers \(y_1=f_0 x_1,\ y_2=f_1 x_2\). The target disk at \(y_1\) can only come from the source disk at \(x_1\), and the one at \(y_2\) only from the disk at \(x_2\). The function \(\texttt{star()}\) checks all strict inclusions using the inner bounds and all exclusions using the outer bounds, with radius \(1/100\) deducted or added, as well as pairwise disjointness in each tag. Thus the three whole target disks have only two eligible source disks, an actual positive-area Hall deficit even for the most permissive allowed relation. This tests the original three physical motions, not arbitrary words of the group they generate.

For an equal-area regular \(m\)-gon the inradius and circumradius are \(r^2=x/\tan x,\ R^2=2x/\sin(2x)\) where \(x=\pi/m\). If \(m\ge25\), \(x<63/500\) using \(\pi<22/7\). Hence
\[
 r^2\ge \cos x \ge 1-\tfrac12(63/500)^2 > (184/185)^2,\qquad
 R^2\le \bigl(1-(126/500)^2/6\bigr)^{-1} < (186/185)^2 .
\]
The inequalities follow from the elementary one-sided Taylor bounds for sine and cosine and exact rational comparisons. Centering therefore gives the advertised inclusions; no angular alignment of the regular target is needed. The proof says nothing about a different motion triple for the very same polygons.