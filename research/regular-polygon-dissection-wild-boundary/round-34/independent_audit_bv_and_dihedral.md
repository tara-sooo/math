# Independent audit: Round 33 polar BV and dihedral carrier closure

Reviewed the two [Round 33 drafts](../round-33/RESUME.md) at immutable
`ab9ed009f4f2b81599c8efef9db171f9934d5866`, against the R14, R16, R19,
R31 and R32 prerequisites. These are **classical, conditional** statements in the
original compact-piece model. No Lean verification or solution of the remaining
dense branch is claimed.

## 1. A single BV allocation and the whole normal star

Let the three allowed isometries be normalized by moving the target so one
is the identity. Let \(\Gamma\le O(2)\) be the actual countable group of their
linear parts. Write \(\pi(n)=\Gamma n\) on unit *oriented* normals; this
is a set-theoretic orbit label, not a Hausdorff topological quotient.
For each polygon define the finite signed atomic profile
\[
 L(P)=\sum_{e\subset\partial P}|e|\,\big(\delta_{\pi(n_e)}
                                     -\delta_{\pi(-n_e)}\big),
\]
where \(n_e\) is the outward unit normal. Here and below polygonal edges are
maximal edges and vertices contribute no arclength.

**Theorem.** If a supported measurable fractional assignment for the two
polygonal hosts has *one* global \(BV(\mathbb R^2)\) label density, then
\(L(S)=L(T)\). The other two densities may be arbitrary bounded measurable
assignments. Both direct and reversing motions are permitted. If the two
hosts are distinct equal-area regular polygons, this implies that **each
host's normal star can be sent onto its own negative by an element of
\(\Gamma\)**.

Here supported densities are zero outside their allowed regions, have
source sum \(1_S\), target sum \(1_T\) after their respective motions,
and are nonnegative. The assertion needs just the marginal identities
and bounded compact supports. No BV hypothesis on actual dissection pieces
or measure-zero hypothesis on their form of common boundary is imposed as
part of the original problem; the theorem instead restricts which auxiliary
assignments can exist.

### Audit of the coboundary-to-jump step

For one orbit \(C=\Gamma n\), put
\(\sigma_C(\nu)=1_C(\nu)-1_C(-\nu)\). It is countable-support Borel,
\(\Gamma\)-invariant and odd. If \(C=-C\) the test vanishes automatically.
For scalar \(v\in BV\), put
\[
 J_C(v)=\int_{J_v}(v^+_\nu-v^-_\nu)\sigma_C(\nu)\,d\mathcal H^1 .
\]
Orienting an approximate jump differently leaves its contribution unchanged.
It is absolutely convergent and additive: on the joint rectifiable jump set
of a pair of BV functions there are common half-space traces almost
everywhere; outside it their sum has no additional jumps of positive
\(\mathcal H^1\)-measure. An isometry with orthogonal part in \(\Gamma\)
preserves \(J_C\), regardless of determinant. For polygon indicators
\(J_C(1_P)=-L(P)(\{C\})\) with the outward convention.

Choose the target normalization with one of the *other* two moves as
identity, writing \(g,h\) for the remaining moves, \(u\) the proposed BV
density transported by \(h\), and \(w\) the measurable density transported
by \(g\). Changing the normalized identity to another label does not change
the generated group of linear parts and does not change the target's
profile. Subtracting the marginal identities gives
\[
 d=1_S-1_T-u+u\circ h^{-1}=w-w\circ g^{-1}.
\]
Thus \(d\in BV\), while \(w\) need not be BV. We show \(J_C(d)=0\).

* If \(g\) has finite order \(m\) (including a reflection), summing its
  translates of \(d\) gives zero, hence \(mJ_C(d)=0\).
* If \(g\) is a nonzero translation or nontrivial glide reflection, iterates
  of its even powers eventually displace any fixed bounded set off the
  support of \(w\). On a bounded open neighborhood of that support,
  telescoping expresses \(w\) as a finite sum of moved copies of \(d\).
  A smooth cutoff equal to one on the support gives \(w\in BV\) on the
  whole plane. Therefore \(J_C(d)=0\).
* The remaining case is an irrational rotation about \(o\). On a countable
  cover of punctured bounded annuli by polar-coordinate charts, smooth
  coordinate changes and the BV slicing/trace theorem identify almost every
  angular slice of \(d\) with a one-dimensional BV function. Its jump at a
  transverse intersection equals the difference of the two planar traces in
  increasing angular order. One may use Ambrosio–Fusco–Pallara,
  [*Functions of Bounded Variation and Free Discontinuity Problems*](https://academic.oup.com/book/53762),
  §3.11, especially Thm. 3.108; for the coordinate change see also
  [Robyr, Thm. 1.14 and Rmk. 1.15](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Roger.pdf).
  Ignore the single center. Fubini restricts the same bounded coboundary
  equation to a.e. such circle; the transfer slice is just measurable.

  Here is the needed extension of the [R32 split-circle proof](../round-32/angular_endpoint_rim_balance.md)
  from a step function to an arbitrary 1D BV slice. Take a regulated
  representative and split the circle at the countable rotation saturation
  of its jumps; give each doubled point a positive gap length, with sum
  finite. The two trace values give a continuous lift (one-sided limits,
  including at accumulating gaps), and the lifted rotation is minimal
  because every nonempty order-open set contains the full preimage of an
  ordinary open interval. On a conull set the signed-time partial sums are
  bounded by twice the transfer bound; continuity gives the same uniform
  bound upstairs. In the corresponding real-height skew product there is
  a compact minimal invariant subset: start from any bounded bi-infinite
  lifted orbit and take a minimal compact subset of its closure. Its
  projection is surjective. Two different heights over one point would
  make the minimal subset coincide with its nonzero vertical translate,
  impossible by compactness. It is a continuous transfer graph. The
  difference of its values across the split gap tends to zero along *both*
  tails of every rotation orbit, by uniform continuity and summability of
  gap lengths. Telescoping the jumps of the slice thus yields sum zero
  on each angular orbit. The possibly infinite sum is absolutely convergent
  by one-dimensional total variation.

  It is important not to identify arbitrary jump tangents at two orbit
  points by arithmetic alone. For each integer \(k\), points of
  \(J_d\cap g^{-k}J_d\) where the two approximate tangent lines disagree are
  \(\mathcal H^1\)-null by rectifiability. Their radius image is Lebesgue
  null; exclude the countable union of these images, together with the
  exceptional radii for slicing and coarea. For the other radii the normals
  of any two transverse jumps in the same angular orbit do agree after
  rotation, up to sign. The coarea Jacobian of \(x\mapsto|x-o|\) on
  \(J_d\) is \(|\nu\cdot e_\theta|\), \(e_\theta\) the unit positive
  angular tangent. The slice jump is
  \(\operatorname{sgn}(\nu\cdot e_\theta)(d^+_\nu-d^-_\nu)\).
  The multiplier \(\sigma_C(\nu)/(\nu\cdot e_\theta)\) is independent of
  either choice of normal and constant along each orbit of transverse
  sliced jumps. Its product with the slice jump gives exactly the coarea
  integrand. Points with zero Jacobian in the tested class are negligible
  in \(\mathcal H^1\): their radial normal belongs to the countable
  \(C\cup(-C)\), so they lie on a countable union of rays through \(o\);
  a positive-length intersection with a ray would instead have radial
  tangent almost everywhere. Coarea applied first to the *absolute*
  weighted jumps gives a finite integral bounded by \(|D^j d|(\mathbb R^2)\).
  Thus for almost every radius the weighted sums may be regrouped by orbit,
  and each vanishes by the preceding 1D result. Hence \(J_C(d)=0\).

Consequently \(J_C(1_S)=J_C(1_T)\) by invariance of the \(u\)-term, proving
the asserted profile equality. A different cut at the origin of the angular
coordinate is covered by an overlapping polar chart, not an exceptional
boundary arc.

### All-or-nothing cancellation for regular polygons

For a regular \(n\)-gon \(P\), its outward normal star \(N_P\) has \(n\)
equally spaced elements and all edges the same length. If some
\(R\in\Gamma\) carries even one member of \(N_P\) into \(-N_P\), then
\(R N_P=-N_P\): an orthogonal image of a regular normal star is
determined, as an unordered set, by its order and one member. The positive
and negative orbit masses therefore coincide, so \(L(P)=0\). Otherwise the
two projected supports are disjoint, and its total variation as a *finite
atomic vector* is exactly \(2\operatorname{Per}(P)\). For fixed area
\(A>0\) the perimeter is \(\sqrt{4A\, n\tan(\pi/n)}\), strictly decreasing
with \(n\), since \(\tan x/x\) is strictly increasing for
\(0<x<\pi/2\). Distinct regular hosts cannot have the same nonzero norm;
equality of profiles therefore requires both profiles zero.

An even regular polygon has centrally symmetric normal star and so always
has zero profile. For odd \(n\), if \(\Gamma\le SO(2)\) and
\(-I\notin\Gamma\), no star normal can go to the negative of another:
such a rotation has multiplier \(-\zeta_n^j\), whose \(n\)-th power is
\(-1\). **Thus any odd host in this direct lane forces every individual
density of every fractional allocation to be non-BV**, with *no*
cross-host orientation or individual-side isolation hypothesis, and even
if the group has odd-order torsion. In a mixed group not containing
\(-I\), an odd star folds precisely when the *linear group* contains a
reflection with axis parallel to one of that host's edges. Indeed if its
normals have angles \(\theta+2\pi j/n\), an outward-to-inward reflection
axis has angle \(\theta+\pi/2+\pi(i+j)/n\bmod\pi\), which, because
\(n\) is odd, runs exactly through the edge-line directions. This describes
linear axes, **not** an actual mirror line required to contain an edge.

If a particular actual core has plane-null topological boundary, the
supported density for that label equals its indicator almost everywhere
and consequently the corollary requires its perimeter to be infinite when
applicable. There is no inference of positive area from failure of BV,
and no implication that regular closedness gives BV. In particular arbitrary
all-three-non-Jordan cores need not violate the necessary condition.

## 2. Reflected annular gaps and exactly where compactness applies

The [Round 33 mixed extension](../round-33/mixed_reflection_annular_extension.md)
is valid, with the following details supplying the local and global audit.

* Normalize one of three motions to identity. If one of the remaining
  orthogonal generators reverses orientation, the orientation-preserving
  subgroup of their orthogonal image is cyclic, generated by the one rotation
  or by the product of the two reflections. A point stabilizer injects under
  the linear-part map, as a translation fixing a point is the identity.
  More precisely it suffices to use the realized center-loop holonomy on
  a finite physical component; it is a subgroup of that stabilizer. Its
  direct subgroup is finite or cyclic generated by an irrational rotation
  \(s\) about the center \(p\). The reversing coset, when present, has
  representative a reflection \(R\) through \(p\).
* In the [R32 disjoint saturated disk charts](../round-32/realized_holonomy_annular_gaps.md),
  left-multiplication of a frame \(s^n R^\epsilon\) by a chart step
  \(s^d R^\eta\) changes the signed integer \((-1)^\epsilon n\) by
  \((-1)^{\eta+\epsilon}d\). The finite step list bounds increments by
  \(M\), and each signed integer represents at most two possible frames
  at a given chart. Thus a physically simple infinite ray escapes to one
  signed infinity; its visited integers meet every sufficiently remote
  integer within \(M\). At the visited internal vertices a frontier is
  actually present. Rotating back at most \(M\) steps and optionally
  reflecting puts the whole dense rotation half-orbit at that radius in
  one fixed finite union of closed nowhere-dense transformed frontiers.
  Work inside invariant **closed** subdisks of the smaller chart radius,
  or use relative closure there. The radii of complete circles in that
  union form a closed nowhere-dense set locally: an interval of such
  radii would give an open annulus. The case \(M=0\) is uniformly finite.
* On a compact positive-radius subband of the complement there is a
  uniform bound on finite orbit sizes. Otherwise bounded degree supplies
  arbitrarily long physically simple paths. A subsequence gives a limiting
  start in one chart and freezes each finite label/site prefix. Closed
  guards preserve legality. In each finite prefix the tagged affine
  frames are distinct. At a positive limiting radius at most two frames
  per site may map its initial vector to one physical vector: rotations
  act freely there, and at most one reflection can fix that nonzero vector.
  The infinite limit walk thus visits infinitely many physical vertices;
  its locally finite component has a simple infinite ray, contradicting the
  excluded-radius condition. No assumption of freeness *on a reflected
  carrier line* is used.
* Under the R33 generic tagged line-return and finite-rim-stabilizer
  exclusions, a co-countable set of points on each open side has just one
  rim site in its affine orbit. A finite physical orbit there violates the
  sector-angle area balance. Any exceptional finite rim point, including a
  corner, would have a saturated finite-component neighborhood by its finite
  stabilizer, contradicting those neighboring points. A larger-diameter
  regular host has an exclusive interval by the opposite-vertex
  independence argument in [R33](../round-33/diameters_and_generic_rim.md).
* The [R33 exclusive-rim proof](../round-33/exclusive_rim_infinite_triple.md)
  uses only finite physical-owner incidences, clearance, and isometric
  half-disk transport up to first triple. At that first interior triple the
  arriving owner's full/empty banks confine other triple points to a
  straight line. The R16 closed trace bound reduces local alternatives to a
  subinterval or isolated point; R14 bounds the latter globally and reverse
  bivalent paths bound their exclusive roots. On a surviving open root
  interval each finite label prefix is locally constant, hence the entire
  simple ray word is constant by connectedness. Its periodic alternative
  is impossible for a translation/glide by escape, a finite-order motion
  by physical repetition, and an irrational rotation by the circle-free
  property of a single carrying frontier. The pair-collision argument
  therefore produces actual positive-length limiting pair segments. R19's
  slit-cross lemma gives a shared full-triple arm. The very same segments
  are limits of uniformly long *whole* simple-ray carriers, all of whose
  points have infinite physical orbit; the annular gaps just proved
  therefore apply exactly as in the [R32 connected-limit lemma](../round-32/closed_carrier_limits_and_diffuse_fixture.md).
  No pair of word frames need be assumed distinct on every possible
  reflected test line when using these *actual*, pointwise simple rays.

**Scope.** In the genuinely mixed generic regime this verifies a straight
full triple subinterval consisting entirely of infinite-orbit points.
An incoming nondegenerate straight good bank is guaranteed on the immediate
first-triple alternative, **not** on an arbitrary limiting triple arm.
Full triple is not the same as triple-bad. The generic line/center hypotheses
cannot be imposed on an unknown witness by rotating its moves relative to
fixed hosts. A full-plane-dense affine group by itself does not imply a
single point has infinite *actual* orbit. None of these reviewed implications
eliminates the unrestricted final case.
