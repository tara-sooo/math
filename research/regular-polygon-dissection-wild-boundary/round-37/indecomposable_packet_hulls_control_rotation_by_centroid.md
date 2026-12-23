# Centroids distinguish indecomposable packets and control their rotations

**Setting and scope.** In one actual placement let Lambda be the physical
seam and D a nondegenerate indecomposable compact connected set. Consider
all Euclidean frames g with gD contained in Lambda; all translations and
both signs of the linear part are allowed. Write C=conv D and o for the
area centroid of C. Then:

* The convex hulls of any two physical copies have **line-separated
  private differences**, including when the underlying copies meet on
  external composants.
* A given physical marker z=g(o) has at most |Stab_lin(C-o)| frames.
  This is finite. Locally the angle/orientation of a frame is Lipschitz
  in distance between its centroid positions. In local frame charts the
  centroid projection and inverse are therefore bi-Lipschitz on the
  placement set, with constants depending only on the body. No straight
  wing, finite angular group, regular hull polygon, positive Lebesgue
  area of D itself, or rectifiability of its seam is required.
* In particular the physical centroid footprint is compact and totally
  disconnected. This improves on total disconnectedness in frame
  space: arbitrary continuous images of totally disconnected spaces
  need not be totally disconnected.

These are restrictions on admissible frames for an indecomposable
packet, not a general nonexistence theorem. For copies of a convex
body with no packet/connected-colour comparison, private-difference
separation is not automatic (one can rotate a square about its centre).

## 1. Obtain a separator from internal composants

Use the exact [internal-composant rigidity and frame theorem](internal_composants_match_the_whole_triple_bad_shape_spectrum.md)
(4ebd1c13c7d8510a1bf865fddcdba8373206d2f1, §3). Recall why its
rigidity survives a tangential meeting: if gD,hD meet at a point of
an internal composant of gD, then unless hD lies in gD it meets every
composant of gD by definition. The finite-component bound on the
intersection in the physical seam precludes this unless gD is
contained in hD. Either inclusion of isometric nonempty compact
sets is equality (an isometry from a compact metric space into
itself is onto).

Pick an internal composant of D; its proper subcontinua through
one of its points x have dense union in D (each composant of a
nondegenerate indecomposable metric continuum is dense). For each
finite 1/n-net of points in this composant take a proper subcontinuum
through x and each net point, and take their finite union. It is a
compact connected set C_n in the same composant and tends to D in
Hausdorff distance; the nets can be selected to approximate D.
One can use nets of diameter error 2/n, which makes no difference.

For gD different from hD, the preceding rigidity makes g C_n and
h C_n disjoint compact connected sets. Their sufficiently thin open
neighbourhoods are bounded, connected, and disjoint. The [private
convex differences theorem](private_convex_differences_and_four_interior_seeds.md)
(43c05e5cdb4e6035f6d685acb21bb039de2adaf6) applies. We may first
take neighbourhood thickness to zero and then n to infinity: if
four alternating strict support signs existed in the limit they
would persist at the same four fixed normals before the limit.
Support functions converge uniformly under Hausdorff convergence.
The two full-dimensional limiting hulls thus have line-separated
private differences by the equivalent support criterion. Identical
D copies have identical hulls and are harmless. An indecomposable
nondegenerate planar continuum is not collinear (a collinear
continuum is a segment), so all final hulls have positive area.

## 2. A purely convex quantitative lemma

Let C be any convex body in the plane that is not a disk. Set its
centroid to zero. Suppose C and C'=R_theta C+t, where R_theta is a
direct rotation, have line-separated private differences. There are
constants alpha>0 and L<infinity depending only on C such that
whenever |theta|<=alpha (use the representative nearest zero),

                           |theta| <= L |t|.                    (1)

Regardless of orientation, equal centroids force C'=C. Indeed the
two bodies have equal areas A. Orient a separating affine unit
functional ell(x)=n dot x-b so that
ell(1_C'-1_C) is nonnegative everywhere. Its integral is
A n dot t. If t=0, this forces equality of the indicators almost
everywhere off the line; compact convex bodies with interior are
closures of their interior, so the bodies coincide.

Here is a proof of the quantitative bound that handles flat sides
and curved hulls without a curvature assumption. If (1) were false
there would be theta_m nonzero tending to zero, t_m=o(|theta_m|)
and separators ell_m with the preceding sign. If the two bodies
are ever identical then t_m=0 and R_theta_m stabilizes C. A
sequence of such nonidentity rotations forces C to be a disk
(the rotational symmetry group of a centred compact convex body
is closed, and an infinite closed subgroup of circle rotations is
the circle). Thus discard these cases after taking a subsequence.
The two private regions are nonempty and have equal positive
area. The separating lines meet the bounded convex hull of their
union. Passing to a subsequence, ell_m tends to an affine unit
functional ell on bounded sets.

For any compact angular interval J for which the radial boundary
point r(u)u of C misses the limit line throughout J, let c>0 be
less than its minimum distance from it. The positive radial
function r of C about zero is Lipschitz: if aB subset C subset RB,
the gauge of C is 1/a-Lipschitz and at least 1/R on the unit
circle, and r is its reciprocal there. Write r_m for the radial
function of C'. Uniformly in the angle phi,
 r_m(phi) = r(phi-theta_m) + O(|t_m|).
Indeed for any rotated hull K the two dilates (1-|t_m|/a)K and
(1+|t_m|/a)K sandwich K+t_m for |t_m|<a. This also shows the two
radial shells over J lie at distance at least c/2 from the variable
line for large m. Hence polar integration and the separator sign give

    (c/4) integral_J |r_m(phi)^2-r(phi)^2| dphi
      <= integral |ell_m(x)| |1_(C prime)(x)-1_C(x)| dx
       = A (n_m dot t_m) <= A |t_m|.

Divide by |theta_m|. Replacing r_m by r(phi-theta_m) costs o(1)
after this division. Difference quotients of the Lipschitz r^2
are uniformly bounded and converge in absolute value almost
everywhere to |(r^2)'|. Thus the derivative vanishes on J; by
absolute continuity r is constant on every connected arc of
directions whose boundary points miss the line ell=0.

If the line is not a support line having a positive chord on the
boundary, at most two boundary points are on it; a continuous
radial function locally constant except at at most two points of a
circle is constant. Otherwise the entire intersection with the
boundary is one supporting segment. On the complementary open
boundary arc all radii are equal to a fixed R_0; its endpoints
also have that radius. The body is the disk of radius R_0 centred
at zero cut by the supporting halfplane containing zero: its
boundary consists of precisely the given circular arc and the
closing chord. The removed nonempty circular cap has a strictly
positive moment in the outward normal direction (the supporting
line has positive distance from the interior zero), so the remaining
body cannot have centroid zero. Both alternatives contradict the
noncircular centred C. This proves (1).

## 3. What this gives in frame space

The hull C=conv D is not a disk. Otherwise every point of its
boundary circle is extreme, hence belongs to the original compact
D. A genuine physical seam contains no Jordan curve other than
the true rim [the full seam cycle theorem](full_physical_seam_has_only_the_true_rim_cycle.md);
no circle is the true polygon rim. Equivalently this is the
no-circle argument in the indecomposable-placement theorem.
The linear symmetry group of C-o is finite (two cosets at most
of its finite rotational subgroup). By §§1–2 all frames over one
physical centroid give the identical hull, so at most this many
full frames are possible, including reversers.

For two nearby frames of the same sign, use one frame's isometric
coordinates and shift their two body coordinates by o. Their
relative hulls are C-o and R_theta(C-o)+t, with |t| exactly the
distance between the physical centroids. By (1) their angle
difference is bounded by L|t|. Conversely the centroid projection
is Lipschitz in the frame variables. Finitely many closed angular
windows of width less than alpha, separated by determinant sign,
cover the admissible frames since the seam is compact. Each window
therefore projects bi-Lipschitzly onto its compact centroid set.
By the independent 3-by-3 intersection argument in 4ebd1c13 §3 the
frame space is totally disconnected. Each compact chart image is
then zero-dimensional. Their finite closed union is zero-dimensional:
for example an alleged nondegenerate continuum in the union has
a nonempty relatively open subset in one of the finitely many pieces
by Baire, and that subset contains a nondegenerate subcontinuum by
boundary bumping. This is impossible. No planar area-zero or
rectifiable-dimension claim for the centroid footprint follows from
total disconnectedness alone.
