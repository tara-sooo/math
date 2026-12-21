# Finite orbit accumulation: countably discrete exceptions, none on a coherent infinite carrier

**Two classical results.** They are about the *actual* finite-label
closed-owner graph of two compact hosts, not the unrestricted affine
group orbit. Reflections are allowed. The same local argument applies to
closed bad-label guards if they are used consistently in defining the
entire graph. No smoothness or area assumption is needed.

A vertex is a tagged point \((P,x)\). Actual label edges go by the given
isometry between the corresponding closed supports and back by its
inverse. All closures below are in a tagged physical plane.

## 1. Finite-center descent and isolated exceptional finite orbits

Let \(E\) be a finite connected component, let \(q\) be one of its sites,
and choose a positive radius \(\varepsilon\) so small that its closed disks
about the members of \(E\) are disjoint in each tag and avoid every label
absent at the respective center. This is possible by closedness of each
guard and finiteness of both the labels and \(E\). A step legal at a point
in those disks is also legal at its center and takes that whole disk to the
disk at the neighboring center. Their union is saturated for graph edges,
in both directions. One can shrink the common radius at will. The affine
step need not be an edge for *all* points of a transported disk.

The realized holonomy \(H_q\) means the group of isometries of the physical
plane supplied by closed walks in \(E\) from the base site \(q\) to itself.
It fixes \(q\). If \(y\ne q\) is another point in the \(q\)-disk, every
legal walk of \(y\)'s component projects to a walk at the centers. A loop
at \(y\) therefore fixes both \(y\) and \(q\) (uniqueness of its terminal
disk). Consequently its realized holonomy has at most two elements: the
identity and possibly reflection in the line \(qy\). With direct moves it
is trivial. This conclusion does **not** require the group presupposed for
\(q\) to be cyclic, nor even require \(y\)'s component finite.

Define \(D\) to be the set of physical sites lying on finite components
with *infinite realized holonomy*. Then \(D\) is a discrete subset of
the union of the two tagged planes: a sufficiently small disk around any
of its points contains no second such site by the preceding descent.
Indeed the punctured disk around **any** finite site contains no such site.
Thus \(D\) is at most countable (use a countable basis separating each
point from the rest). Discrete here does not mean closed or locally
finite at points outside \(D\); possible accumulation at infinite sites
has not been excluded.

At a finite component \(E\) of finite holonomy \(H_q\), the orbit sizes
throughout its saturated disks are bounded by \(|E|\,|H_q|\): choose a
tree-word affine frame taking the base center to each site. All paths in
the disks then act within the finite base holonomy orbit of the normalized
starting coordinate, in each of finitely many charts.
In particular for the infinite-site locus \({\cal I}\),
\[
              \overline{\cal I}\setminus{\cal I}\ \subseteq\ D .
\]
More generally let \(C_n\) be compact sets in one tag converging in
Hausdorff distance to \(C\), with a dense subset in \(C_n\) of sites
of orbit size at least \(N_n\to\infty\). A finite point of \(C\) must
also lie in \(D\), by the same finite uniform bound and Hausdorff
convergence. No hypothesis about a common word along the approximations
is needed. In particular a nondegenerate segment in \(C\) has at most
countably many finite exceptions. The subset of exceptional points is
discrete in that segment; its **relative** closure has empty relative
interior. For if a subset of an interval is discrete and dense in a
relatively open subinterval, any point of the subset in the interior
would not be isolated. Thus every relative open subsegment contains
a smaller nondegenerate closed segment consisting only of infinite
sites. This last assertion does not promise uniform length or control
of the endpoints of the original segment. Compare the stronger
all-endpoint conclusion of the earlier [annular-gap theorem](../round-32/closed_carrier_limits_and_diffuse_fixture.md)
under additional hypotheses.

## 2. Saturation of a *single fixed component* is stronger

This observation was already proved, in a carrier application, in
[Round 17, §3](../round-17/whole_carrier_mismatch.md). If \(E\) is
finite and \(F\ne E\) another connected component, then
\(\overline F\cap E=\varnothing\). Indeed choose a tagged vertex of \(F\).
Shrink the saturated union of disks about \(E\) to miss that vertex.
It then misses the entire component \(F\), yet is a neighborhood of \(E\).
Equivalently, distance to the system of centers cannot shrink along an
actual component inside the corresponding charts. This **does not**
assert that a *union* of different infinite components cannot accumulate
at a finite component.

Let \(J\) be a compact nondegenerate segment whose every point has infinite
actual orbit. Suppose a common actual carrier word, or just a sequence of
such words all legal on the entire \(J\), carries it isometrically to
segments \(g_jJ\). In a fixed tag take any uniformly convergent subsequence
of the point maps \(g_j|_J\), with limit \(g|_J\). For every **fixed**
\(t\in J\), the points \(g_j(t)\) all belong to the same actual component
as \(t\). As this component is infinite, its closure contains no finite
site by the preceding paragraph. Therefore \(g(t)\) has infinite orbit.
This holds for **all** parameters, including both endpoints. Compactness
of the segments' positions and of \(O(2)\) supplies the requisite
subsequence of parametrizations for any cluster segment admissible in
this argument. No global orbit-closedness or annular gaps were used.

## 3. Application to the Round 33 exclusive-rim argument

In [R33, §2](../round-33/exclusive_rim_infinite_triple.md), after removing
finitely many isolated first-triple roots, an entire surviving open
interval follows one common actual nonbacktracking word; the roots are
assumed infinite. Restrict to a fixed compact subinterval \(J\) of length
\(L>0\) in that open interval. The two intersecting pair-center tail
cluster sets in §3 are obtained from **this same common word**, not from
an arbitrary family of abstract straight segments. In each subsequence
one may additionally stabilize the parametrization by the angular
compactness just noted. Every point of both resulting closed length-\(L\)
segments is infinite by §2 here. The [slit-cross lemma](../round-19/triple_through_arm_area.md)
therefore supplies a full-triple segment consisting of infinite physical
sites, including its endpoints, of length \(L\) in the collinear case
or at least \(L/2\) in the transverse case, **without the R31/R32
annular-gap hypothesis**. The alternative in which the first triple
already contains a subsegment is carried by a finite actual legal word and
also preserves infinitude; the quantitative bound above is for the
tail-cluster alternative only.

In particular the *coherent* R33 all-infinite full-triple conclusion,
conditional on an exclusive true-rim interval of infinite physical roots,
holds for finite or arbitrary-rank realized holonomy and arbitrary
reflections. The generic no-rim-return and finite-rim-stabilizer
hypotheses of [R33](../round-33/diameters_and_generic_rim.md) suffice to
supply such roots on the larger-diameter host for every unequal regular
pair. They are not hypotheses one may silently impose on an unknown
witness. The unconditional local finite-center descent of §1 came from
the round lead's observation; the role of the pre-existing saturated-set
lemma and the corrected precise global scope are independently checked here.

The result is a necessary structural condition, not a contradiction. A
straight full-triple interval need not consist of three bad labels, and
a good bank is only automatic for an immediate first-triple interval.
There is no conclusion that every sequence of unrelated all-infinite
segments has all-infinite endpoints in its limit. No Lean proof claimed.
