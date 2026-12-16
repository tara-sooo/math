# Distinct regular diameters, generic infinite rims, and a required straight triple carrier

**Classical generic structural corollary, not a universal exclusion.** For every pair of distinct equal-area regular side counts the host diameters differ. The larger-diameter host has an exclusive true-rim interval. In the generic no-rim-return pose regime described below, every rim point in both placements has an infinite actual closed-owner component, even if the angular group is not cyclic and even when reflections are allowed. Combining these inputs with the [exclusive-rim whole-carrier/triple-arm theorem](exclusive_rim_infinite_triple.md) forces a nondegenerate straight **full closed triple** interval of infinite actual orbits in the all-three-non-Jordan model. This is a necessity for candidate generic witnesses, not a claim of nonexistence or that the generic conditions hold for every exact solution.

## 1. Equal area and equal diameter do not occur at distinct regular side counts

Set \(u=2\pi/n\). At fixed diameter \(D\), the area coefficient \(8A/D^2\) for an even \(n\)-gon is \(n\sin u\); for odd \(n\) it is \(n\sin u/\cos^2(u/4)\), since its farthest vertex separation is \(2R\cos(u/4)\). Among even counts the coefficient is strictly increasing because \(\sin u/u\) is strictly decreasing in \(u\in(0,2\pi/3]\). It is also strictly increasing among odd counts. In fact \(u\cos^2(u/4)/\sin u\) is strictly increasing in \(u\) there: its logarithmic derivative is
\[
                         1/u-\cot u-\tfrac12\tan(u/4)>0.
\]
To check this, \(1/u-\cot u>u/3\) follows from the positivity of
\(\sin u-u\cos u-(u^2/3)\sin u\), whose derivative is \((u/3)(\sin u-u\cos u)>0\). Also \(\tan(u/4)\le (u/4)\sec^2(u/4)\le u/3\), since \(u/4\le\pi/6\). The reciprocal relationship to the area coefficient yields the claimed odd monotonicity.

For odd \(n\) and even \(m\), equality of the area coefficients would force \(m<2n\). Indeed with \(x=\pi/n\) the odd coefficient is
\[
   \frac{n\sin(2x)}{\cos^2(x/2)}
       =2n\sin x\,\frac{\cos x}{\cos^2(x/2)}
       < 2n\sin x ,
\]
and the last quantity is the coefficient for the even \(2n\)-gon. For odd \(n\ge7\) use an algebraic embedding sending \(\zeta_n\) to \(\zeta_n^{-2}\), extended to the field containing both polygon coefficients and \(i\). In the denominator \(\cos^2(\pi/(2n))=(1-\cos(2\pi j/n))/2\) with \(j=(n-1)/2\), and \(-2j\equiv1\bmod n\). The absolute value of the image of the odd coefficient is thus
\[
             \frac{n|\sin(4\pi/n)|}{\sin^2(\pi/n)}
                  =4n\cot(\pi/n)|\cos(2\pi/n)|>2n .
\]
The strict bound follows already from \(\pi/n<\pi/6\). The image of the even coefficient always has magnitude at most \(m\), since its sine is a root-of-unity expression and the image of \(i\) has modulus one. This contradicts \(m<2n\). For \(n=5\) the same conjugate has square \(50+10\sqrt5>64\), while \(m\le8\). For \(n=3\) the coefficient is \(2\sqrt3<4\) and all even \(m\ge4\) have coefficient at least 4. This proves the diameter claim without a numerical side-count cutoff.

## 2. The larger mouth of the vertex diameter graph forces exclusive rim arcs

In an \(n\)-gon with larger diameter, no core can contain two farthest vertices, since its congruent image is contained in the smaller-diameter host. For even \(n\) the graph of farthest vertex pairs is a matching of opposite vertices. For odd \(n\) it is the \(n\)-cycle given by steps \((n-1)/2\) around the vertex list, since that step is coprime to \(n\). In either case any independent subset has at most \(\lfloor n/2\rfloor\) vertices. The three owners therefore have at most \(3\lfloor n/2\rfloor\) vertex incidences in total. Since each vertex has at least one owner and each nonexclusive vertex uses at least two incidences, there are at least
\[
                              2n-3\lfloor n/2\rfloor>0
\]
exclusive vertices. Each has an actual exclusive rim interval on either incident side by positive distance from the other two closed cores. This applies to the actual three-core regularization, not to an arbitrary three-label allocation with arbitrary diameter.

## 3. Generic no-line-return and finite point stabilizers on the rims

Normalize one labeled motion to the identity, keeping the two tagged host placements. Suppose:

1. No nonidentity actual group element sends a true host supporting rim line onto any true host supporting rim line (with either tag). The identity has no common rim line across the two placements.
2. No nonidentity **direct** actual isometry fixes any point of a true host rim.

Every point stabilizer on a rim is then finite, of order at most two: the determinant sign is injective on the stabilizer because its direct kernel is trivial. This also covers mixed-orientation groups. On a fixed open true side, each nonidentity word can produce at most one rim hit per candidate side line, by 1, and the identity has no other target line coincident. Thus outside a countable set of points of that side, the tagged rim site is the only true-rim incidence in its whole affine orbit. Any such site has infinite actual component: a finite actual component with one ordinary rim and all other points interior fails the exact disk angle budget \(2(I_S-I_T)\pm1=0\) of [R32](../round-32/finite_orbit_angle_ledger.md).

If a remaining rim point were finite, take a small finite system of saturated disks about its actual orbit, as in [R32](../round-32/realized_holonomy_annular_gaps.md). All chart holonomy maps fix the base point, and hence lie in its finite stabilizer. The nearby components in those disks therefore have uniformly finite cardinality. This contradicts the infinitely many arbitrarily close generic side roots just established, including if the original point is a corner and the roots approach along one incident side. This proves **every** rim point infinite under 1–2, without assuming cyclic ambient angles or no reflections.

The conditions are genuinely generic pose restrictions. One precise formulation is to take any fixed normalized motion triple and independently vary its common direct conjugation \(z\mapsto R_\varphi z+b\) while keeping the two polygon hosts fixed. Countably many nonidentity words are involved. A nonidentity pure translation's image of a supporting line can coincide with another only when the rotated displacement has a specified signed normal component, a finite choice of \(\varphi\), if the lines are parallel. A nontrivial direct rotation's center moves by \(b\) and can be kept off all finitely many rim lines; its image of a line can be kept from coinciding with any fixed target line by varying \(b\), since \(I-R\) is invertible. A reversing word's reflected **line direction** can meet the precise target direction only at finitely many common conjugation angles \(\varphi\), independently of its translation. This excludes all forbidden nonidentity incidences for almost every such conjugation. If needed, independently vary the relative host position to avoid identity coincidence of lines across the two tags. Common conjugation preserves the actual full-plane-density property of the group, but it does not carry a given fixed-host dissection to another one. Therefore an exceptional solution could still lie on an excluded incidence locus. This genericity statement is about the allowed motion/host parameter configurations, not about a conditional distribution on witnesses.

## 4. Structural corollary

Apply the exclusive-rim theorem to an exclusive straight interval of the larger-diameter host. Its points have infinite actual components by §3. If a first full triple contact locally yields a trackable straight triple subinterval, the output is immediate. Otherwise the finitely many isolated first-triple sites remove only finitely many starting roots, giving a nondegenerate whole good carrier. Contrasting actual pair cluster limits and the slit-arm lemma then force a full triple arm; the compact carrier-limit theorem makes its orbit infinite at every point when its hypotheses are met. Under conditions 1–2, finite centers on the relevant limit may have noncyclic stabilizers off the rim in an exceptional affine arithmetic lane; for the all-infinite conclusion via closed-carrier limits require the finite-orbit annular-gap hypothesis globally along these limits, for example the generic direct algebraically independent case of R31. In the more general no-rim-return setting, the conclusion supplied unconditionally by the carrier word is a **nondegenerate straight full triple interval**, rather than an assertion about every orbit on a limiting arm. In the cyclic-stabilizer/gap setting the stronger all-infinite conclusion holds. Neither conclusion makes triple badness automatic or supplies a contradiction for witnesses with substantial full triple intervals.
