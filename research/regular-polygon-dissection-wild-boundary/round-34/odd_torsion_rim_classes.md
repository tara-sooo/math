# An odd finite torsion subgroup: what the regular normal stars retain

**Scope.** This is a supplement to the two R34 direct-motion odd-rim flux papers, not an arbitrary-motion result. The normalized relative angular group \(\Gamma\le SO(2)\) is finitely generated. Write \(\operatorname{Tor}\Gamma=C_q\); in this note **\(q\) is odd** (possibly \(1\)). The hosts have \(n,m\) sides, with the source \(n\) odd; the orientations of the hosts, the translational parts of the three moves, and the normal alignments are unrestricted. A “finite site” means finite *actual physical closed-owner component*, never just a finite geometric angular orbit. Write \(s_k\) for the length of a side.

### Projection and signs

Identify oriented unit normals with \(S^1\) and project by \(\kappa(z)=z^q\). Then \(\kappa(\Gamma)\) is torsion-free: \((\gamma^q)^a=1\) implies \(\gamma\in C_q\), thus \(\gamma^q=1\). For \(k=n,m\), let
\[
               d_k=\gcd(k,q),\qquad \bar k=k/d_k .
\]
The normal star of a regular \(k\)-gon projects to a coset of \(C_{\bar k}\); each projected direction is represented by exactly \(d_k\) physical sides. A source class is the family of these physical sides with one projected outward normal.

Normalize the two placement frames by one move. Admissible linear source-to-target frames lie in a single torsor of \(\Gamma\) and relative same-tag frames in \(\Gamma\). If two source-to-target angular frames send *some* source outward normal to *some* target outward normal, their ratio is a root of unity (of order dividing \(\mathrm{lcm}(n,m)\)) and hence belongs to \(C_q\). All such frames thus have a **single projected angular part**. Positive cross-alignment is only an angular necessary condition; it does not certify that a rigid word or a physical path matches one of the actual lines. If no angular alignment exists there are no positively matched classes. Otherwise the number of source classes with projected positive matches is \(\gcd(\bar n,\bar m)\), the size of the intersection of the two corresponding cosets. Every positively aligned source class has only one projected positive target class.

On a fixed pointed source rim line, same-tag returns to ordinary true source sides may be compared as *oriented* normals. A negative match would require a relative rotation by minus an \(n\)-th root of unity. This has even order since \(n\) is odd, and is not in \(\Gamma\). Every same-tag positive match has rational angle, hence its phase belongs to \(C_q\). In particular all ordinary source rim sites in an actual finite component through a given source side belong to a single source class, with the same jump sign.

### Finite actual rim mass

For each source class \(E\), the arclength of **all ordinary finite source rim sites** on its physical sides is zero if \(E\) has no positive target alignment and is at most \(d_m s_m\) otherwise. Here is the mass count, with the usual null degeneracies removed (vertices, transverse support intersections and isolated fixed points, and their countable actual saturations). On the countable union of actual images of the true supporting lines, every generic rim site of its component is on the transported pointed line. The finite-component sector-jump balance, comparing the opposite normals at a regular side, gives
\[
                           a=b_+-b_- \le b_+ .
\]
Here \(a\) counts the ordinary source rim sites, all in \(E\) and all with positive sign; \(b_\pm\) count positive/negative ordinary target rim sites. This identity follows by summing the two one-sided chamber counts over the finite component in the generic local transported frames: each closed-owner germ contributes equally before and after its original rigid move. It is the same finite-rim balance used in the companion papers; we are not adding a zero-boundary-area assumption. For a nonempty source class count, distribute weight \(1/b_+\) from each of its \(a\) source sites to every one of the \(b_+\) positive target sites in that component. Those target sites all lie on the \(d_m\) physical sides of one aligned target class. Incoming weight there is at most one; outgoing weight from each source site is one. Arclength is preserved by all actual words. Choosing the first representative in a countable enumeration of words for each distinct endpoint proves the integration identity without multiplicity from stabilizers. Summing therefore gives the claimed bound. All finite-component conditions here are Borel by countable finite-word reachability.

Consequently if an **exclusive true vertex** belongs to the odd polygon and almost every exclusive ordinary point of that polygon has finite actual component, then
\[
                             \boxed{\bar n\mid \bar m.}
\]
Indeed its two adjacent true sides have open intervals of exclusively owned points and both must align positively. Their projected normals have ratio a primitive \(\bar n\)-th root (including the trivial case \(\bar n=1\)); both are sent by the same projected rotation into the target projected normal star. The ratio of two such target directions belongs to \(C_{\bar m}\). Thus failure of this divisibility forces a positive arclength of exclusive infinite roots in the odd polygon. In particular it does so for mixed parity, where an exclusive vertex on the odd polygon was proved in the geometry section of [the companion note](odd_smaller_even_larger.md), independently of the motions: use the count for the smaller odd host, and the support-fan and square arguments for the larger odd host. As in the companion note, a positive length of exclusive infinite roots gives a full-triple straight segment containing a positive-arclength subset of infinite sites; it is not necessary that the entire segment be infinite.

### Coprime odd torsion does not change the two main odd-rim flux statements

If \(\gcd(q,nm)=1\), then \(d_n=d_m=1\). All previously used same-tag rational positive rotations aligning ordinary true normals are the identity. Two positive cross-aligning rotations have ratio of order dividing both \(q\) and \(\mathrm{lcm}(n,m)\), so their **actual angular parts**, not only their projections, agree. Negative same-tag matches on an odd polygon remain impossible. These are precisely the angular uses of torsion-freeness in [the odd–odd flux proof](odd_odd_positive_rim_flux.md) and [the mixed-parity proof](odd_smaller_even_larger.md). Pointed-line exceptional fixed points of nonidentity direct isometries are still countable, and the finite actual mass count above applies. The conclusions, including the displayed strict perimeter lower bound in the odd–odd paper, therefore hold unchanged with this coprime odd torsion.

For \(q\) odd with a common factor, the class-wise estimate and divisibility test above remain valid; they do **not** in general imply either full previous perimeter estimate or a contradiction when the divisibility holds. Even torsion can contain the half-turn and destroys the same-tag odd-source sign step. Reflected motions are not covered by the angular analysis in this note. An actual full-plane dense translation group, if present, is independent of these angular hypotheses. None of the flux conclusions already excludes shared straight triples or proves the global conjecture.

**Review.** The quotient, sign, mass cap, divisibility, and coprime cases were independently audited before recording.
