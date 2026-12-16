# A nearest-frontier spray makes actual escaping half-openings summable

**Round 27, paper supplement.** Continue the exact regularized three-core D3 setting and the [one-bank actual bad-ray lemma](one_bank_bad_escape.md). On the selected actual escaping rays every internal vertex has two closed owners (e.g. the seed exclusions are justified when no full triple contact contains a nondegenerate straight interval on the actual carrier lines). The local statements also apply to a bad ray visiting triple points provided the tracked half-side guard at those individual switches remains positive, as below. There is no restriction on the actual angular group or projected normal rank.

For an internal point \(x_k\) of an asymmetric escaping ray, let \(R_k>0\) denote the maximal full half-disk radius in the open interior of the active owner that occupies the tracked half-side. The tracked normal is the actual transport of the seed's outward normal. For each sign class \(\varepsilon=\pm1\) relating this normal to the D3 law's oriented line normal, one has
\[
       \int_{\text{escaping sign class }\varepsilon}
                \sum_k R_k\,d\lambda
        \ \le\ 2\sum_{P,i} |U_{P,i}| .
\]
Here \(\lambda\) is the D3 endpoint germ measure, \(P\) ranges over both tags, and the signs are only this comparison of normals, not the positive/negative divergence of the D3 endpoint. If mixing both comparison classes use the conservative factor \(4\) instead of \(2\). In particular on almost every such actual bad escaping ray the half-opening radii are **summable** and tend to zero. The earlier projected-rank-two AC time-averaging argument is not needed for this conclusion.

## 1. Unique nearest point gives disjoint rods at all angles

Fix one tagged open core \(U=U_{P,i}\), with frontier \(F=\partial U\). At \(x\in F\), let the half-disk of radius \(R>0\) with inward normal \(n\) be full in \(U\); equivalently every smaller such half-disk is in \(U\) if \(R\) is the maximal radius. For \(0<t<R/2\), put \(z=x+tn\). The closed disk with center \(z\) and radius \(t\), except the point \(x\), is entirely in the open \(n\)-half-plane at \(x\) and within distance \(2t<R\) of \(x\). Therefore it lies in \(U\), and \(x\) is the **unique** nearest point of \(F\) to \(z\). In particular the normal rods
\[
                         \{x+tn:0<t<R/2\}
\]
from distinct boundary centers never meet, regardless of the orientations of their supporting lines.

Use the countably many actual oriented line states involved in one comparison class. At the arclength level discard the countably many intersections of distinct underlying support lines, so such line-wise origins are distinct (even without this deletion, if a full half-disk and a through direction occur at one point of \(F\), a transverse through-line there is impossible). Opposite normals on the same supporting line give disjoint normal rods at a common center; with an inward full half-disk for the same core on both sides the center would actually be interior, also impossible. In a single oriented line the normal-coordinate map \((x,t)\mapsto x+tn\) is an isometry of an orthogonal coordinate strip. Maximal \(R\) as a function of the center and normal is Borel: the condition \(R\ge r>0\) is equivalent to inclusion of the closed half-disk of radius \(r\) in the regular closed core. All rod parameter regions are thus Borel, and the isometric coordinate images are measurable. Summing their areas gives
\[
                 \sum_{\text{oriented lines }\ell}
                    \int_{\ell\cap F}\tfrac12 R(x,n_\ell)\,d\mathcal H^1(x)
                         \ \le\ |U|,
\]
where \(R=0\) on a center for which the prescribed half-side is not full. This is a planar interior-area budget on one-sided openings, not an arclength bound on the frontier. Countably many different normals cause no loss in the bound.

## 2. Apply the D3 line marginal

The escaping ray layers are pairwise disjoint measured subsets of the tagged base–germ space, with counting by **actual oriented line state** times arclength as marginal. At each internal visit record its unique active full owner on the tracked side (on generic bad pair states exactly one owner fills that side). Summing the integral of \(R_k\) along these disjoint layers is at most the integral of the corresponding rod-radius function over the tagged line marginal, with a sum over the finitely many possible owners. A fixed seed comparison sign \(\varepsilon\) is preserved by actual orthogonal transport, so conversion from the law's line normal to the tracked normal is injective on oriented line states in that comparison class. The area bound in §1 therefore gives the displayed inequality. If both comparison classes are present, opposite law states can produce the same tracked rod in the two classes; sum their bounds separately.

## 3. Record guards, not cumulative small inradius losses

At an absent-to-full switch, the radius \(R\) of the outgoing full label is precisely
\[
                R=\min\{D,G\},
\]
where \(D\) is the incoming absent radius on the tracked half-space, and \(G\) is the smaller of the distances on that open half-space to the third closed core and to the exterior of the host interior. This is the exact set identity of the one-bank note, since
\[
  \mathbb R^2\setminus U_j
       =(\mathbb R^2\setminus\operatorname{int}P)\cup A_i\cup A_k .
\]
The current point is on the dividing line and is not counted as an obstacle on the open half-space. At a full-to-absent switch the outgoing absent radius is **at least** the incoming full radius. The intervening congruences preserve the chosen status and radius exactly. Thus if the pertinent guards \(G\) are all \(\ge\delta\) along a suffix, the positive full radius at its beginning cannot later fall below the smaller of that radius and \(\delta\). In particular a strict new record-low full radius, once the first positive full radius is attained, is exactly a guard value \(G\) at an absent-to-full switch; it need not arise from gradual erosion with no new guard bottleneck.

For an a.e. summable ray let \(m_N=\min_{1\le k\le N}R_k\) after its first internal layer. Then \(N m_N\to0\), since \(m_N\) times the number of layers in the last half of the block is bounded by the tail of the summable radius series. There are indefinitely many new records. Along a subsequence their guard values tend to zero. Take a common placement and pair of incident labels and a convergent subsequence of their centers. If the third-core half-guard is responsible, the limit belongs to the closed third core as well as the two closed actual ray owners, hence is a full triple contact. If the exterior guard is responsible, the limit is on the true rim. The guard estimate does not assert a metric rate to \(K\) itself, since distance to a third label along the approaching pair contact need not control distance to their intersection linearly.

The same min formula holds even at a triple contact or on the true rim. A full-to-absent switch needs no third-owner guard. An individual absent-to-full switch at a triple is still valid for the same tracked half-side whenever the third label has positive clearance in that open half-space and the exterior has positive clearance there (the triple vertex is on the excluded dividing line). If either guard is zero one cannot propagate the opening through that switch by this argument; bad-only status alone does not give such a guard. Thus the result applies to the genuine bivalent rays under the stated generic hypotheses, and also to any explicitly fenced triple crossings along which the positive radii survive.

This result strengthens the distinction between actual rays and R19 inaccessible positive-area limits. A positive-radius actual full owner has a density deficit and a genuine access, whereas the R19 area-sampled limit orbits may have neither access. The disjoint-rod argument proves the opening must vanish along almost every actual infinite ray in this regime, rather than assuming limits preserve a positive opening.
