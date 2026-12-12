# Curved versus polygonal dissections — independent research, Round 04

2026-12-12 JST. Three motion classes and residual rigidity. Same model as R1–R3: arbitrary closed Jordan disks, individual Euclidean isometries including reflections, exact closed covers and pairwise disjoint ambient interiors in both placements of equal-area simple polygon parents. No smoothness, finite length, null-boundary-area, or finite internal-orbit hypothesis is imposed on the problem. Paper proofs relative to the pinned results; no Lean certification or independent referee audit.

## 0. Results

**THREE-REFLECT.** For arbitrary k, suppose that at most three distinct actual motions are used and, after normalizing one motion to identity, the other two are genuine reflections (not glide reflections). Then a polygonal Jordan dissection of the same parents exists with at most k pieces. In particular this proves the three-motion equivalence for the global common-fixed-point regime with mixed orientation signs. In the irrational dihedral case, an infinite actual residual forces a complete separating centered circle, with the two reflecting motion classes on opposite sides, in both placements. The inner cluster can be merged and reassigned. For a minimum witness only one motion needs to change.

**THREE-REFLECT-3.** With precisely three pieces and three distinct motions satisfying the preceding hypothesis, the actual residual is finite; fixed-motion polygonalization follows. This includes all three-piece common-center witnesses with mixed orientation signs, whether the parents are congruent or not. Together with R3 DISK-3 and TWO-MOTION this excludes a new class of possible minimum-three counterexamples.

**THREE-TRANSLATE.** With at most three distinct actual motions having the same orthogonal linear part, fixed-motion polygonalization holds for arbitrary k. This is a direct application of R2 LINE-LHP, using the fact that at most two translation vectors generate the normalized group.

**SECTOR-EXCHANGE.** There are two explicitly specified noncongruent convex quadrilaterals with a three-piece Jordan witness, three distinct rotations about a common point (identity included), no round-disk piece, and an infinite residual on a PROPER circular arc. There is NO three-piece polygonal witness with that prescribed motion list, even allowing arbitrary new contact structures and piece areas. But the parents have a two-piece polygonal dissection, hence both unrestricted minima equal 2. This strengthens the old fixed-motion counterexamples in a direction relevant to the remaining three-motion regime; it also proves that three active classes need not force a complete separating circle.

**IET-REALIZATION.** Genuinely noncircular infinite residual synchronization IS realizable by an actual finite closed-Jordan-disk dissection between simple polygon parents, with translations alone. A classical minimal four-interval exchange with two distinct ergodic invariant probability measures yields a five-piece construction: one stationary subgraph piece and four translated caps. The source is a rectangle and the target a simple orthogonal staircase polygon. The common nonlinear seam is the graph of a strictly increasing singular function, with no straight or circular open subarc. Its actual residual contains infinitely many distinct seed iterates avoiding all forbidden straight carriers. At least one negative-Euler complement has nonzero GAP, infinite residual, and local holonomy closure containing all plane translations. No smoothness is needed for this negative result about residual rigidity. This is a geometric construction from an existing rigorous IET existence theorem, not a new IET construction or a numerical example. A polygonal replacement preserving the particular graph-strip architecture and prescribed translations is impossible. Unrestricted fixed-motion impossibility and the minimum count for these staircase parents are NOT proved.

The main unrestricted equality is still open, including arbitrary minimum-three and general regular four-piece thresholds. The direct-rotation common-center case is not settled by THREE-REFLECT; SECTOR-EXCHANGE shows why extending the complete-circle argument indiscriminately would be false. IET-REALIZATION closes the question of whether noncircular infinite residuals can exist at all, but not whether they can be essential in a minimum dissection.

## 1. Inputs and conventions

- [Equivalence R1](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/ROUND-01.md), Proposition 2.1: actual nonlinear residual closure on each intrinsic owner circle is a finite union of compact arcs and isolated points, or the whole circle; its nonisolated material contains no locally straight open subarc. In a three-piece infinite-residual witness at least two bad triples occur across the placements.
- [R1 finite synchronization](https://github.com/tara-sooo/math/blob/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence/FINITE-SYNCHRONIZATION-AND-TWO-PIECES.md), §§2–4 and Theorems A–C: finite physical multi-sites, finite straight skeleton F, actual saturation R, exact fixed-motion polygonalization when R is finite, discrete relative groups sufficient.
- [Equivalence R2](https://github.com/tara-sooo/math/blob/76e3681eaa7de5bb3330940e4aca24fdf211a772/research/curved-polygonal-dissection-equivalence/ROUND-02.md), §§2–3: LINE-LHP, CIRCLE-LHP, classification of closed plane motion groups, two contacts for a round disk in a three-piece partition.
- [Equivalence R3](https://github.com/tara-sooo/math/blob/2da30c520d956e31d411f758fd6ab38996644b2c/research/curved-polygonal-dissection-equivalence/ROUND-03.md), §§2–6: signed circular trace balance, DISK-3, complete-circle cluster surgery, finite layers, TWO-MOTION, TWO-ACTIVE-CIRCLE and TANGENT-FINITE. We use the final corrected pin, including the restricted constant-tail lemma.
- [Theory R5](https://github.com/tara-sooo/math/blob/1a7f53792378c8e7d7e5e19cc852b230c1cb6570/research/regular-polygon-dissection-theory/ROUND-05.md): GAP, LHP, LOW-POLY, actual local slots and holonomy.
- [Theory R7](https://github.com/tara-sooo/math/blob/6497ddf7580cb8b6ac80e35da40ed2ebfa3470cc/research/regular-polygon-dissection-theory/ROUND-07.md), §§0–2 and the stated scope of ANG-FLOW/HEIGHT-LIFT: BLOCK-PACK and the angular/algebraic finiteization apply to recorded polygonal paths or complete-record profiles under their hypotheses. They do not bound the nonsmooth residual arc in §5 below.
- [Theory R3 §7.1, RAD](https://github.com/tara-sooo/math/blob/6497ddf7580cb8b6ac80e35da40ed2ebfa3470cc/research/regular-polygon-dissection-theory/ROUND-03.md): the previously proved radial moment obstruction excludes a global common fixed point of all relative motions for ANY distinct equal-area regular polygon pair and any k. This result was checked to avoid claiming the compact-global results below as a new unconditional regular-pair equivalence. Local compact holonomies are not excluded by RAD.

The pinned paper results are premises, not a comprehensive re-audit. The initial branch head is 2da30c520d956e31d411f758fd6ab38996644b2c. External IET inputs are listed in §5.1 with exactly their required properties.

Use source pieces A_i and motions f_i. Normalize the whole target by f_1^{-1} when convenient; the normalization is undone at the end. A motion class groups owners with equal actual normalized motions. All point graphs are of actual contacts in either placement and intrinsic owner tags. F and R have the definitions of R1; no extra edges from an unrestricted group orbit are allowed. For a centered circle C(c,rho), R3's signed trace sigma_i is +1 or -1 on an open circular boundary germ according as the piece interior is locally toward or away from the disk, and zero elsewhere. Let a_g be the sum of the owner traces in class g. At an ordinary cross-class seam exactly two classes have nonzero traces, with opposite signs. At an ordinary same-class seam all aggregate traces cancel. Balance is valid circle by circle, almost everywhere in angular measure, even if arbitrary other boundary portions have positive planar area.

## 2. THREE-REFLECT: the irrational dihedral regime

### 2.1 Individual reflection invariance from three-class balance

**Lemma 2.1.** Suppose the normalized motions belong to {1,s,t}, where s,t are reflections in distinct intersecting lines through c and their product is an irrational rotation about c. Empty motion classes are allowed. For every centered positive-radius circle, each aggregate class trace is invariant under its own normalized motion.

Proof. Let a,b,d be the traces for classes 1,s,t on the chosen circle. For an isometry u fixing c write u_*b(x)=b(u^{-1}x), with the same radial-side sign for reversing isometries. R3 BALANCE in the two placements gives, almost everywhere,

    a+b+d=0,
    a+s_*b+t_*d=0.

Set z=(s_*-1)b=-(t_*-1)d. Since s and t are involutions,

    s_*z=-z,  t_*z=-z,  (st)_*z=z.

A bounded measurable angular function invariant almost everywhere under an irrational rotation is constant almost everywhere. One proof takes its L^2 Fourier coefficients: at every nonzero integer frequency the rotation multiplier differs from 1, so that coefficient vanishes; completeness of the trigonometric system leaves only the constant coefficient. Here z is bounded and measurable since it is a finite sum of traces. Antisymmetry under s forces the constant to be zero. Thus s_*b=b, t_*d=d; class 1 is automatic. QED.

This is stronger than just total trace conservation. In general three direct rotations the analogous difference need not vanish, because the two operators need not be involutions.

**Ordinary-site consequence.** On a centered circle, at every coordinate x ordinary in both physical placements, if a cross-class circular seam occurs in either placement it occurs between the SAME two classes, with the same radial-side signs, in the other placement.

Indeed take a small open geometric circle arc where the first placement has that ordinary seam and its two signs are constant. By Lemma 2.1 each class's target trace agrees with its source trace almost everywhere. The closed union of the boundaries of each of the two classes therefore contains that arc in the other placement, by density of the full-measure subset. At x, ordinary topology gives exactly one owner from each class; shrinking to exclude all other owners, both boundaries contain the whole local arc. They have a circular germ and opposite radial-side signs. Their signs agree with the traces on the full-measure subset, hence with the first placement. The symmetric argument starts in either placement. No a.e. identity is silently evaluated at an exceptional junction.

### 2.2 Infinite legal paths must give a complete separating circle

**Lemma 2.2.** Under Lemma 2.1's hypotheses, infinite actual residual R forces a whole centered circle C(c,rho), rho>0, which is a seam between the two reflecting classes s and t at all its ordinary sites in both placements. One fixed reflecting class occupies its inner side, and the other its outer side, in both placements. All piece interiors avoid the circle.

Proof. All normalized motions fix c, so every actual point transport preserves the radius. The finitely many seeds give finitely many possible radii. By R1's finite-gap closure theorem, on each intrinsic owner circle the residual closure has finitely many material arcs and isolated points, or is the whole intrinsic circle. Every nondegenerate material arc lies on one of the finitely many positive-radius geometric circles: the circles and the center are finitely many disjoint compact sets, and the arc is connected. Its intrinsic interior has a genuine circular germ. This is precisely the finite-exception reasoning of R3 Lemma 5.1.

Remove finitely many exceptional physical coordinates, at BOTH levels, from the residual graph in the following sense. Represent each tagged intrinsic residual point x on owner i by its vertical edge joining the physical vertices (S,x) and (T,g_i x), where g_i is its normalized motion. Equal physical sites at one level are one vertex. Contact paths correspond to walking through these edges (an edge reversal without changing owner is inessential). Put into the exceptional coordinate list the physical coordinates in both placements of all residual seeds, all marks (including the finite parent vertices and true multi-sites whether residual or not), and all intrinsic material endpoints/isolated residual points at both levels. Add c and the fixed points of s and t on each of the finitely many residual circles. Delete every vertex of this graph at either level having a listed coordinate, with its incident edges. There are only finitely many such edges, since the number of owners is finite and each owner isometry is injective. These deletions ensure that all remaining edges and sites involved in residual walks have ordinary circular germs and that the coordinate comparison from §2.1 is valid at both levels. The reflection fixed-point exclusions are only to avoid a coordinate loop for s or t.

If R is infinite then the remaining graph has an infinite connected component. To verify this, the full point graph is locally finite (at most k owner edges per site) and every reached edge lies in a component meeting a seed edge. Removing finitely many vertices/edges which include all seeds leaves at most finitely many reached components, each with an edge to the deleted finite part. If all were finite, R would be finite. Each remaining vertex has degree at most two, since all are ordinary; an infinite component contains an infinite simple ray. Follow one such ray, alternating physical levels along owner edges. It has one fixed positive radius.

No ordinary site on this ray can be a same-class seam: if two owners there have the same actual motion, their two vertical edges join the same two physical vertices. At the opposite site both edges meet and the site is ordinary, so the component of these two edges is a finite double-edge cycle, or is truncated by a deletion. It cannot be part of an infinite simple ray. Thus the ray uses only cross-class seams. At any of its coordinates x, the unordered pair of available classes is the same in both placements by the ordinary-site consequence of §2.1, and each of its two members corresponds to exactly one owner at each physical level.

An edge of class 1 changes only the physical level, not x. An edge of class s changes x to sx, irrespective of the direction in which it is traversed, because s^{-1}=s; likewise t. There can be at most ONE class-1 edge on an infinite simple ray. To see this, suppose two consecutive such edges occur. In between there is a nonempty path of reflecting edges; at every intermediate coordinate away from the ends the two reflecting classes are the available pair, so the reflecting letters alternate. At the second class-1 edge the ray goes to the opposite level at the same coordinate. Its only possible continuation is the same reflecting class as the preceding incoming edge, now applied from the opposite level. That reflection takes it back to the preceding coordinate. The ordinary-site consequence guarantees the same pair of classes there as on the incoming path, so the ray is forced to retrace the entire intermediate coordinate path in reverse, on the opposite physical levels. The deletions were made symmetrically in the two levels, so they cannot interrupt this retracing; the ordinary circular contacts off F are legal and their owner occurrences are reached by saturation. At the first class-1 coordinate the retracing returns to the physical vertex from which that edge was originally entered. This repeats a vertex of the simple ray, contradiction. (Two consecutive identity edges without an intervening reflection would repeat a vertex immediately.)

Consequently an infinite tail uses only s,t, alternating because the ray cannot backtrack and there is only one incident owner of each available class. Its coordinates are generated along the even subsequence by powers of st or ts. They are distinct and dense on the whole positive-radius circle. At every such coordinate the two classes s,t have opposite nonzero signs. The sign for s remains constant along the tail: an s step preserves its sign by s_*b=b on the actual local circular germ; a t step preserves the t sign, hence the opposite s sign at both ends. The pointwise use is justified by comparing the open circular germs as in §2.1. The target has the same signs as the source at the visited coordinates.

The closed union of boundary intersections between the two reflecting classes in each placement contains this dense subset and hence the whole circle. Away from the finitely many multi-sites it follows by ordinary local topology that the two owners share a circular germ, and their signs must be those along the dense tail. At a multi-site no piece interior can contain a point on another piece boundary (R1 finite topology). Hence no piece interior meets the circle anywhere. The full circle is a separating seam with the asserted constant side classes in both placements. QED.

Notice the distinction from an unrestricted dihedral group orbit: the proof first extracts an actual legal simple ray, then proves which letters it can use, and only then invokes density of the irrational rotation. Three classes may be active on other radii; no two-active-circle hypothesis is imposed.

### 2.3 Polygonalization and minimum rigidity

**Theorem 2.3 (THREE-REFLECT).** Suppose a finite witness with k owners uses at most three distinct motions. If after target normalization they belong to {1,s,t} with s,t genuine reflections, then d_poly(S,T)<=k. If the witness is minimum, d_J=d_poly, and at most one owner motion need be changed before fixed-motion finite synchronization.

Proof. If the axes coincide or there are fewer than three classes, the discrete or R3 two-motion criteria suffice (the proof below also allows an empty class in the irrational case). For two parallel distinct reflection axes the product is a nonzero translation, and the group consists of its powers and their products with one reflection, a discrete group. For intersecting axes with a rational multiple of pi between them the group is finite dihedral. These cases are covered by R1 Theorem C without changing any motion. The remaining case is exactly Lemma 2.1.

If R is finite, use R1 Theorem B. Otherwise Lemma 2.2 supplies a complete separating centered circle with constant opposite side classes s,t in both placements. Consider all such circles for this witness; there are finitely many, because each finite increasing list of separating radii forces different owner interiors in its successive open annular regions and innermost disk (R3 Lemma 4.2). The parent contains the full disk bounded by each circle since it is a Jordan disk containing that circle. Choose the largest radius in this family. Apply R3 cluster surgery: replace all owners inside the circle by a single round disk and assign it the motion of the outer class. Both configurations remain exact covers, since all motions fix c, and owner interiors cannot cross the separating circle. The count weakly decreases. At the chosen radius no ordinary cross-motion circular seam remains; at smaller radii there are no seams. At greater radii no original ordinary seam or its motion classes have changed.

Recompute the straight skeleton and residual for the NEW witness. Its normalized motions still belong to {1,s,t}, even if a class has disappeared. If its residual is infinite, Lemma 2.2 yields a further complete separating circle of the same kind, necessarily at a greater radius. But that circle and its side classes were unchanged from the old witness, contrary to the maximal choice. Thus its residual is finite, and R1 Theorem B gives an exact polygonal witness preserving the new list of motions. Undo normalization.

If k was minimum, the inside cluster must have contained exactly one piece: otherwise the surgery already gives a smaller Jordan witness. Therefore it was itself the round disk and the surgery changes at most its one motion, without reducing the minimum count. The final polygonalization proves equality. QED.

**Corollary 2.4.** For any k, a witness with at most three motion classes, a global common fixed point of the relative group, and mixed orientation signs admits the same conclusion. For exactly three classes normalize the minority-orientation class to identity. The other two normalized motions are orientation reversing and fix the common point, hence genuine reflections. Two or fewer classes are covered by R3.

**Corollary 2.5 (THREE-REFLECT-3).** In a three-owner witness with three distinct motions satisfying Theorem 2.3, R is finite and all original motions and physical graphs can be preserved.

Proof. In the discrete cases this is immediate from R1. Otherwise if R is infinite there is a complete circle by Lemma 2.2. At least one owner lies inside. At least two owners lie outside: with only one outside, all nondegenerate exterior ownership intervals would belong to it, since the inner pieces lie in a round disk and its circle can meet polygon exterior segments only in finitely many points. Closedness puts the entire polygon exterior on that sole owner, which as a Jordan disk would equal the parent, leaving no other piece interior. So there is one inner owner and two outside owners. The inner owner is the full round disk; R2 Lemma 3.1 implies both outside owners contact it on nondegenerate circular arcs. By Lemma 2.2 the outside class is constant along the circle, forcing these two owners to have the same motion, contrary to the three distinct motions. R is finite and R1 Theorem B applies. QED.

Thus the three-piece compact-global mixed-orientation case is completely covered (using R3 for repeated motions). The proof does not apply when only a local complementary holonomy has a common center, or when two normalized reversing motions are glide reflections with nonzero glide.

### 2.4 THREE-TRANSLATE

**Proposition 2.6.** For arbitrary k, if at most three distinct actual motions occur and all have the same orthogonal linear part, the original motions can be preserved in a polygonalization.

Normalize one motion to identity; the others are translations by at most two vectors v,w. If these vectors span the plane they are linearly independent and their integer span is a discrete lattice. If they span at most a line, the group is either discrete or its closure is a one-direction translation group. The global version of LINE-LHP (R2 §2.2) gives finite R in the latter case. All cases give fixed-motion polygonalization by R1. QED.

This excludes the full-plane residual mechanism for translation-only THREE-MOTION, but not for more translations or for arbitrary noncommuting relative motions with finite linear-part group.

## 3. SECTOR-EXCHANGE: a genuine three-rotation obstruction with noncongruent parents

The following exact construction shows that the full-circle argument cannot simply be extended to three orientation-preserving motions. Moreover its prescribed-motion obstruction is not confined to congruent parents, unlike the R1 and R2 fixed-motion examples.

### 3.1 Geometry and covers

Let L=pi/2, a=(sqrt(2)-1)L, b=L-a. Thus a,b lie strictly between pi/6 and pi/3, and b/L is irrational. For angles theta write e(theta)=(cos theta,sin theta); let O=0, p=1, q=11/10. Put

    B0 = conv{O, p e(0), q e(a)},
    C0 = conv{O, q e(a), p e(L)},
    S  = B0 union C0,
    T  = Rot(b) B0 union Rot(-a) C0.

The source is the quadrilateral with consecutive vertices O, p e(0), q e(a), p e(L). The target has consecutive vertices O, q e(0), p e(b), q e(L). Both are strictly convex: the middle outer vertex lies strictly outside the chord between the two outer axis endpoints, within their open angular wedge. This chord is x+y=p in the source and x+y=q in the target. For the source q(cos a+sin a)>p, and for the target p(cos b+sin b)>q, since a,b lie between pi/6 and pi/3 and cos(theta)+sin(theta)>=(1+sqrt(3))/2>11/10 there. The other three turns are positive, directly from the positive coordinates of the middle vertex and the two positive axis lengths. The triangles meet along their common radial segment of equal length in each placement, so the formulas indeed give the closed quadrilaterals.

The two non-radial boundary edges of S are carried individually to the two non-radial edges of T by the two rotations. The radial boundary edges have lengths p,p in S and q,q in T, so

    perimeter(T)-perimeter(S)=2(q-p)>0.

Thus they are noncongruent. The two triangles already give an equal-area two-piece polygonal dissection, and consequently d_J=d_poly=2 (one piece would be congruence).

Choose rho=1/2 and let A be the closed sector 0<=theta<=L, 0<=r<=rho. Set B=B0 intersect {|x|>=rho}, C=C0 intersect {|x|>=rho}. Each is a nondegenerate closed Jordan disk: B and C each have one circular inner arc, two radial sides and one outer straight side, and A has two radial sides and one circular arc. The outer edges are strictly farther than rho from O: projection onto the unit bisector of the relevant angular interval is at least p cos(max(a,b)/2)>sqrt(3)/2. Thus the sector is fully inside S and T. These three pieces cover S with pairwise disjoint interiors. Use the motions

    g_A=1,  g_B=Rot(b),  g_C=Rot(-a).

The two outer angular intervals [0,a], [a,L] are reordered to [b,L], [0,b]. The rotated B,C cover exactly T outside the sector (with their shared boundaries retained), A is unchanged. Both configurations have the required exact covers and disjoint interiors. No owner is a round disk.

### 3.2 Infinite actual residual on a proper circle arc

The circular point x0=rho e(a) is a source three-owner site A,B,C. On owner A it has a circular germ and no straight one-sided germ, hence is a seed outside F. In the target the same coordinate on A is ordinary, since its internal circular switch is at angle b, not a. On the open circular arc define the angle exchange J(theta)=theta+b modulo L (using representatives in [0,L)). This is exactly the map obtained by a legal source switch from A to B or C followed by the corresponding congruence, a target contact with A, and the stationary return. Conversely at angles avoiding the two placement switches and sector endpoints the inverse itinerary is legal.

Starting at x0, follow the inverse itinerary, which is legal even at the initial source mark because it begins by switching in the OTHER placement. Its angles are

    theta_n = -(n+1)b mod L,  n>=0,

with theta_0=a. For n>=1 these never equal 0,a,b modulo L, by irrationality. Every intermediate moving-owner occurrence is strictly inside a circular arc and off F; at the initial A occurrence F is also avoided. Thus these are actual legal residual points on A, not merely group orbit points. Their set is infinite and dense in the entire sector arc (the ordinary irrational circle rotation on circumference L). The endpoints of the sector may be in F, but are allowed as closure points. No full centered circle is an internal separating seam: S is contained in the first quadrant and misses every other angular direction for positive radius. All three classes occur on circular seams at radius rho. This gives a real partial-circle infinite residual in precisely the three-active case left by R3.

### 3.3 Impossibility with the prescribed motions, even with different contact graphs

**Proposition 3.1.** There are no three nondegenerate polygonal Jordan pieces A',B',C' realizing these same S,T and the motion list (1,Rot(b),Rot(-a)).

Proof. Suppose otherwise. Both parents lie in the closed wedge 0<=theta<=L. Every point of B' other than O must have angle in [0,a]: its image rotates by b and must still lie in the wedge. There is no angular wraparound into the wedge, since L=pi/2 and 0<b<L. Similarly C' can only occupy [a,L]. This constraint is independent of contact graphs or individual piece areas.

Off the two sector rays and the split ray, the source parent has only one allowed nonstationary motion at any angular coordinate. The union of B0 and C0 provides the exact partition by those same rays. Hence, on any circle of radius r>0 and for almost every angle, the combined nonstationary ownership in the source is exactly the indicator of S minus the indicator of A'. (All polygon boundaries have finite intersection with a positive-radius geometric circle.) The corresponding nonstationary ownership in the target is its image under the angle exchange J, because the allowed two motions act exactly by J on their respective sectors. The baseline two-triangle dissection sends S to T by this same J, up to the finite sector endpoints on any circle. The target cover identity therefore implies

    1_A'(r,theta) = 1_A'(r,J^{-1}(theta))

for almost every theta in [0,L) on each r>0. This follows by subtracting the baseline cover identity; it is not a dynamical assumption about the original curved partition.

If the slice of A' on a radius r contains a nondegenerate open angular interval, its invariant indicator must be 1 almost everywhere on the whole interval modulo L by irrational-rotation ergodicity (or the dense translates of that interval). Closedness of A' then gives the entire closed wedge arc of radius r. Let Rmax=max{|x|:x in A'}>0. Since A' is a nondegenerate regular closed disk, choose interior points with radii approaching Rmax, each of which gives an open angular interval on its circle. Their full closed arcs lie in A'. Passing to the limit yields the full nondegenerate radius-Rmax wedge arc in A'. Every point of this arc is on the boundary by maximality of the radius. A finite union of line segments cannot contain a nondegenerate circular arc, contradiction. QED.

Thus even for three pairwise distinct rotations with common center, convex noncongruent parents and no round-disk piece, fixed-motion polygonalization fails. There IS a smaller polygonal dissection, namely B0,C0, obtained by reallocating the inner sector to the two moving owners instead of retaining the stationary owner. This is not an unrestricted minimum counterexample. It is an exact example of the need to permit changes of motion or elimination of a class when targeting the minimum.

## 4. What recurrence can and cannot force

R3 TANGENT-FINITE shows that in the finite-linear-part regime the nonisolated residual material cannot contain a regular C^1 open subarc. That theorem does not show that an arbitrary Jordan arc has such a subarc. In fact the next section realizes a continuous strictly increasing singular graph by actual legal finite partial translations.

The essential difference from the single irrational circle rotation is that a minimal interval exchange may carry multiple distinct invariant probability measures. Two such measures give two independent coordinates of the same topological interval, and each branch acts by a genuine plane translation in these coordinates. There is no need for arbitrary unrestricted group words to act on the graph. This gives an explicit mechanism for the full-plane translation regime, and explains why a proof based solely on finite seam count, Jordan injectivity, or recurrent isometric local germs cannot generally imply that residual material is circular or straight.

## 5. IET-REALIZATION: a noncircular infinite residual in an actual five-piece dissection

### 5.1 External mathematical input (exact scope and verification)

We invoke the established existence of a minimal, orientation-preserving interval exchange of four intervals with two distinct ergodic invariant Borel probability measures. This is Keane's classical non-unique-ergodicity example, not an unproved dynamical premise:

- Michael Keane, *Non-ergodic interval exchange transformations*, Israel Journal of Mathematics 26 (1977), 188–196, [DOI 10.1007/BF03007668](https://doi.org/10.1007/BF03007668), [publisher record](https://link.springer.com/article/10.1007/BF03007668), abstract inspected 2026-12-12. The abstract explicitly asserts four-interval examples with a strong irrationality condition and exactly two ergodic invariant probabilities. The full original paper is subscription restricted in the available retrieval; we do not claim to have independently rederived its induction parameters.
- Michael D. Boshernitzan, *Rank two interval exchange transformations*, Ergodic Theory and Dynamical Systems 8 (1988), 379–394, [DOI 10.1017/S0143385700004521](https://doi.org/10.1017/S0143385700004521), §3, printed p.384, directly inspected (including page image) 2026-12-12. This explicitly identifies Keane's example as the minimal four-interval counterexample to unique ergodicity, and records unique ergodicity of minimal two- and three-interval exchanges. We need the minimal four-interval existence, not a specific irrationality convention or numerical length data.

Classical elementary facts used below: an ergodic invariant probability measure for a bijective measurable map with infinite orbits is nonatomic; two distinct ergodic invariant probabilities are mutually singular. For the latter one can take a bounded measurable function with different integrals and apply the pointwise ergodic theorem to obtain disjoint full-measure sets of limiting time averages. Minimality implies full support, since for every nonempty open interval U, the union of its preimages under forward iterates is the full parameter interval, and invariance would make that union null if U were null. These facts apply to the right-continuous half-open interval exchange, which is a measurable bijection on [0,1). We do not require its Lebesgue measure to be ergodic, or any no-connection condition.

### 5.2 From two invariant measures to exact partial translations

Fix ANY such minimal four-interval exchange J:[0,1)->[0,1) with distinct ergodic invariant probabilities mu,nu. Let its half-open source intervals be I_j=[t_{j-1},t_j), 0=t_0<t_1<...<t_4=1, j=1,...,4. On I_j, J is translation by a scalar alpha_j; their image intervals J(I_j) form a permuted partition of [0,1). Define continuous functions on the closed parameter interval:

    x(t) = mu([0,t]),    y(t) = 1+nu([0,t]).

Nonatomicity and full support show that x and y are strictly increasing homeomorphisms onto [0,1] and [1,2], respectively. Define the compact Jordan arc

    gamma(t)=(x(t),y(t)),  0<=t<=1,
    Gamma=gamma([0,1]),
    Y(u)=y(x^{-1}(u)).

For t,t' in the same half-open I_j, invariance of each measure and the fact that J maps their intervening parameter interval to the translated interval imply

    x(Jt')-x(Jt)=x(t')-x(t),
    y(Jt')-y(Jt)=y(t')-y(t).

Thus there are fixed vectors v_j=(d_j,e_j) such that

    gamma(Jt)=gamma(t)+v_j  on I_j.                  (IET-TRANSPORT)

In particular the source arc over the closed x-interval [x(t_{j-1}),x(t_j)] is carried by the translation v_j onto the closed graph arc over the corresponding target interval (using the left limit at a half-open upper endpoint). These equalities extend to the closed arcs by continuity separately on each branch. No global continuity of J at a cut is assumed. The x-projection of the translated source interval is exactly the x-image of J(I_j), with its endpoints included. These projected intervals partition [0,1] with disjoint open interiors.

**Noncircularity lemma.** Gamma contains no nondegenerate straight or circular subarc, and Y is a strictly increasing singular distribution function up to its additive constant 1.

Proof. The pushforward x_*mu is Lebesgue probability measure on [0,1], by the cumulative distribution formula. Since x is a homeomorphism and mu,nu are mutually singular, the pushforward x_*nu is singular relative to Lebesgue measure and has full support. Its cumulative distribution is Y-1. If a nondegenerate straight or circular arc lay in Gamma, strict increase in both coordinates and the graph property would give a smaller nonempty open x-interval on which Y is a Lipschitz function (for a circular arc avoid its vertical tangent). On that interval the distribution measure x_*nu would be absolutely continuous: a Lipschitz increasing distribution function defines an absolutely continuous measure there. Being singular it would then give zero mass to that interval, contrary to full support. QED.

In fact the graph is rectifiable, despite the absence of any regular C^1 open subarc. For every ordered finite list of parameters the sum of chord lengths is bounded by the sum of the positive x and y increments, at most 2. Thus the full-plane residual phenomenon does not require infinite perimeter or positive-area boundaries.

### 5.3 The five actual Jordan pieces

Set H=4. Let the source parent be S=[0,1] x [0,H]. Define the five closed pieces

    A = {(u,w): 0<=u<=1, 0<=w<=Y(u)},
    B_j = {(u,w): x(t_{j-1})<=u<=x(t_j), Y(u)<=w<=H},
            j=1,...,4.

The graph Gamma is continuous, strictly between the bottom and top lines. Each piece is a nondegenerate Jordan disk: its boundary is a simple closed concatenation of the appropriate graph arc, two vertical segments, and a horizontal segment. Strictly positive interval widths and positive vertical heights ensure each interior is nonempty. These pieces exactly cover the source rectangle with disjoint ambient interiors, including the vertical seam endpoints.

Use identity on A and translation v_j on B_j. By IET-TRANSPORT the translated B_j is precisely the cap over its translated x-interval, between the SAME graph Y and the horizontal top height H+e_j. This is an equality of closed sets: at each x in the interval translation carries the original bottom ordinate to the target graph ordinate, and shifts the vertical segment to that new bottom and top. Since |e_j|<=1, all these top heights are at least 3>max(Y). The target intervals have disjoint open interiors and cover [0,1], so the new pieces cover with disjoint ambient interiors the simple orthogonal polygon

    T = union_j ([x(t_{j-1})+d_j,x(t_j)+d_j] x [0,H+e_j]).

It is a closed simple staircase polygon: its bottom is the segment from (0,0) to (1,0); the top follows a finite horizontal step profile with vertical joins at the distinct interval endpoints; the two side segments close this path. All heights are positive, so no self-intersection or pinch occurs. If adjacent heights agree their collinear segments are simply merged. The formula includes the vertical portions of the higher columns at step sites. A plus the caps covers all these portions as well. This verifies exact closed coverage, not merely almost-everywhere agreement of indicators.

The parents have equal area. For instance invariance of mu gives

    sum_j mu(I_j)e_j = integral (y(Jt)-y(t)) dmu(t)=0,

so the staircase area is sum_j mu(I_j)(H+e_j)=H. Equivalently all five boundaries are null in planar area in this particular example by the graph property and finite straight sides, so ordinary area additivity is valid here. This is not imposed on general witnesses. The heights cannot all agree: if all e_j were equal, the above identity makes them zero, whence y(Jt)=y(t) for all t and injectivity of y forces J to be the identity, contradicting minimality. Thus T is not a rectangle (its top has a nonzero internal step), so S,T are noncongruent.

This is an exact geometric construction parameterized by a rigorously existing classical interval exchange and its two measures. No decimal approximation to either measure or the graph is needed, and no extra implicit pieces are used.

### 5.4 A seed with infinitely many genuinely legal residual iterates

It is important to start at an actual seed and to avoid the selected straight skeleton F at all steps. Define the finite source left-endpoint set D={t_0,t_1,t_2,t_3} in the half-open parameter interval and the target left-endpoint set D'=J(D). Both contain 0 (the image intervals partition [0,1)), and the closed parameter endpoint 1 is separate.

Choose any point of D. Its bi-infinite J-orbit is injective since minimality precludes periodic points. That orbit meets the finite set D at finitely many integer indices. Let t_* be its EARLIEST such encounter, in the order of integer iterates. Then

    t_* in D,  t_* not in D',
    t_* != 0,
    J^{-n}t_* not in D union D' for every n>=1.

Indeed membership in D' is equivalent to the immediate predecessor belonging to D. The earliest encounter has no such predecessor, and 0 is in D'. No point on the half-open orbit is 1. This argument does not require Keane's stronger no-connection condition.

The point gamma(t_*) on stationary owner A is an actual source three-owner site at the endpoint between consecutive B_j caps. Since t_* is an interior source cut, it is strictly inside the nonlinear graph arc on A; by the noncircularity lemma there is no straight one-sided germ, so this marked owner occurrence lies outside F. It is ordinary in the target, because t_* is not a target cut. Switch in the target from A to the translated cap covering the corresponding open x-interval; apply that cap's inverse congruence to reach gamma(J^{-1}t_*) on its source graph arc, and switch there to A. This is a legal sequence of owner contacts, with all occurrences off F: the nonstationary point is strictly inside its graph interval, not at a vertical cap side or a selected straight carrier. Repeat the inverse itinerary. The preceding cut-avoidance identities prove every step is ordinary in the used placement and outside F. Therefore R on owner A contains every distinct point gamma(J^{-n}t_*), n>=0. In particular R is infinite.

All source owner boundaries are composed only of finitely many straight segments and portions of Gamma (and their translations in the target). The graph portions have no circular subarc by §5.2. Thus the infinite nonisolated residual material, guaranteed by R1 finite-gap closure, is genuinely noncircular. In fact all material arcs are subarcs of Gamma in intrinsic coordinates, since straight open arcs contain no residual closure material. This example has trivial linear-part group. By the R2 extended LHP/CIRCLE-LHP classification, at least one complement with infinite local residual has closure of its holonomy containing the entire translation plane. It also has nonzero GAP by the R5 local coverage lemma, and negative Euler characteristic: the R5 proof of LOW-POLY gives finite local residual for each nonnegative-Euler complement (zero-gap disks and nonidentity-rotation annuli, finite holonomy in the other annuli and Möbius bands). This is a local conclusion about a complement supporting actual infinite residual, not just density of the global translation group.

### 5.5 What cannot be polygonalized in this example, and what remains open

**Proposition 5.1 (strip-graph rigidity).** In the geometry of §5.3, there is no continuous piecewise-linear graph Y' on [0,1] which can replace the common stationary graph and retain the four source strip intervals, their translated target intervals and the prescribed vectors v_j, with exact whole-arc matching of the graph contacts in both placements.

Proof. Conjugate J by x to J_x=x J x^{-1} on [0,1). It is an ordinary interval exchange by translations d_j on the intervals with endpoints x(t_j), and is ergodic for Lebesgue probability since mu is ergodic and x_*mu is Lebesgue. Whole-arc matching would give

    Y'(J_x u)=Y'(u)+e_j

on the open jth strip. At almost every u, differentiating on the finite piecewise-linear branches gives Y'_der(J_x u)=Y'_der(u); the finitely many breakpoints and their immediate preimages are null. The derivative is bounded measurable and invariant, so ergodicity makes it one constant m almost everywhere. A continuous piecewise-linear function with constant derivative almost everywhere is affine. The contact identities would imply e_j=m d_j for all j. But for the actual original graph (IET-TRANSPORT) then says the continuous parameter function y(t)-m x(t) is J-invariant at every t in the half-open intervals. Minimality forces that continuous function to be constant (evaluate on a dense orbit and use continuity), so Gamma is a straight segment, contrary to §5.2. QED.

This proves failure of a natural constrained replacement even when the graph's actual ordinates and endpoint heights are not prescribed. It does NOT exclude all other same-motion polygonal partitions; they may have different strip domains or may not be graphs at all. It does not prove a strict inequality of unrestricted minima for S,T, or establish that five is a minimum. The count of five comes from the explicit construction. Thus IET-REALIZATION settles realizability of noncircular infinite actual residuals, not their necessity for optimal counts.

**A smooth-free positive restriction in the same architecture.** If a continuous strictly increasing graph supports such a minimal pure-translation interval exchange of its horizontal coordinate and the interval exchange is uniquely ergodic, the graph must be affine. Indeed the normalized Stieltjes measure of its ordinate function is invariant: on a branch the increments are equal on all subintervals under the translation, hence the translated restriction measure agrees on all Borel sets by the interval-measure uniqueness theorem; non-atomicity handles the finite cut endpoints. Summing over the branches gives invariance. Unique ergodicity forces it to be Lebesgue (after scaling the total horizontal length to 1). Therefore the ordinate function is affine. No derivatives or local C^1 arcs are used. In particular the minimal nonstraight monotone-graph mechanism needs at least four exchange intervals, by the classical two-/three-interval unique-ergodicity fact in Boshernitzan §3 cited in §5.1. This is a threshold for this specific monotone-graph mechanism, not a lower bound on the number of owners in an arbitrary noncircular infinite residual.

## 6. Consequences, remaining cases and research limits

The current implications for d_J,d_poly are:

- d_J<=2 implies equality (R1).
- A three-piece minimum witness containing a round disk gives equality (R3 DISK-3).
- A minimum witness of any count with at most two motions gives equality (R3 TWO-MOTION).
- A minimum witness with at most three motions and two genuine reflections after normalization gives equality (Theorem 2.3). In particular all three-motion common-center mixed-orientation witnesses are handled. With three distinct owners at count three this is even a fixed-motion theorem (Corollary 2.5).
- A minimum witness with at most three motions and one common orthogonal linear part gives equality (Proposition 2.6).
- A minimum three-piece witness for a strict inequality must have three distinct motions, no round disk, and cannot belong to either new subclass. If it has a global common center, all three motions must have the same orientation sign and some centered radius must have three active classes by R3. Global common-center fixed-motion failure in that last subclass is now a real noncongruent convex example, but not a minimum-three example.
- A full-plane noncircular residual cannot be dismissed as an artifact of unrestricted group-orbit estimates. It is an actual phenomenon even with translations, finite perimeter, and a finite simple physical boundary graph. Its occurrence in the five-piece construction does not say it is indispensable in a minimum witness.

For the two-reflection proof, locality of holonomy matters: all normalized motions fix the SAME point in the irrational dihedral case, and the trace comparison is at the same physical coordinate in both placements. If only an individual negative-Euler complement has compact holonomy, the center can be transported to different centers in its slots, and no common invariant physical disk for the cluster surgery has been proved. We do not apply the global theorem to that case.

For distinct regular polygons, Theory R3 RAD already excludes global common-fixed-point witnesses at any count. Thus the new compact-global mixed-sign equivalence does not by itself add an unconditional regular-pair result. The known four-piece existence equivalences for (3,9) and (6,8) from the pinned earlier theory remain valid. General regular four-piece threshold equivalence is still open; no new entire pair is claimed. Theory R7's BLOCK-PACK/HEIGHT-LIFT do not extend as stated to the unrecorded singular graph in §5.

Concrete next mathematical questions:

1. In three-owner direct-rotation compact-global witnesses, analyze the signed circle trace balance with three nonzero classes and use the physical branch budget of four per placement. SECTOR-EXCHANGE identifies an actual irrational two-interval angular return on a PROPER arc; a proof must either find a minimum-specific reason such a structure can be removed or handle it by a new partition construction. It cannot assume full-circle separation.
2. For merely local compact holonomy, seek a signed trace ledger in transported slot frames, with actual lifts retained, and determine when that supplies a physical closed interface enclosing a congruent removable cluster. An abstract center orbit alone is insufficient.
3. For full-plane holonomy, use the finite legal contact system as a dynamical system, and distinguish invariant-measure mechanisms (as in §5) from genuine geometric forcing in minimum witnesses. The example suggests testing whether a stationary support graph can be eliminated by reallocating its interior into other owners, or whether exterior features can force its retention against ALL polygonal alternatives. No such general theorem or unrestricted strict counterexample is supplied.
4. Complete the general three-piece minimum problem, including noncompact groups and mixed signs with glide reflections. The three-translation theorem does not cover all finite-linear-part groups generated by three general isometries.

All new constructions satisfy exact closed covers and Jordan topology. The proofs distinguish original polygonality, fixed-motion replacement (with or without specific physical architecture), and minimum-value equivalence. No regularity assumption on arbitrary Jordan witnesses was introduced; the rectifiability of the new counterexample is a property of that construction. No external priority claim, Lean run, independent review, or exhaustive search for strict minimum counterexamples is made. Only ROUND-04.md is added on the existing equivalence branch; other research branches and Context remain read-only.
