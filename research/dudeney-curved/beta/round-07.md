# β round 07 — arbitrary-scale crystallographic torus separation and exact masked dual tests

2026-12-04 JST. Continue existing beta branch under the pinned [round-07-synthesis.md](https://github.com/tara-sooo/math/blob/7a2b9f8a9571174389151935ed5e272ae67f7795/research/dudeney-curved/round-07-synthesis.md), §8. Ordinary exact mathematical proofs, not Lean-checked.

## 0. Main results

**BETA27.** Independent cross-audit of N6a at mixed order 3, the former β target. Reconstructed the direction bridge and δ29–30 free-normal deformation, including independence of the homogeneous core variables, closure, and the rational scalar-length approximation. No gap found in this application given L6 and the finite material premises. The prior order-3 integer-module and torus counterfamilies do not contradict N6: they were not actual dissections. Archive the order-3 search.

**BETA28 (main new theorem).** For mixed rotation order 4 OR 6, let H be its finite linear dihedral group and let Λ be ANY H-invariant full planar lattice, of arbitrary real scale (not restricted to rational or algebraic scales). On C/Λ the H-averaged periodized indicator functions of a side-2 equilateral triangle and equal-area square are NEVER equal, for EVERY choice of both polygon orientations and translations. In particular this covers unaligned order 6, not just the aligned class already excluded by N6b, and covers shared T/S direction orbits, half-turn and quarter-turn aligners. Proof uses distributional exterior edge measures and a field of totally real numbers; the generic shared-direction case requires the unmatched triangle orbit, not an unjustified square endpoint factorization.

**BETA29 (uniform affine exclusion).** BETA28 and the smoothing argument yield a strictly positive displacement gap for the nonnegative planar fractional equations at every fixed lattice scale. The gap is uniform over BOTH polygon orientations and positions, and over any compact interval of positive scales. Every fixed crystallographic rational-direction line in the affine offset plane therefore has an open tube of uniform positive width that is entirely excluded, including dense translation groups within the tube. The width is independent of all placements and all affine offsets in a possible solution. In particular both glide and perpendicular offset components must be bounded away from zero. The direct fractional proof also excludes every discrete mixed order-4/6 group, without external polygonal impossibility. The constants have a proved finite exact semialgebraic optimization description; no quantifier elimination or global numerical search was run. No uniform width over all rational directions is claimed.

**BETA30.** An exact masked dual characterization of a further torus relaxation: for fixed lattice and actual affine motions, include forced corner regions, unique admissibility masks, and a permitted mass interval for the reversing piece. Necessary AND sufficient for a density meeting the *averaged torus equation* and these masks is an explicit family of scalar integral inequalities. There is a countable, exact piecewise-affine test family; failure of this relaxation has a finite strict certificate, computable by polygon clipping for algebraic data. This is not equivalence with the full planar fractional equations.

**BETA31.** Cross-check N7 using A22/M6. In fact arbitrary finite-degree polynomial state potentials, not just quadratics, obey the same obstruction on every genuinely noncircular actual recurrent ray. All finite-degree augmented moment matrices of the invariant branch measures are strictly positive definite. We give an exact moment hierarchy with polynomial facet localizations and a finite semialgebraic certificate criterion. For finite H every actual recurrent ray is noncircular, so this is an extension of BETA26 for the remaining even finite orders. No assertion of completeness for actual Jordan curves.

BETA28–30 apply directly to nonnegative measurable fractional partitions, independently of J3, external polygonal impossibility, and boundary regularity. BETA27 uses prior finite material results; BETA31 uses A14/A22/M6 (and A15 for finite H) and J3 when used to infer impossibility of a T/S solution. No full order-4 or unaligned order-6 dense-plane exclusion, and no genuine three-piece construction. All progress here is by exact proofs/reductions, not a finite sampling of affine parameters.

## 1. Model and scope

Let h=√3, a=3^(1/4), T a closed equilateral triangle of side 2, S a closed square of side a. Three closed Jordan disks exactly cover both shapes under actual isometries h_i and have disjoint interiors in each placement. By I1 the half boundary weights give

    f_i≥0, Σ_i f_i=1_T, Σ_i U_(h_i)f_i=1_S a.e.,
    U_g f(x)=f(g^-1 x).                                (97)

We also consider any measurable nonnegative solution of (97), the fractional relaxation. Necessarily 0≤f_i≤1_T a.e., with supports in T∩h_i^-1 S a.e. All integrals use ordinary unnormalized Lebesgue area unless explicitly stated.

Normalize h1=id, h2=A a rotation, h3=B reversing. Center A at zero and use actual orthonormal axes of the linear reflection part of B, so in complex coordinates

    A(z)=ζ z, B(z)=conj(z)+b, b=u+iv.

The rotation ζ is primitive of order m=4 or m=6 for BETA28–30; we do NOT require that a triangle side be parallel to these axes. Both polygons can have any orientation and centroid. H={<ζ>,<ζ>C} with C(z)=conj(z), |H|=N_H=2m. G=<A,B>, V actual pure translation subgroup, N=closure(V). Λ below is an H-invariant lattice; it need not be the actual V nor a subgroup of V. No summation over a dense translation group.

BETA15 forced support: D_i=T∩h_i^-1 S cover T exactly whenever (97) is feasible, by compactness and positive area of every relative open neighborhood of T. Their diameters at most D_S=√(2h)<2 imply each triangle vertex belongs to exactly one distinct D_i. For its owner i the relative radius-d0 region T∩B(v_i,d0), d0=2-D_S, is forced, and the closed homothetic W_i=v_i+(d0/2)(T-v_i) is a forced triangle. Their target interiors disjoint. We use these conditions for parameter bounds and masks, without assuming an unknown cut shape.

## BETA27. Independent audit of N6a at order 3

Re-read actual δ6 §§2–3.1, γ5 §§3–6 and own R5/R6 at their pins (ledger §8). The following checks concern the previously investigated mixed order-3 class.

(1) In the physical side-2 coordinates, choose a mirror axis horizontal. J6 odd-order side condition makes a T side parallel to this axis: the only linear normal reversal possible without a half-turn is a reflection, and the axes of the order-3 reflections differ by multiples of π/3. K0=Q(ω) is the small complex rotation field. G18/G19 and BETA18 apply. In particular both S unoriented side directions are unmatched with T under H, and no reversing H element takes one S direction to either. This is stronger than the earlier exact V norm/determinant anchors. Indeed T directions have rational angles in these axes; every reversing S-aligner would give t²=±ω^k or ±iω^k for a unit S tangent t, hence a rational angle. BETA18's normalized slope has a nonreal pair of embeddings, so none is possible. G18 independently derives the same aligner exclusions by the small rational span. The R6 integer anchor 1∈V, quartic fields and BETA25 formal-invariant counterfamily were only conditional tests and did not establish actual solutions.

(2) Direction bridge: put J=quarter-turn, Hhat=<H,J>. Since A_lin J=det(A_lin) J A_lin for every orthogonal A_lin, Hhat={J^k L:k=0,1,2,3,L∈H}. Thus an Hhat match from T normal to S normal implies an H match between some T and S side direction (possibly perpendicular S normal); an Hhat reflection fixing S normal implies a reversing H aligner between square directions. Both absent. The finite noncore normal graph of δ29–30 has transports ±A_j^-1 A_i, ±I and J^k between square terminals. If it has a T anchor in the S component, the actual normal q must be an Hhat-image of a T normal. If there is a nonidentity holonomy fixing its actual nonzero q, that holonomy is a reflection, again forbidden. With no T anchor and all loop transport matrices identity, spanning-tree propagation permits all real two-vectors q. This reconstructs the free 2D normal premise; it does not assume every Hhat element is realized by a material path.

(3) Reconstruct the essential deformation step from δ29. L6 provides a finite selected straight/noncore whole-matched/core decomposition with actual subdivisions in both placements. Noncore material scalar lengths have rational linear equations, independent of normal equations over the real linear field K=Q(h,entries A2,A3). Core displacements x satisfy homogeneous linear equations over K, independent of noncore lengths/normals except piece closure. The defect identities Σ U_i=Σ A_i U_i=0 hold separately for core and noncore by matching and exterior balance; with A2-I invertible, total defect on piece 3 zero forces all piece closures. Integrating virtual increments on the original finite plane graph gives the signed area identity
    h b_T²/4−s_S²||q||²=Q(x)
for every closed signed solution; Q homogeneous quadratic. Here b_T,s_S are formal exterior length scalars, NOT the affine offset b. Each actual core material subdivision has signed shoelace correction relative to its base chord; opposite physical chord increments cancel and base material closed chains congruent, with determinant correction and reversal of order for reversing pieces. Therefore Q(actual)=0 from the equal actual areas. No curve area integral or simplicity of virtual chains is used.

No scalar component containing S touches T when the normal component is unanchored (paired scalar/normal edges have the same transports; square normal links may further join components). Thus rescale S-bearing actual lengths by 1/a and normals by a, leaving actual increments and x* unchanged. Now b_T=2,s_S=1. At these fixed scalar lengths, fixed other normals and x*, closure for piece 3 has affine dependence on free q∈R². Its linear coefficient M must be invertible: otherwise vary q by any real multiple of nonzero kernel vector, preserving all equations/closure and Q(x*)=0, contradicting h=||q||² for every such variation. This argument holds x* FIXED. It is not a claim that Q vanishes on all core choices.

Rational scalar solutions at the fixed b_T=2,s_S=1 are dense in their rational affine solution space, because rational row reduction supplies a rational particular point and rational basis. Choose nearby lengths preserving det M≠0. Set terminal-free normals to zero, T-anchored normals over K, set homogeneous core x=0, then solve closure for q∈K² by invertibility. Signed area identity now gives h=q·q. Neither this choice of q nor the signed deformation is claimed to be a geometric partition.

(4) In triangle-side axes the order-3 linear matrices have entries in a totally real cyclotomic real field containing h. The real embedding h→−h extends to a real embedding of that field (e.g. restriction of a cyclotomic embedding, or extension of embeddings in a finite totally real extension). Applying it to h=q·q gives contradiction. Thus N6a at n=3 passes this cross-audit given L6 and δ29's finite material premise, as well as the earlier direction invariants. No new independent proof of the whole L6 or external polygon theorem, no Lean build. The direction bridge itself works for other H as stated by N6; the proof of their input direction exclusions is retained at γ/N6's scope. We do not reopen order3, or claim aligned order6 covers every order6 case.

## BETA28. A torus separation theorem at arbitrary real scale, including even aligners

### 28.1 Lattices and the totally real direction criterion

For m=4 put R=Z[i], K0=Q(i); for m=6 put R=Z[ω], K0=Q(ω), ω=(-1+ih)/2. In either case every full lattice Λ invariant under H is of the form

    Λ=s η R, s>0, |η|=1, η a root of unity.             (98)

Proof: take a shortest nonzero λ∈Λ. Since ζ generates the square or triangular ring, λR⊂Λ. Given any z∈Λ, express z/λ in the real basis 1,i or 1,ω and round both coefficients to nearest integers. The remaining vector has squared norm at most 1/2 in the first case and at most 3/4 in the second (x²−xy+y² with |x|,|y|≤1/2). If nonzero, multiplying by λ would give a shorter nonzero element of Λ, contradiction. Hence Λ=λR. Since C preserves Λ, conj(λ)/λ is an element of R of norm one. Such elements are exactly the four or six usual roots of unity, by the elementary integer norm formulas. With λ=sη this implies η² is a root of unity, hence η also. No restriction that s be rational or algebraic. Conversely lattices of this form with η² a ring unit are invariant under H.

Let W=span_Q Λ=sη K0. This is a rational-vector-space quotient tool, NOT a discrete replacement for the actual group V. It is H-invariant and stable under multiplication by K0.

Denote by F_tr the field of all totally real algebraic numbers in ℝ (all embeddings into C real). It is a field: any finite set lies in a compositum of finitely many totally real number fields, which is totally real because every embedding restricts to real embeddings of the factors. In particular every real/imaginary part of a root of unity lies in F_tr (for imaginary part include i in the cyclotomic field before taking its real subfield), and h∈F_tr, a∉F_tr (X^4−3 irreducible by Eisenstein and has nonreal roots). The real and imaginary components of W belong to s F_tr, because η a root of unity and K0 has such components.

Call a unit direction "totally real" if both real and imaginary components of either unit representative lie in F_tr. This property is preserved under H, quarter-turn and rotations by 120 degrees, because their matrix entries lie in F_tr and inverses have the same property. Thus either ALL side directions of one polygon are totally real or NONE are. Any nonzero vector in W has a totally real unit direction: write it sη k, k∈K0 nonzero. The norm² of k is a positive rational, hence |k|∈F_tr, and the normalized η k/|k| has totally real components. This implication does not require s algebraic.

If a reflecting H element takes one T side line to another T side line (possibly same), the unit base tangent t satisfies t²=±ζ^k ω^r for integers k,r, because the three positive tangents are t,ωt,ω²t. It follows t is a root of unity. Similarly a reflection aligning any pair of S side lines gives t²=±ζ^k i^r, again root of unity. Consequently for a polygon whose directions are NOT totally real there are NO reflecting aligners between its side lines. Shared T/S H-directions require both polygons to have the same totally-real status.

### 28.2 Periodization and exterior length measures

Let π:C→C/Λ. For compactly supported integrable f set
    Π f(x)=Σ_(λ∈Λ) f(x+λ),   P f=Σ_(L∈H) Π U_L f.
This is a finite group sum of ordinary lattice periodizations. They are well-defined a.e. and bounded in L1 by 1 and N_H respectively; all our densities have bounded support. The assertion is

    F=P1_T−P1_S ≠0 in L1(C/Λ)                          (99)

for all polygon poses. We prove by contradiction assuming equality.

Differentiate distributionally: derivative of a polygon indicator is minus the outward unit normal times arclength on its finitely many edges, by integration by parts on the polygon. Push forward to the torus; equivalently periodize locally finite edge copies. Two different unoriented line directions have mutually singular segment length measures after projection: intersection of a fixed pair of projected segments is contained in the countable projections of their pairwise transverse lifted intersections, hence countable and null for each arclength measure. Thus equality of vector derivatives implies equality of each direction's signed scalar arclength measures separately (sign + for chosen normal n, − for −n). This separation does not presume that a whole irrational line has a closed image on the torus.

Within that direction, group supporting offsets c modulo n·Λ. Each projected edge lies entirely in one such class; the class is measurable on a bounded fundamental domain as a countable union of parallel lifted lines. The signed scalar mass of a projected edge is its signed full length, including possible multiplicities when it wraps. Integrating the equality on one offset class gives 2 times an integer T count equal to a times an integer S count. Since 2/a irrational both counts zero separately, at every class for each n.

Coarsen offset cosets to ℝ/(n·W) and apply additive first moment, mapping the formal class at c to c+n·W. Because -I∈H, an eligible original edge of either polygon has the same number of linear images with normal n as with -n, both equal to the size of the stabilizer of n. If its outward offset is c, these contribute c with sign + and -c with sign −, so both give +c to the first moment. Eligible edges are all original edges in that unoriented normal orbit; all have the same multiplicity. Dividing this positive integer factor in the rational quotient gives

    Σ_(original sides in the chosen unoriented orbit) c_j ∈ n·W.    (100)

This holds separately for T and S. For the square every direction orbit contains the two sides of any included opposite pair (and possibly both pairs). The outward offset sum of a pair is a, so

    a∈n·W for every square unit normal n.               (101)

If T has totally real directions, use (100) for each of its direction orbits with a representative n that is a T normal. All such n·W⊂s F_tr. The sum of all three outward offsets of T equals h (centroid terms cancel and inradius=1/h). Hence h/s∈F_tr. If S has totally real directions, (101) gives a/s∈F_tr. They cannot BOTH have totally real directions, since then h∈F_tr nonzero gives s∈F_tr and a∈F_tr, impossible.

We next prove that equality actually forces both to have totally real directions, by exact endpoint extraction; this also addresses generic shared direction cases.

### 28.3 Endpoint extraction for an unmatched orbit

If an unoriented orbit of one polygon is unmatched by any edge of the other, its own signed arclength measure in a reference direction is zero on the torus. Differentiate this signed measure in the reference tangent direction. For a positively traversed oriented edge x→y, sign of its outward normal relative to chosen n matches its tangent relative to chosen unit tangent, and the distributional tangent derivative of the signed segment measure is δ_x−δ_y. Thus its vanishing gives zero sum of endpoint differences e(y)-e(x) over all eligible H-transformed edges, first on C/Λ, then in the free abelian group on E=C/W by coarsening the finitely supported endpoint equality. Here e(z) denotes the class of z in the integral group ring Z[E]. We multiply e(z)e(w)=e(z+w). E is torsion-free as an additive group because W is a rational vector space. Hence Z[E] is a domain: any finite supports belong to a finitely generated torsion-free abelian subgroup, whose group ring is a Laurent polynomial domain. We NEVER apply this domain argument to C/Λ, which has torsion.

For reflecting images of a polygon one would have to reverse physical traversal relative to the original. In the uses below the polygon has directions not totally real, so all eligible aligners are preserving rotations. Thus no omitted reflecting term. Quarter-turn contributions, where present, are explicitly computed next.

### 28.4 Unmatched square orbit with non-totally-real directions impossible

Suppose S does not have totally real directions, and some S orbit unmatched. Let q its centroid, half-edge vectors U,Z=iU, with CCW vertices q-U-Z,q+U-Z,q+U+Z,q-U+Z. Use reference tangent direction R U, interchanging the two square sides if needed. Put
    P0=(e(U)-e(-U))(e(Z)-e(-Z)).
The endpoint differences of the opposite side pair in direction U sum to -P0 e(q); those in direction Z sum to +P0 e(q). Expand the four endpoints to check both signs.

At m=6, only I and -I align direction U with itself and no preserving rotation aligns direction Z to U; reflections absent by §28.1. The transformed product under -I is P0. Thus extracted sum equals
    -P0(e(q)+e(-q))=0.

At m=4, I,-I align direction U, and J,-J align Z with U. Under J or -J the factors are exchanged with one minus sign, so P0 maps to -P0. The positive sign of the Z-pair therefore becomes negative, and the complete sum is
    -P0(e(q)+e(-q)+e(Jq)+e(-Jq))=0.
The quarter-turn contributions reinforce rather than cancel. In either case the centroid factor has strictly positive integer coefficients (coincidences only add) and is nonzero. By the domain property, e(U)=e(-U) or e(Z)=e(-Z). Thus an actual square edge 2U or 2Z belongs to W, whose nonzero vectors all have totally real unit directions by §28.1. Contradiction.

This reasoning works even if opposite projected segments or centroid classes coincide; it is not an assertion that distinct lifts of all edges must be disjoint.

### 28.5 Two unmatched triangle sides at order 4

Suppose m=4, T directions not totally real, and at least two T side direction orbits unmatched. No reflecting aligner between any T side directions by §28.1. No rotation in order4 sends one unoriented T side direction to a distinct one, since their angular difference modulo π is ±π/3, not a multiple of π/2. For a side x→y in an unmatched orbit the only aligners are I,-I. Its endpoint equality is
    e(y)+e(-y)=e(x)+e(-x).
Therefore y+W equals either x+W or -x+W (equality of a two-element multiset). Two distinct unmatched sides form a connected path through the three triangle vertices. All three vertex cosets must lie in one pair {z+W,-z+W}. At least two agree; their difference is an actual nonzero triangle edge in W. This makes T directions totally real, contradiction.

### 28.6 Unmatched triangle orbit at order 6

Suppose m=6 and T directions not totally real, with no match to S. The three T side lines are all in one preserving orbit, and reflecting aligners between them absent. Let t be a positive unit tangent of the reference side. Each of the three positive tangents can be carried to t by a unique rotation r_j, j=1,2,3, in <ζ>, and Σ_j r_j=0 (they differ by the third roots of unity). The other aligner to that unoriented direction is -r_j. Write o for the original T centroid and
    p_j=r_j o−i t/h
for the aligned side midpoint. This uses outward right normal -it and triangle inradius 1/h. Since side length 2, aligned half-edge=t. Its endpoint difference is e(p_j)(e(t)-e(-t)); the -r_j copy has negative half-edge and midpoint -p_j, so their combined sum is (e(t)-e(-t))(e(p_j)-e(-p_j)). All three sides give the exact equation
    (e(t)-e(-t)) Σ_j (e(p_j)-e(-p_j))=0.
If first factor zero, 2t∈W, hence t∈W. Otherwise apply additive first moment e(z)→z+W to the zero second factor. It gives
    2Σ_j p_j=−6 i t/h ∈ W.
Since W is a rational vector space stable under K0=Q(ω) and ih∈K0, this again implies t∈W. Either makes T directions totally real, contradiction. This proof does not discard the half-turn or centroid terms; the first moment is the reason the three-side factor works at order6.

### 28.7 Exhaustion of all direction patterns

If both T and S totally real, §28.2 contradiction.

If T totally real, S not, all S orbits unmatched (H preserves the property), contradiction §28.4.

If S totally real, T not, all T orbits unmatched. Use §28.5 for m4 or §28.6 for m6, contradiction.

If neither totally real:
* At m4 the three T direction orbits are distinct (no reflecting alignment; rotation differences wrong) while both perpendicular S directions belong to a SINGLE orbit by quarter-turn. Thus at most one T orbit matches S, leaving two unmatched T sides. Contradiction §28.5.
* At m6 all T directions belong to a SINGLE orbit by 120-degree rotations; the two perpendicular S directions are in DIFFERENT orbits (no quarter-turn and no reflecting alignment). Thus at least one S orbit unmatched. Contradiction §28.4.

This exhausts all orientations, including actual shared-direction orbits that defeated a direct extension of the old order3 unmatched-square proof. Therefore (99) holds for every H-invariant full lattice Λ, arbitrary real s and permitted phase η, and every orientation and centroid of both polygons. No coefficient-field hypothesis on the actual affine offsets u,v, nor rational-angle hypothesis on the relative T/mirror axes, is used. In particular the theorem is available for remaining n=4 and unaligned n=6 even if their actual linear coefficient field has no negative-h embedding. It is a statement about fractional outer profiles, not by itself an exclusion of all dense groups.

## BETA29. Uniform displacement gap, all fixed rational-direction tubes

### 29.1 Compact torus separation and smoothing

For a fixed phase η permitted in (98), define δ(s) as minimum of ||F||_1 in (99) over both polygon orientations and centroids modulo Λ=sηR. This parameter set is compact. More strongly, for every compact interval 0<s_-≤s≤s_+<∞, these minima have a strictly positive common lower bound

    δ_[s_-,s_+]=min_(s in interval, poses) ||F||_1 >0.  (102)

Indeed change coordinates x=sη y to a fixed fundamental parallelogram of R. Reduce the centroids in this frame to its closed parallelogram. Scaled polygons have side lengths 2/s,a/s and rotations parametrized by two unit circles; original L1 norm equals s² times scaled torus L1 norm. On the stated compact scale interval the scaled polygon indicators vary continuously in L1 (pointwise convergence off null limiting polygon boundaries, uniform bounded supports), and finite H-sum of periodizations is L1 continuous. By BETA28 every value strictly positive, hence attained positive minimum. No claim as s tends to zero.

If (97) holds, P U_A=P and P U_C=P because H finite and preserves Λ. Writing f=f3 with ∫f≤h, we have
    F=P f−P U_B f.
As in BETA23, P U_B f is the sum over L∈H of translates by Lb of Π U_(LC)f. Let ε=dist(b,Λ) and choose λ∈Λ achieving it. Since Lλ∈Λ, every shift Lb modulo Λ has representative of norm ε.

Let ρ_t be periodization of the normalized indicator of a Euclidean disk of radius t>0. Its translation difference has L1 norm ≤2|w|/t, by disk perimeter/area bound and periodization contraction. Thus
    ||F*ρ_t||_1 ≤ 2 N_H h ε/t.
This uses only nonnegative f mass≤h, not its variation. Independently, outer polygon translation differences are bounded by perimeter times shift length (slice parallel to shift or integration of polygon derivative), so
    ||F-F*ρ_t||_1 ≤ C_H t, C_H=N_H(6+4a).
Combine and minimize C_H t+2N_H h ε/t over t>0 (if ε=0 take t→0) to obtain

    dist(b,Λ) ≥ δ(s)² / C_*,   C_*=8 N_H h C_H.        (103)

For s in a compact interval replace δ(s) by the common δ in (102). This is the new arbitrary-scale even-order analogue of BETA23, now valid also for irrational lattice scales and for arbitrary relative polygon directions. It is uniform over all b and poses at that scale, in the sense of the displayed necessary inequality. It is not a claim that the periodization of the full dense group exists.

### 29.2 Every fixed lattice direction has a positive-width forbidden tube

For this result use the phase η=1, so Λ=sR. All feasible fractional parameters have bounded b in the mirror axes centered at A. In fact let o be T centroid, v_i the unique respective T vertices for the three motions. By target vertex containment,
    |A v_2-v_1|≤D_S.
Write A v_2-v_1=(A-I)o + A(v_2-o)−(v_1-o), using circumradius 2/h. Since the least singular value of A-I is 2|sin(arg ζ/2)|≥1 at orders4,6,
    |o|≤D_S+4/h < 22/5.
Consequently |v_i|≤|o|+2/h<28/5, and |B v_3-v_1|≤D_S gives
    |b|≤D_S+|v_1|+|v_3|<14.                            (104)
These elementary bounds are independent of unknown cut shapes or square pose. At s=1, (103) implies |b|≥dist(b,R)≥δ(1)²/C_*. Set b_min=min(1,δ(1)²/C_*)>0.

Fix ANY nonzero ring vector λ0∈R and let ℓ=ℝ λ0 be the line through the origin in its direction. Put k=|λ0|. Choose compact interval
    I_λ=[b_min/(2k),14/k].
Define
    e_λ=min(b_min/2, δ_Iλ²/C_*)>0.                    (105)
Then every feasible fractional parameter must satisfy
    dist(b,ℓ)≥e_λ.                                    (106)

Proof: if dist(b,ℓ)≥b_min/2 this is immediate. Otherwise the orthogonal projection onto ℓ has length ≥b_min/2 by |b|≥b_min (use triangle inequality), and ≤14. It is ±sλ0 with s∈I_λ. Thus the line distance is the distance to that lattice point of sR, hence ≥dist(b,sR)≥δ_Iλ²/C_* by (103). This proves (106), with both signs and the origin covered. This is an exclusion of an explicit positive-width region specified by a finite optimization constant, not merely an assertion that no exactly rational ratio is possible.

For m4, λ0=p+iq, p,q integers, all lines v/u=q/p including coordinate axes. For m6, λ0=p+qω, all lines v/(h u)=q/(2p-q), including axes (take τ=1+2ω=ih for imaginary). In particular fixed coordinate axes give uniform positive lower bounds for |u| and |v| on the entire fractional-feasible set. By (104), the slope ratios of any feasible offset are bounded in absolute value and bounded away from zero and from each fixed commensurable slope. For a finite set of ring directions (e.g. coefficients |p|,|q|≤M with any fixed integer M), take the minimum of finitely many positive e_λ to get a uniform width for the union. No positive common width over ALL rational directions is asserted: their lines are dense in direction, and no uniformity as s→0 follows from (102).

This covers all dense near-commensurable affine families in each fixed tube, regardless of triangle alignment and square orientation. It also supplies an independent fractional exclusion of all discrete mixed order4/6 maps. In fact the exact group formula G6c says discrete iff u=0 or v/u rational (m4), or u=0 or v/(h u) rational (m6), including b=0. These are precisely offsets on ring-direction lines; alternatively exhibit b in sR for an appropriate positive scale by clearing denominators and apply (103) directly. The conclusion is stronger than a discrete-group polygonalization argument because it uses just (97), with arbitrary measurable densities.

Example of a family to which the new region applies even within the G13 enlarged field constraint: let u=1, v=a/j, j positive integers, in m4 mirror axes. The group is dense, v/u irrational. With T horizontal and a horizontal square side, all linear field generators in the enlarged G13 field L lie in a cyclotomic field; its real part F admits negative-h embedding, and a notin F, so the ratio generates the permitted quadratic F(a) and passes that field signature condition. The whole sequence for all sufficiently large j is nevertheless impossible for ANY poses/orientations by (106) at the real axis (j>a/e_1 suffices). For m6 take u=1,v=h a/j; choose T side at angle π/12 to the mirror axis (unaligned: reflection axes multiples π/6, and no T side parallel/perp to one), S side at π/12. The linear fields again cyclotomic real parts, v/(h u)=a/j irrational, G13 ratio quadratic with negative-h discriminant, and the same uniform tube exclusion applies for j>h a/e_1. In both examples only the claimed density and enlarged field conditions are checked; NOT full A11/A12, actual finite core, corner-support feasibility or all of δ31's unknown-coefficient conditions. These examples serve to identify the affine subfamilies covered, not new countermodels to N6 or full exterior constraints.

### 29.3 Exact finite optimization and scope of the constants

For phase η=1 and algebraic s interval endpoints, (102) has a finite exact semialgebraic description, extending BETA23 to variable scale and variable T direction. After scaling to the fundamental parallelogram of R, s≥s_->0 bounds all polygon radii and centroid norms, so only a finite uniform box of integer lattice coefficients of H-transformed copies can meet it. Write all polygon vertex coordinates as rational functions of s, two real unit-circle direction pairs, and two centroid vectors in the fixed parallelogram, with algebraic constants a,h and fixed H matrices.

The integral of the absolute integer-valued F is a finite sum of areas of Boolean membership cells times absolute integer coefficients. Area of a Boolean atom can be obtained by inclusion-exclusion of convex polygon intersection areas. Each intersection area has finitely many sign/order cases (candidate vertices are input vertices and pairwise nonparallel line intersections; degenerate lower-dimensional intersections have area zero). Shoelace on ordered vertices gives rational expressions on each case. Multiply by s² for original torus area. Thus the graph of the objective is semialgebraic with algebraic coefficients, and its attained minimum on the compact parameter set is algebraic; real quantifier elimination gives an exact specification or rational positive lower bound by testing thresholds. This is a proved finite reduction with coverage of all orientations and centroid positions, including collinear/coincident edges via case splitting. It is not a performed numerical evaluation of δ(1), δ_I or e_λ, and we do not supply invented values. Since b_min algebraic by this reasoning, the interval in (105) also algebraic for any ring λ0. Nonalgebraic arbitrary fixed lattice scales still have the analytic positive gap (103); no algebraic computation claim in that case.

This produces substantial uniform affine exclusion regions rather than closure of order4/6: the full dense-plane families can lie outside each fixed finite collection of tubes. The remaining parameter search would need to combine these conditions with δ30/31 exact exceptional normal and offset-direction restrictions, G13, and full support/Hall geometry. We do not assume that bounded integer coefficients of an actual lattice or bounded denominators of a ratio follow from (104).

## BETA30. Exact duality for the masked averaged torus equation

This result is independent of BETA28's proof of separation, and works for any finite linear H preserving a full lattice, with A,C∈H and B=C+b, same normalization. Fix actual affine parameters and both polygons. We ask a specified necessary relaxation of (97), keeping support and forced information for f=f3. Write \(\mathcal A=N_H^{-1}P\), F0=\(\mathcal A(1_T-1_S)\). The equation retained is

    \mathcal A(f−U_B f)=F0.                            (107)

Choose known measurable masks L,U with 0≤L≤U≤1_(T∩B^-1 S) a.e. and compact support. For applications take R4 BETA17's lower and upper indicators from unique source/target admissibility and BETA15 forced corner triangles. For any actual solution f3 these masks hold; if inconsistent on positive area the candidate is already impossible. Also let I=[m_-,m_+] be a nonempty compact interval of permitted third-piece masses, e.g. intersect [∫L,∫U] with BETA17's finite cyclic mass bounds (50). We now characterize existence of a measurable f meeting masks, ∫f∈I and (107), NOT existence of f1,f2 satisfying the unaveraged source and target equations.

### 30.1 Exact scalar dual condition

For any continuous real function φ on C/Λ invariant under H, write tilde φ(x)=φ(π x) on plane and

    Δ_φ(x)=tilde φ(x)−tilde φ(Bx).
For every τ∈ℝ define the following inequality:

    ∫_(C/Λ) F0 φ + min_(m∈I) τ m
       ≤ ∫_C [ L(Δ_φ+τ)+(U−L) max(Δ_φ+τ,0) ].       (108)

The term min is τ m_- if τ≥0 and τ m_+ otherwise. All integrals are finite. The following equivalence is exact:

    (107) has an f with L≤f≤U and ∫f∈I
      iff (108) holds for ALL continuous H-invariant φ and ALL τ∈ℝ.

Necessity: for invariant φ, by periodization and H-invariance
    ∫_(C/Λ) \mathcal A(f−U_Bf) φ = ∫_C f Δ_φ.
Then ∫F0 φ+min τ I≤∫ f(Δ_φ+τ), and its maximum over all f between masks is exactly the RHS of (108), achieved by f=L+(U−L)1_(Δ_φ+τ>0). The use of both signs of φ,τ includes lower bounds as well. This is a joint constraint, not only a separate mask bound for every Fourier coefficient.

Sufficiency: consider the set of pairs
    C0={ (\mathcal A(f−U_B f) dx, ∫ f): L≤f≤U }.
The first component is a finite signed measure on the torus, with density from (107); use its weak topology against continuous tests, and usual topology on real mass. This set is compact convex. To see compactness, the set of f in L∞(T) between masks is weak-* compact (closed bounded order interval, Banach-Alaoglu; inequalities preserved by testing nonnegative L1 functions). Every continuous torus test pulled back by the finitely many affine maps is bounded on T, hence L1(T); the displayed map to measure/mass is continuous in these topologies. It is also linear. The target set {F0 dx}×I is compact convex. If disjoint, strict separation of two disjoint compact convex sets in a Hausdorff locally convex space gives a continuous linear functional with supremum on C0 strictly below infimum on the target (choose sign). Such a functional has form integration against a continuous φ plus τ mass (finite sums of defining test functionals combine to one). Both image measure and F0 are H-invariant by construction; replacing φ with its finite H-average leaves the functional values unchanged. The resulting strict inequality is exactly a violation of (108), since maximizing over masks is the pointwise formula above. Contradiction. Thus sets intersect, giving f. Equality of finite measures of densities gives (107) a.e.

This proof uses only bounded-support measurable masks and elementary compact convex separation, no assumption of invariant measure of the actual boundary dynamics, no Fubini over a nondiscrete G, no rounding to Jordan pieces.

### 30.2 A countable family with finite strict certificates

Choose a fundamental parallelogram in a lattice basis and triangulate its periodic grid of mesh 1/n (split each square of coordinate grid into two triangles). Use continuous periodic piecewise-affine functions with rational values at grid vertices, with consistent opposite-edge values. Their union over n is uniformly dense in continuous real torus functions: uniform continuity and interpolation on arbitrarily fine grids followed by rational approximation of vertex values give the claim. Symmetrize every such function by finite H-average to make it invariant; this operation is a sup-norm contraction and fixes invariant functions, so density in the invariant subspace remains. Use τ rational.

Inequality (108) depends continuously on φ in sup norm and τ in ordinary norm: Δ changes by at most twice the sup norm change, max(.,0) Lipschitz, masks finite integrals, permitted mass compact. Therefore a strict violation has one in this countable family. Conversely if every member holds, uniform approximation proves all continuous versions and (107) feasible with masks/mass. Thus failure of the masked averaged torus relaxation for fixed parameters always has a finite strict certificate (one scalar test suffices; finite lists at increasing refinement also possible). No finite termination guarantee if the relaxation is feasible.

For algebraic affine parameters, polygons, lattice basis and indicator masks from BETA17, each such test is exactly computable. The pullbacks of φ and φ∘B on compact supports are piecewise affine with algebraic coefficients over finite polygon subdivisions (only finitely many lifted grid cells meet the bounded supports). Finite H-averaging preserves this. The positive part is obtained by additionally clipping at the affine zero line in each cell. The RHS integrals are area/first moment calculations on Boolean polygonal cells; the LHS similarly use finitely many polygon copies or integrate the periodic φ against T and S in the plane. For algebraic mass endpoints, both sides algebraic. This is a rigorous exact family with parameter coverage for each fixed instance, not a claimed completed global search, and it includes the uniform forced corner masks and the cyclic mass interval from R4.

The old smoothing condition (103) is a simple consequence of the unmasked torus relaxation, while (108) is exact for the masked/mass version. Additional original constraints remain: the unaveraged orbit equations (BETA17) couple f values across A-orbits, full planar Hall inequalities and actual connected Jordan shapes. Passing (108) cannot be advertised as passing those constraints.

## BETA31. Polynomial potential and strict moment hierarchy for noncircular recurrence

This section uses actual recurrent branch support, not the torus fractional relaxation. Read α6 A22 §§3.1–3.4. Its nonatomic invariant full-support measure proof uses finite word domains, same-sided local germ stabilizer identity, and short return spacing within each supported side. The estimate on long arbitrary-block empirical limits kills atoms even for infinite H. Local invariance of the closed support plus A18's finite gap argument gives full support. We checked the relevant proof mechanism, not an independent rederivation of all A22/A18. No need to assume ergodicity or invariant arclength.

Fix one actual simple infinite ordinary ray with finite phase omega-support from A14. If the ray is genuinely NONCIRCULAR (its support is not a finite union of same-radius circular arcs), M6 forbids a nondegenerate regular C² patch in its support. In finite H A15 already forbids regular C1 recurrent patches, so all such rays are noncircular. A22 supplies an invariant nonatomic probability μ, full support on these actual finite recurrent arcs, with finite branch cuts null. Retain only actually recurring edges e:i→j, F_e affine isometry, with compact polygonal overdomains K_e as in BETA20/26 (forced polygon masks may be removed from boundary overdomains). Each recurrent branch has positive μ mass and contains a nondegenerate relatively open supported subarc: a late ordinary occurrence lies in A14 support, and its true branch is locally fixed on a neighborhood, even if the occurrence is a support endpoint.

### 31.1 Algebraic zero sets cannot contain noncircular support arcs

Lemma: if a nondegenerate Jordan arc in the nonlocally-straight locus of an intrinsic Jordan circle is contained in the zero set of a nonzero real polynomial in two variables, it has a nondegenerate regular C² subarc in that circle. Proof: factor the polynomial into its distinct irreducible real factors, discarding nonzero constants. A finite union of their closed zero sets covers the arc, hence by Baire one factor vanishes on a nondegenerate relative open subarc. For a nonconstant irreducible polynomial p, at least one partial derivative is nonzero. Since it has lower degree, p and that derivative are coprime; their common zeros in the real plane are finite. One elementary justification is to view the polynomials over C, remove common complex factors (a common complex factor of two real polynomials, together with its conjugate if distinct, would yield a common real factor); coprime plane polynomials have finitely many common zeros by a resultant after a generic real linear coordinate change (or standard affine Bézout). Thus the factor has a nonsingular point on the subarc. The implicit function theorem gives a local regular analytic graph, and a Jordan subarc contained in this graph has relatively open subintervals that are regular C² in the intrinsic circle. Linear factors would themselves make a straight subarc, already forbidden, and zero sets with only isolated real points cannot contain the arc. The conclusion does not require a globally smooth arc or an analytic boundary.

By M6 any supported subarc as in the lemma forces the whole ray support to be finite circular arcs of a fixed radius. Therefore in a noncircular ray no nondegenerate supported subarc can lie in ANY nonzero polynomial zero set. This strengthens the conic-specific observation of N7.

### 31.2 Arbitrary degree polynomial potential test

For each state i choose any real polynomial p_i of degree at most r, common finite integer r. On recurrent branch e:i→j let

    Δ_e(x)=p_j(F_e x)−p_i(x).
If every Δ_e≥0 on K_e (or on the true branch domains) and at least one is not the zero polynomial, a noncircular actual ray with this graph is impossible.

Proof: invariance gives Σ_e∫_e Δ_e dμ=0 (bounded polynomials on compact support, finite cuts null). All summands nonnegative, so the nonzero polynomial must vanish on the full-supported open subarc of its actual recurrent edge, by continuity and positive mass in every relatively open interval. This contradicts §31.1/M6. No use of sign conditions on edges that occur only finitely or are purely formal absent branches. For finite H this excludes every actual ray by A15. For infinite H with circular rays the exception is essential: a nonzero polynomial might vanish on a circle. More precisely a nonzero polynomial vanishing on a nondegenerate circular arc must vanish on its whole circle by analyticity of the trigonometric restriction; hence the corresponding circle equation divides the polynomial (e.g. polynomial division in y, remainder linear in y on the circle implies remainder zero using both signs). Thus a certificate in which one nonzero recurring increment has no circle factor excludes circular rays as well. We do not claim general coverage of such increments.

For each fixed degree and fixed finite graph/affine parameters with polygonal overdomains, existence of such a potential is a finite semialgebraic decision problem: unknown polynomial coefficients, universal nonnegativity of Δ_e on each explicitly described polygon, one chosen nonzero polynomial coefficient normalized to ≥1 or ≤−1 by positive scaling. Real quantifier elimination gives an exact test for algebraic data. No QE or global graph-parameter search is performed here. BETA20 and N7 are low-degree cases. With arbitrary H, phases suffice; do not unfold infinitely many orientations into a finite state count.

### 31.3 Strict all-degree branch moment constraints

For the same noncircular ray let
    y_(e,α)=∫_e x_1^α1 x_2^α2 dμ, |α|≤2r
be the moments of each actual recurrent edge. Mass y_(e,0)>0, sum masses=1. For every state q and every monomial x^α with |α|≤2r invariance yields
    Σ_out y_(e,α) = Σ_in ∫_e (F_e x)^α dμ,
where the RHS is a known linear combination of moments by binomial expansion of the actual affine branch. These generalize (94).

The degree-r moment matrix M_e with entries y_(e,α+β), |α|,|β|≤r, is strictly positive definite. Indeed its quadratic form at the coefficients of any nonzero polynomial p of degree≤r is ∫_e p² dμ, strictly positive by the zero-set lemma and full support. For every nonzero facet affine polynomial ℓ≥0 on K_e, localizing matrices for ℓ and finite products of such facets are strictly positive definite as long as the total degree fits the retained moments: for a nonzero polynomial p the product (Π ℓ_j)p² is nonnegative on K_e and is a nonzero polynomial, so cannot vanish on a supported subarc. Thus its integral strictly positive. Repeated factors allowed; no use of a nonzero polynomial product that is identically zero. If overdomains are unions of polygons rather than one convex polygon, use any polynomial nonnegative on the entire overdomain, or a convex containing polygon; do not impose a facet of a cell on a branch that may leave that cell.

This yields finite strict semialgebraic necessary systems at every degree, with linear state flow/moment equations and positive-definite moment/localizing matrices. They can be combined with forced corner restrictions and actual affine modules. The quadratic BETA26 conditions now extend to all degrees and arbitrary H on noncircular rays, using M6; arbitrary H also has the non-strict moment-balance equalities for circular rays but not necessarily strict higher moment matrices. We make no claim that feasibility of all moment truncations with unspecified strict margins implies an actual noncircular invariant measure, let alone an embedded recurrent exchange or Jordan dissection. Positive-definiteness can degenerate in limits of artificial moment solutions. This is a hierarchy of necessary tests and exact exclusion certificates.

## 8. Source ledger, verification and remaining cases

Pinned inputs:
- [Round 7 synthesis](https://github.com/tara-sooo/math/blob/7a2b9f8a9571174389151935ed5e272ae67f7795/research/dudeney-curved/round-07-synthesis.md), N1–N7 and §8 assignment.
- [Own R6](https://github.com/tara-sooo/math/blob/bee7158eb148e4ef0d8256ab5d63b15ac1242178/research/dudeney-curved/beta/round-06.md), existing branch blob f15c8fb3a8ea7435185df1f56d4ea4df1d212ebb confirmed. BETA22 archived, BETA23 smoothing extended with a new proof of outer separation, not transplanting the old odd aligner argument. BETA24/25 quantitative example constants not needed for the new theorem. BETA26 generalized.
- [Own R5](https://github.com/tara-sooo/math/blob/4c4e792c388fbc6ef05d127c6c5b0b0c127f1d9f/research/dudeney-curved/beta/round-05.md), BETA18 order3 quartic and BETA20 phase overdomains; [own R4](https://github.com/tara-sooo/math/blob/8a70ad2844b59d62a3e6d1ebbfd7b22f13f0d188/research/dudeney-curved/beta/round-04.md), BETA15/17 corner forcing and cyclic masks.
- [Gamma R5](https://github.com/tara-sooo/math/blob/8ddad52ae700b4ab4f72a09d9fb5db5946c0bf84/research/dudeney-curved/gamma/round-05.md), G18/19 direction and actual translation conditions; [gamma R6](https://github.com/tara-sooo/math/blob/30577cdc303d1c82a3ba872a2709fe9dabff5d0f/research/dudeney-curved/gamma/round-06.md), G21/22 aligned vs diagonal scopes read. G22 diagonal family is at n≡2 mod4 coprime3, not order4 or order6; no extension of its field argument claimed. G6c prior exact discrete criterion used in §29.2.
- [Delta R6](https://github.com/tara-sooo/math/blob/4485be0cce72809fe21b26959390790c2e76bff5/research/dudeney-curved/delta/round-06.md), actual δ29 §§2.1–2.3 and δ30 §3.1 read and essential free-normal proof reconstructed in BETA27. N6 audit at order3 only; other odd-order scope retained as integrated.
- [Alpha R6](https://github.com/tara-sooo/math/blob/2b0a57edf9ecb9aacd70ce519efbab422a7cd157/research/dudeney-curved/alpha/round-06.md), A22 actual short-return/nonatomic/full-support proof read; A14/A15/A18/M6 from prior accepted integration. BETA31 uses standard algebraic zero-set lemma; A22/A15/M6 are dependencies, not re-proved entirely.

All new proofs are mathematical arguments. No new external literature search, numeric exploration, LP/QE execution, exhaustive affine parameter search, Lean verification, or external polygon theorem rebuild. No claim of novelty or public submission. BETA28–30 direct fractional statements do not rely on external polygon impossibility. BETA31 only excludes actual recurrent graph; use of J3 to infer impossibility of hypothetical T/S solution retains previously scoped external theorem dependency.

Audit priorities: (i) BETA27 free square normal independence and signed area with fixed actual x* before replacing by zero; (ii) BETA28 separate projected arclength measures and offset counts, rational quotient vs lattice quotient, quarter-turn endpoint sign and order6 triangle centroid moment, all four totally-real case splits; (iii) scale compactness, constants and actual offset bounds in BETA29, no claim uniform over all rational directions; (iv) strict separation and countable exact tests for precisely the masked averaged equation in BETA30; (v) algebraic nonsingular patch lemma and strict full-support moment consequences in BETA31.

Remaining: order3 and other odd orders archived subject to N6 (audit at n3 passes). New even-order exclusion covers every fixed rational-direction tube and all discrete mixed order4/6 groups; dense offsets outside any fixed finite set of tubes remain. No computed numeric tube widths in this round (finite exact optimization is specified, not run). Need combine with exact δ30 exceptional direction / δ31 projective offset and actual module restrictions, full planar Hall and boundary graph dynamics. Polynomial moment certificates may be targeted to rank-four even finite H and to noncircular residual rays in arbitrary H, but no full graph coverage or finite degree bound proved. Overall curved minimum remains in {3,4}. No other role or parent branch changes.
