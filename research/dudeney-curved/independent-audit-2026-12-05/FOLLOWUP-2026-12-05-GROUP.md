# Follow-up: affine relative groups and a complex straight-endpoint invariant

2026-12-05 JST. Independent audit continuation at 05e2d585d26d4c746c8624228c409a29d76081c2.
Pinned compression: 7c6333b9a859903d23d6d8aa7310a9a4ff391139.
Pinned formalization: 8509c389cb7720d36a5f81702d9fdb00ebf4b394.
This is new paper mathematics, not a Lean proof or a computational enumeration. No claim of literature priority.

## 0. Scope and principal results

Normalize T to an equilateral triangle of side 2, with a horizontal side, S to a square of side a=3^(1/4), and put h=√3=a². Work in the original model: three arbitrary closed Jordan disks, exact covers, disjoint ambient interiors, arbitrary plane isometries. Gauge the target by g_0^(-1), so the three relative piece motions are id, r=g_0^(-1)g_1, s=g_0^(-1)g_2. Write G=<r,s> for their affine isometry group, H for its linear image. Positive order means the actual positive Jordan boundary order, not an orientation of an endpoint chord. The gauged target is still a square, possibly rotated or reflected.

The results below exclude:
1. Every relative group preserving a line setwise, including reflections/glides and nondiscrete groups (Section 2).
2. Every uniform-determinant system with rational relative rotation angles; also every such system with a transcendental relative rotation multiplier; more generally every algebraic system in which every conjugate of every relative rotation multiplier has modulus one (Sections 3–4). This uses neither residual saturation nor a finite angle diagram, nor the finite checker.
3. Every system for which a real coefficient field K containing h and the linear matrix entries has h not a sum of two squares in K, and the relative translation coordinates span at most one K-dimension in a suitable origin (Section 5). This allows reflections and arbitrary square orientation. In particular this covers a nontrivial rotation and a genuine reflection with rational linear angles in the T frame.
4. For general uniform determinant systems the new invariant and projected radial moments force both the square's complex edge vector and the second relative generator's translation to lie in a specific field. For mixed systems there are new rank constraints even when the translation span has dimension two (Sections 4–5).

None of these assertions gives the full three-piece impossibility for every mixed/unbounded relative group. All are direct conditional exclusions under the unchanged Jordan/reflection model. No smoothness, rectifiability, zero boundary area or generic position is added.

## 1. Two supplies independent of residual saturation

### 1.1 Invariant integrals for arbitrary Jordan pieces

Use R2 §§1.2–1.4 (two-crosscut extraction and weighted area), as also used in NEW-PROOFS.md §B. For each piece P_i use w_i=1_int(P_i)+(1/2)1_boundary(P_i). In either placement the sum is the indicator of the target a.e.: ordinary interior seam points have two boundary owners; the only exceptions are the outer polygon and finitely many triple sites. This remains valid for positive-area Jordan boundaries. The sum is transported by the actual piece isometries. Consequently for every measurable G-invariant f integrable on the two compact targets, integral_T f=integral_S f (here and below S denotes the gauged square). In particular the distributions of every invariant distance or coordinate agree under normalized area.

If G is a discrete subgroup of the Euclidean isometry group, there is a stronger pointwise-orbit identity a.e.:

    sum_(g∈G) 1_T(gx) = sum_(g∈G) 1_S(gx).                 (O)

Indeed periodize the weighted piece sums and reindex each summand by its relative piece motion. The a.e. exceptional set remains null under a countable union; G is finitely generated. Each sum is locally finite: for x in a fixed compact disk and gx in the compact target, the linear part is in compact O(2), and gp for a fixed p is bounded. Such isometries lie in a compact subset of the isometry group. A discrete subgroup meets a compact set finitely (otherwise differences of convergent distinct elements approach identity). This also shows finite point stabilizers. No periodization is asserted for a nondiscrete group.

**Orbit angle lemma.** For discrete G all three T vertices lie in the same G-orbit. At a point p in an orbit containing a T tip, take a small circle about p. Only finitely many g contribute locally to (O), and their circular sector lengths are the target wedge angles at gp: 0, 2π, π, π/3 (T tip), or π/2 (S tip). Choose the radius sufficiently small for this finite collection, and one on which the a.e. equality integrates (polar Fubini). Each physical point in the orbit has exactly |Stab(p)| preimages among g. Divide the equal sums by this positive finite number and reduce modulo π. If the orbit contains m distinct T tips and n distinct S tips, then 2m-3n=0 mod 6. Since 1≤m≤3, m=3; also n is even. This is not a claim that the angular point periodization works for a dense group.

### 1.2 Straight-segment cancellation principle

Use R2 §2 finite selected maximal straight skeleton, its closure under positive-length overlaps, and actual positive orientation (R2 §2.3). This supply does not need R4's finite residual theorem. All exterior intervals are selected; every selected internal interval has another selected owner on its open shared part. Subdivide the finitely many selected intervals at the finitely many true junctions and overlap endpoints, separately in each placement. Each physical internal atom is paired with the oppositely traversed atom of the other owner. The selected family is defined intrinsically and transported by the original motions.

Let J(p,q), p≠q, be a possibly discontinuous function on actual directed nondegenerate straight intervals, with values in an abelian group, satisfying:
- J(q,p)=-J(p,q);
- J(p,r)=J(p,q)+J(q,r) for q between p,r on a line;
- J(gp,gq)=det(g) J(p,q) for g∈G (multiplication by ±1 in the abelian group).

Then sum of J on the positively directed exterior sides of T equals that on S. Indeed sum over the selected intrinsic intervals in each placement; orientation reversal of a piece exactly cancels the factor det(g). Regroup the finite atom sums: internal twins cancel and exterior subintervals telescope to the full sides. No integration of a wild boundary, no curved arc length, and no treatment of a chord as a physical seam are needed.

One instance is the signed direction-orbit length invariant of R5 §8. In the action of H×{±1} on directed unit rays, (A,e)u=eAu with character det(A)e, every non-killed orbit has a well-defined ±1 sign function. Irrationality of 2/a implies integer sign sums on T and S vanish separately. The odd number of T sides forces a killed T orbit: H contains a half-turn, or an orientation-reversing linear map fixing a T side direction. In particular uniform determinant and no half-turn is impossible. This is the only use of the old direction invariant below; it is independent of finite saturation, Half/Anchor/Connected and the finite claim.

A second instance, useful for subsequent work, is the affine flag endpoint invariant. For pure orientation-preserving G take the free abelian group on G-orbits of (point p, unoriented supporting line L containing p), and put J(p,q)=[q,L]-[p,L]. For general G take the signed orbit group with [gp,gL]=det(g)[p,L]. These are additive under subdivision and obey the cancellation principle. This is stronger than identifying coordinates or just ray directions, and remains defined for dense G. The quadratic invariant below is an explicit scalar evaluation of this endpoint principle. In the signed quotient one must retain the sign relations (and possible 2-torsion); no arbitrary assumption of free basis for reflection-fixed flags.

## 2. Every line-preserving relative group is impossible

Suppose G preserves some affine line L setwise. Choose orthonormal longitudinal and transverse coordinates so L={y=0}. Each element is (x,y)↦(ε x+t, η y), ε,η∈{±1}. The function |y| is G-invariant. Use its entire distribution, not just the second moment.

If G is discrete, the orbit angle lemma forces the three T tips to have identical |y|. Three noncollinear vertices with this property have two on one line y=d (or -d) and the third on the opposite line; d>0. Thus L is parallel to a T side and halfway between that side and the opposite tip. The common height of T is h; d=h/2. The density of signed transverse coordinate of a uniform point of T is linear decreasing from 2/h at the base to 0 at the tip. Folding about the midpoint gives the uniform density 2/h on [0,h/2].

For S, if the transverse direction is not parallel to an edge, the signed coordinate is a sum of two nondegenerate independent uniform interval variables; its density is continuous (a trapezoid or tent). Its folded density is continuous at every positive coordinate, including its outer support endpoint, so cannot be the just-derived uniform density with a jump there. If the direction is parallel to an edge, signed coordinate is uniform on an interval of length a. Its folded density is uniform on [0,A] only if the interval is centered at 0 (A=a/2) or has 0 as an endpoint (A=a). To see this, an interval avoiding 0 has a positive gap, and an asymmetric interval straddling 0 has two preimages on the near part and one on the far part. Neither a/2 nor a equals h/2, since a²=h, 1<a<2. Contradiction.

If G is nondiscrete, its two longitudinal generators must both have ε=+1. Indeed a group of line isometries generated by at most two elements, one a reflection, is discrete: a reflection and a translation generate a cyclic translation subgroup plus a reflection; two reflections generate the cyclic subgroup of their product plus a reflection. The same holds if a generator is identity. The transverse sign is only a finite extra factor, so discreteness of the longitudinal image implies discreteness of G. Thus the linear group of a nondiscrete line-preserving G is either identity only or identity plus reflection parallel to L.

If all transverse signs are +1, y itself is invariant. The uniform T has variance 1/6 in every unit direction, S variance h/12, unequal. This uses isotropic covariance by rotational symmetry; the values follow from NEW-PROOFS.md §B (mean squared centered radius is 1/3 and h/6 respectively).

Otherwise H has a reflection parallel to L and no half-turn. The direction invariant in §1.2 forces L parallel to a T side. Choose transverse coordinate with base at b and apex at b+h. The signed T density is f(y)=2(b+h-y)/h² on (b,b+h), zero outside. Fold about 0.
- If b≠0, the folded density at the positive coordinate |b| has a nonzero jump (the base has density 2/h, while the apex has zero density even if its folded position coincides). A non-axis square projection has continuous density at positive coordinates and is impossible. An axis square has a piecewise constant folded density. The folded T density can be piecewise constant only if b=-h/2: on any interval with exactly one preimage the slope has nonzero magnitude 2/h²; if the support straddles 0, the two slopes cancel only on their common range, with a nonempty one-preimage range unless the endpoint absolute values are equal. At b=-h/2 the uniform-support contradiction above applies.
- If b=0, the T folded support endpoint is h, and its centroid distance from L is h/3. Let c be the absolute transverse coordinate of the S centroid. Equality of second moments of |y| gives c² = 1/6+(h/3)²-h/12 = (6-h)/12. The S transverse halfwidth is at most a/√2=√(h/2). Hence its outer folded support endpoint is at most c+√(h/2)<2/3+1=5/3<h. Contradiction. The strict bounds follow from h>2/3, h<2 and h>5/3.

This completes the line-preserving exclusion in all affine sign cases. It uses the two-generator bound essentially for the nondiscrete case, and only §1.2's original direction condition there. The discrete case needs no straight skeleton.

## 3. Complex quadratic endpoint invariant

This section introduces a new residual-free obstruction for uniform determinant signs (after the relative gauge all g∈G preserve orientation). If H is trivial, or has no half-turn, §1.2 already excludes it. Otherwise select one nonidentity linear rotation among the two generators, translate the complex coordinate origin to its unique fixed point, and relabel so

    r(z)=λ z,   s(z)=μ z+b,    |λ|=|μ|=1.

The T horizontal side vector remains 2 after this translation. The case μ=1 is allowed. Let E be any subfield of C containing i,h,λ,μ; their inverses automatically belong. Every relative element g(z)=ν z+t has ν∈E, t∈bE, by composition and inversion. This crucial one-dimensional bound over E holds because there are at most two relative generators and one has been centered. It does not assume the translation subgroup is discrete or rank one over Z.

For any E-linear map P:C→E annihilating b, define for a point p on an unoriented line L

    F(p,L)=P(p)^2/u^2,    u a complex unit direction of L.

This does not depend on the sign of u. Under g, P(gp)=νP(p) and the direction becomes ±νu; hence F(gp,gL)=F(p,L). Define J(p,q)=F(q,L)-F(p,L). It obeys §1.2, even when P is discontinuous. Notice the denominator is the ORIGINAL unit direction. We never require all points of the line to project to a collinear set. The difference of two endpoint evaluations is additive for arbitrary subdivisions by construction.

Compute the exterior sum for a positively oriented regular n-gon, n=3 or 4. Let v=L_0 u_0 be one directed side vector, c its centroid, r_j the ratios of all unit side directions to u_0 (the n-th roots of unity), and k_n=1/(2tan(π/n)). These constants and i belong to E (k_3=1/(2h), k_4=1/2). For endpoints p_j,q_j of side j its midpoint is c-i k_n v r_j, and its step is v r_j. Therefore

    J(p_j,q_j)
      = [P(q_j)^2-P(p_j)^2]/(u_0 r_j)^2
      = 2P(v)P(c)/(u_0² r_j) - 2i k_n P(v)^2/u_0².

Sum over j, using sum r_j^(-1)=0:

    exterior J = -2i n k_n P(v)^2/u_0².

For T, choose v_T=2, u_T=1; the sum is -4i h P(1)^2. For S let v=a u, |u|=1, and its sum is -4i P(v)^2/u². Equality from §1.2 yields

    P(v)^2 = v² P(1)^2.                                    (Q)

For every E-linear P:C→E annihilating b, if v∉E then (Q) forces both P(1)=0 and P(v)=0: otherwise P(v)/P(1)=±v∈E. Linear functionals of the quotient C/bE separate nonzero vectors (extend a basis). Thus 1,v∈bE, impossible because they are E-linearly independent and dim_E(bE)≤1. We have proved:

**Uniform-sign field theorem.** For a hypothetical dissection with nontrivial relative rotations, the actual square edge vector v must belong to every field E as above. In particular it is impossible if E contains no element of squared complex modulus h. The theorem is independent of finite residual saturation, angle diagrams, pass control, finite enumeration, or the external polygon dissection theorem.

### 3.1 All rational relative rotation angles

Take E to be a finite cyclotomic field containing λ,μ,i,h (h=ζ_12+ζ_12^(-1)). No element of E has squared modulus h. An automorphism σ of E sending h to -h exists by extension of embeddings in a finite normal extension. It commutes with complex conjugation because the cyclotomic Galois group is abelian. If v bar(v)=h, then |σ(v)|²=-h, impossible. This is a norm obstruction, stronger than just excluding the real fourth root from a real cyclotomic field: the S orientation is arbitrary and v need not be real or a rational direction.

No line-angle classification or crystallographic restriction is needed. Even dense translation subgroups generated by finite-order rotations are covered.

### 3.2 Transcendental relative multipliers

If -1∉H, the old direction condition suffices. Otherwise choose integers n,m, not both zero, with λ^n μ^m=-1. Put d=gcd(|n|,|m|), n'=n/d,m'=m/d. Then ξ=λ^(n') μ^(m') is a root of unity since ξ^d=-1. Complete (n',m') to a determinant-one integer matrix with second row (r',s'); put z=λ^(r') μ^(s'). Its inverse gives λ=ξ^(s') z^(-m'), μ=ξ^(-r') z^(n'). Thus E can be taken E_0(z), where E_0 is finite cyclotomic containing ξ,i,h.

If one of λ,μ is transcendental, z is transcendental (and |z|=1). Suppose v=f(z)∈E_0(z) has v bar(v)=h, where f is a rational function with coefficients in E_0. Because z is transcendental, the equality is the rational function identity

    f(X) conjugate_coefficients(f)(1/X) = h.

Specialize X to a root of unity avoiding the finitely many poles of the two rational functions. The resulting value f(X) is in a finite cyclotomic field and has squared modulus h, contradicting §3.1. This excludes every uniform determinant system with a transcendental relative complex multiplier. It does not say every irrational angle has transcendental multiplier.

### 3.3 Algebraic multipliers with all conjugates of modulus one

Suppose λ,μ are algebraic and every algebraic conjugate of each has modulus one (they need not be algebraic integers or roots of unity). Take E=Q(i,h,λ,μ). An embedding σ:E→C extending h↦-h exists. It commutes with conjugation on all generators: for a multiplier λ, σ(bar λ)=σ(λ^(-1))=σ(λ)^(-1)=bar(σ(λ)), similarly for μ, and also for i,h. Consequently it commutes on E. Again v bar(v)=h is impossible. This includes all rational angles and additional algebraic unit-circle parameters.

## 4. Higher endpoint moments and a stronger necessary condition

The same straight-segment cancellation principle extends the prior common-center moment argument to an algebraically projected configuration, even though the actual affine group need not fix a point.

Let P:C→C commute with the relative linear action and annihilate all relative translation parts. For pure orientations an E-linear P as above suffices. For reflections a conjugation-commuting P also suffices when it commutes with the reflection multiplier. For an actual line with unit direction u put s_p=Re(P(p) bar u), r_p=Im(P(p) bar u). For integer k≥0 define

    F_k(p,L)= -(r_p/(2k+2)) integral_0^(s_p) (t²+r_p²)^k dt.

This is a polynomial endpoint evaluation, not an integral over a wild curve. Under u↦-u both s_p,r_p change sign and F_k is unchanged. Under a relative rotation both coordinates stay the same; under a relative reflection s_p stays and r_p changes sign, hence F_k changes by det(g). Translation parts vanish under P. Thus J_k=F_k(q,L)-F_k(p,L) obeys §1.2.

If the outer projected polygon has its edge steps unchanged (or has a fixed common positive real scaling of all its edges), it is a genuine translated copy (or similarity) of the original polygon with the same positive direction convention. On such exterior edges J_k is exactly the outward flux of the vector field z↦z |z|^(2k)/(2k+2), because outward unit normal of a CCW edge is -iu and s increases along the edge. Its divergence is |z|^(2k). By the elementary polygon divergence theorem (or direct integration by parts on triangles), exterior J_k equals the integral of |z|^(2k) over that polygon. We require this parallel-edge property only for the two exterior polygons in this calculation, not for any internal line interval.

Apply to uniform determinants. If v∈E but b∉E, 1 and b are E-linearly independent. Choose E-linear P:C→E with P(1)=1, P(b)=0. It fixes every E scalar, so T side steps and all S side steps (v times powers of i) are unchanged. Both projected polygons are translations of their original shapes; their centers may differ. Invariance for k=0,1,2 gives the equality of their radial squared-distance means and variances about the projected origin. The calculation in NEW-PROOFS.md §B gives, after equality of means,

    Var_T - Var_S = (9-5h)/45 + ((2-h)/3) d_T² > 0,

where d_T is now the distance of the projected T centroid from origin. Contradiction. If b=0 the original common-center argument already excludes it.

Thus in the uniform-sign case any putative example must satisfy BOTH v∈E and b∈E, with b≠0, for E=Q(i,h,λ,μ) (or any allowed field). Its linear group must contain -1. Combining §3.2–3.3, the remaining uniform-sign regime has algebraic multipliers, at least one having a conjugate off the unit circle. This is a concrete narrowing, not a proof of their impossibility. It is possible for an algebraic field generated by a unit-circle multiplier to contain a complex number of squared modulus h, e.g. choose a rotation with cosine a/2. So the norm argument cannot assert that all such fields omit v.

## 5. Reflections: real projection and a one-dimensional translation-span theorem

Let K⊂R be a field containing h and all entries of the relative linear matrices, and assume h is not a sum of two squares of elements of K. Sufficient example: K contained in a finite real cyclotomic field containing h, since a real embedding sending h to -h gives an immediate contradiction to such a sum of squares. More generally the condition holds whenever K(i) has no element of squared modulus h. We work with the actual coordinate frame in which T has a horizontal side; translation of its origin is harmless.

Let W⊂R be a K-linear subspace containing both coordinates of every relative translation. For each K-linear ℓ:R→K annihilating W, use the coordinatewise projection P(x+iy)=ℓ(x)+iℓ(y). It is K(i)-linear, commutes with conjugation and all relative linear parts, and kills every relative translation. For the complex F(p,L)=P(p)^2/u², rotations preserve F and reflections conjugate F (since a reflection is z↦ν bar z plus translation). Therefore Im F is det-equivariant and its endpoint difference obeys §1.2 with arbitrary reflections. The regular polygon computation from §3, taking imaginary parts, yields the following necessary identity for EVERY such ℓ:

    h ℓ(1)^2 = Re( ( (ℓ(Re v)+iℓ(Im v))/u )² ),   v=a u.    (R)

No requirement that the square direction u be in K(i).

**Rank restriction.** In V=R/W put x=[1], y=[Re v], z=[Im v]. The vectors y,z must be dependent over K. Otherwise the two independent evaluations ℓ(y),ℓ(z) range over K² (dense in R²); the right side of (R) is an indefinite nondegenerate real quadratic form (rotation by u followed by difference of two squares). Choose evaluations making it negative, impossible since the left side is nonnegative. Also x belongs to span_K(y,z): any functional killing y,z must kill x by (R). Consequently dim span{x,y,z}≤1. This holds for arbitrary dimension of W.

**Theorem.** If dim_K W≤1, no such dissection exists.

Proof: write E=K(i). By assumption v bar(v)=h implies v∉E. If W=0, x≠0 and the rank restriction puts y,z in span x, so v∈E, contradiction. Now W=K w with w≠0.

Case x≠0. Then w∉K. The rank restriction (and x in the span) gives v=U+V_0 w with U,V_0∈E, both nonzero (V_0=0 would give v∈E; U=0 would give y=z=0 in the quotient). Choose ℓ(1)=1, ℓ(w)=0. Equation (R) says Re(U²/u²)=h, equivalently Re((U bar v)²)=h² since |v|²=h. Write C=|U|², A=|V_0|², R_0=Re(U bar V_0), D_0=Im(U bar V_0), all in K. Since U bar v=C+(R_0+i D_0)w and |U bar v|²=C h, the real-square identity gives

    2 D_0² w² = C h - h².

If D_0=0 then C=h, a forbidden norm from E. Otherwise w²∈K. But norm of v gives h=C+2R_0 w+A w², so R_0=0 (w∉K). Now h=C+A w²>C while the displayed equation requires C≥h. Contradiction.

Case x=0. Then W=K because dim W=1 and 1∈W. The rank restriction and v∉E imply v=U+V_0 t with U,V_0∈E, V_0≠0, t∈R\K. Choose ℓ(t)=1, ℓ(W)=0. Equation (R) gives Re(V_0²/u²)=0, hence Re((V_0 bar v)²)=0. Write V_0 bar v=C_0+|V_0|² t+i D_0 with C_0,D_0∈K. Then (C_0+|V_0|² t)²=D_0². The two real roots force t∈K, contradiction. This completes the theorem.

Application: for a nonidentity relative rotation r choose origin at its center, and write the other relative generator as s(z)=μ bar z+b. All translation coordinates of the group lie in W=span_K(Re b,Im b), since the matrices are over K. Thus dim W≤2 automatically. If s is a genuine reflection, s²=id, so b lies in the (-1)-eigenspace of its linear reflection (the line normal to its axis); this eigenspace is spanned by a K-vector because the matrix is over K. Both coordinates of b are then proportional over K and dim W≤1. The theorem excludes this case whenever K has the norm obstruction, in particular for rational angles of the relative linear maps in the T frame. It also excludes glides with translation vector having K-proportional coordinates relative to the rotation center. The condition is about the relative affine isometries, not merely about which original piece motion reverses orientation.

When W has dimension two, (R) still imposes the rank restriction. If u∈K(i), then P(v)=u ℓ(a) and (R) becomes ℓ(a)²=h ℓ(1)². Since a∉K (otherwise h=a² a forbidden norm), every ℓ annihilating W kills both 1,a. Hence W=span_K{1,a} in that case. This necessary restriction does not rule out the two-dimensional translation-span case: for example the abstract affine parameters r a quarter-turn, s(z)=bar z+(1+i a) have W of that form over K=Q(h). This is not a realized dissection. The endpoint invariant vanishes on both exterior scales for every ℓ killing W in that example; more information than this family alone is necessary. If the second relative generator has identity linear part instead of a nontrivial rotation, a different origin/translation-span analysis may be needed (line-preserving cases are already excluded in §2).

## 6. Limits and relationship to the original proof

All proofs in §§2–5 use actual selected straight intervals or the elementary weighted area identity. In particular no first-exit direction is equated to a chord, no residual point orbit is required to be finite, no finite angle graph or model is constructed, and no curve is approximated. The underlying R2 topology/positive order and finite selected-skeleton lemmas remain prerequisites; the result does not eliminate those prerequisites. The prior common-center exclusion follows also from §4 with P identity when translations vanish.

The unexcluded regimes include mixed relative signs with two independent translation coordinates and no invariant line, and uniform signs with algebraic non-unitary-conjugate multipliers satisfying the field memberships in §4. The full theorem is not proved anew. The existing R4/R5/R3 combined route remains untouched. See FOLLOWUP-2026-12-05-FLOW.md for a separate analytic reduction of its metric condition. Neither paper result has been formalized in Lean in this turn.
