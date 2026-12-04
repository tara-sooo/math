# γ round 10 — actual small-field and integer anchors for the infinite preserving branch; four square classes for mixed noncircularity

2026-12-04 JST. Ordinary mathematical proofs, one exact integer enumeration (384 cases), new results pending independent audit and Lean verification. No full three-piece impossibility.

Plan: https://github.com/tara-sooo/math/blob/9f5bff4f438697d285e0332874b411fe800a19af/research/dudeney-curved/round-10-synthesis.md (§§5–10), blob 53ee8289ff5ac30cec53bf61abf9da86e6f724a4.
Previous γ: https://github.com/tara-sooo/math/blob/2c469e351ff6b11ac4cd0609fd99988828698763/research/dudeney-curved/gamma/round-09.md (blob 5c60952fbf0c727a43e5f1ed7efaff2560270d95; current branch read confirmed).
Continue existing research/dudeney-curved-gamma, only own round-10.md.

## Results

G37 — central Q6/Q7a audit passes. The all-preserving complex structure genuinely excludes rank-two indefinite defect form, with no field-incompatibility assumption; D=Q=0, hence every recurrent component is circular. Q7b actual boundary cap follows from fixed center and actual boundary endpoint (positive radius). δ49–50 smaller-field use is consistent: both physical normals are variable, not erroneously fixed in mirror axes. Finite global H archived per δ50. No independent re-proof of the entire local coefficient surface construction in this report.

G38 — new direct exterior invariant theorem for ALL remaining same-sign (preserving) infinite groups. Write H⊂SO(2), K0=Q(H)=Q(ζ,η), F0=K0∩R, V actual pure translation subgroup, U=span_Q V. The two relative rotations are algebraic by K3/G16; H=〈ρ,τ〉 with ρ infinite order, τ primitive root of even finite order N. Then
    i, ω, h ∈ K0,    K0=F0(i),    K_lin=F0,
    U=K0
in physical triangle-side axes centered at one rotation (and U unchanged by origin translation). Here h=√3, ω=e^(2πi/3), K_lin=Q(h,entries of relative linear maps). Actual h3 offset b and BOTH actual square edge vectors belong to K0. If a triangle and square direction orbit is shared, a=3^(1/4) itself belongs to F0. If ω∉H, the actual T centroid also belongs to K0 in that centered frame. This strengthens G11/K3: no enlargement by i or ω is needed or permitted as a way to pass the field condition. In particular every actual preserving group whose SMALL rotation field lacks i, ω or h is impossible, even when enlarged field satisfies h=sum of squares.

Critical new actual argument: when quarter-turn not in H, G23 (exact half-turn flag/line lemma, not a finite-order theorem) provides 2D,Z2∈V with det(2D,Z2)=4h, norm²(2D)=4h. Thus Z2/(2D)∈K0 has imaginary part 1 and conjugation gives i∈K0. In all-aligned ω,i∈H case, after G11's tensor argument gives a∈K0, a NEW coarsening of the extracted group ring by Q[1] forces 1∈U: T half-edge factor vanishes, S two difference factors cannot vanish unless [1]=0. No loss from using this quotient AFTER invariant extraction; it need not be an H-invariant quotient before extraction. Consequently U=K0 even in this previously unanchored case.

G39 — E7 preserving rows1/3 and broader torsion-degree exclusion. If torsion order N of H is even, L0=Q(ξ_lcm(N,12))⊂K0, and
    [K0:L0] is positive EVEN,
    [K0:Q] divisible by 2 φ(lcm(N,12)).
This uses δ44 on F0 and the small-field theorem, rather than the enlarged degree of G16. For H=±ζ^Z (all preserving E7 rows1/3), c=Re ζ, s=Im ζ:
    F0=Q(c), h∈Q(c), s∈Q(c), 1−c²∈Q(c)²,
    [Q(ζ):Q] divisible by 8.
The entire family c=λ a, λ nonzero rational with odd numerator in lowest terms and |λ|a<1, is excluded for H=±ζ^Z. In particular the exact δ22 partial angular countermodel (trace ζ+ζ^-1=a, λ=1/2) cannot extend to a T/S dissection with those motions, in ANY polygon poses or offset scale. Its angular model remains correct; it lacks the new small-field condition i∈Q(ζ). The result also applies to other same-sign configurations with this rotation field, not just E7. No elimination of all degree≥8 fields.

G40 — actual integer anchors for preserving infinite groups. If ω∉H, choose an appropriate T side horizontal; then actual 2∈V (not merely U). If ω∈H and T orbit unmatched, actual 12∈V by the R9 G36 finite enumeration, which only uses actual centered third roots and half-turn, so extends to infinite H. If i∈H and S orbit unmatched, NEW exact 24 permutations × 16 signs enumeration forces 4D,4iD∈V for an actual square chord D. Output histogram of Gaussian-lattice horizontal step: 1 in 252 cases, 2 in 96 cases, 4 in 36 cases; lcm4. Code and executed result in §4.3. If i∉H, retain G23's actual doubled anchor and determinant, enough for G38. All use actual affine torsion lifts by choosing center of a primitive torsion rotation; no assumption that arbitrary linear group elements fix a common center.

For preserving E7 rows1/3 with actual module V=d(1−ζ) Z[ζ,ζ^-1] in physical axes, actual 2∈V and G23 give exact necessary integer parameters:
    d=2/((1−ζ) f), D=g/f, Z2=2k/f,
    f,g,k∈Z[ζ,ζ^-1], f,g nonzero,
    |g|²=h|f|², Im(k/g)=1.
No uniform denominator bound; unlike mere rational span conditions these use the actual Laurent ring. They also cover the remaining allowed E7 fields after G39.

G41 — mixed infinite noncircular branch: new explicit square-class criterion. In aligned physical T-side axes, H_+=〈ζ〉, ζ=c+i s infinite order, K=Q(h,c,s)=Q(c,s) (h∈Q(c) by δ39). If ANY noncircular recurrent component exists, at least one of the following FOUR real numbers MUST be a square in K:
    h, h/2, h(1+c)/2, h(1−s)/2.
This follows from δ51's actual exceptional square directions and δ44's actual projective square chord theorem, by reduction of reflection multiplier i^j ζ^k modulo squares. For the disconnected/reflection alternative, the four tests exactly characterize existence of a K-valued chord of norm² h on one of the exceptional reflection directions, considered purely algebraically (not sufficiency for actual normal graph or dissection). If none square, D=0 is not asserted merely from this criterion, but ALL recurrent supports must be circular; no noncircular component possible. Explicit infinite compatible-angle class with all four tests failing:
    z=√(h−1), t=λ z, λ any nonzero EVEN INTEGER,
    c=(1−t²)/(1+t²), s=2t/(1+t²),
    K=Q(h,z).
These angles are infinite order, h∈Q(c), satisfy h=1+z² and block all negative-h real embeddings (so pass the δ44/δ45 field tests). Nevertheless all four square classes fail by quadratic norm and mod8 argument. Therefore for EVERY such rotation angle and all allowed mixed mirror offsets/poses, any actual solution would have only circular recurrent components. This is a whole infinite algebraic parameter class forced circular, not an exclusion of its circular case or a feasible example.

No full preserving/circular impossibility yet; no mixed N1,2/N3 complete elimination. Main new restrictions are independent of boundary regularity, with explicit inherited dependency on δ44/δ51 where used. No use of already closed finite-order families as new results.

## 1. Setup and audit of new integrated structural results (G37)

T equilateral side2, S square side a=3^(1/4), h=a²=√3. Three closed Jordan disks, exact covers and disjoint interiors both placements, arbitrary rigid isometries. I1 equal area even positive-area boundaries, I2 one distinct T corner per piece. Normalize h1=id, h2 nonidentity preserving rotation, h3 preserving or reversing. Center h2 by translating common coordinates, so h2(z)=ζ z, h3(z)=η z+b or m conj(z)+b, b≠0 by common fixed-point exclusion I4. G actual affine group, H its linear image, V actual pure translations, U=span_Q V, N=closure V. Distinguish these and complex/real coefficient fields. For actual solutions N=R² by previous results, but none of the exterior anchors below use density as a replacement for V.

Read δ R9 actual §3–6 at 702d360d3b9b874a1329d78c265b706e43ae42c0:
https://github.com/tara-sooo/math/blob/702d360d3b9b874a1329d78c265b706e43ae42c0/research/dudeney-curved/delta/round-09.md .
Read α R9 A39/A40 at ff963363327d3b112a38b617fbfdee947c66785a:
https://github.com/tara-sooo/math/blob/ff963363327d3b112a38b617fbfdee947c66785a/research/dudeney-curved/alpha/round-09.md .
Use integrated finite material L6, signed displacement/area δ29 and δ49, even-rank and rank-two splitting δ47–48, δ44 full coefficient-field theorem (audited independently in R9 by α/δ), actual affine boundary tracking A39 and zero-defect circularity δ52. No new independent derivation of local coefficient PL duality or all historical finite material hypotheses here.

δ49: over any real field F containing motion entries and h, both exterior normals p,q variable in homogeneous transport system. Actual p,q nonzero, so by scalar extension and finite-dimensional linear equations there is F-valued assignment with both nonzero. Scalar equations rational and independent of normals/core, projection onto sizes contains actual (2,a) with irrational ratio, so full rank2. Choose rational length assignments for sizes (1,0),(0,1). At fixed normal assignment, let C_size columns c_T,c_S of noncore closure defect and D(w) core defect. For every F or real signed solution satisfying C_size z+D(w)=0, z=(b_T,s_S), the identity
    Q(w)=B(z), B(z)=h||p||² b_T²/4−||q||² s_S²
holds. This B is a nondegenerate indefinite binary quadratic form; actual polygon pose normals need NOT be field-valued. This is a signed virtual path identity, not actual geometric deformation of Jordan disks.

Q6 independent algebra check:
- rank C_size=2: eliminate z for every w to get Q=B∘(−C_size^-1 D), rank≤2, if rank2 then D rank2 and quotient signature(1,1). Rank1 Q impossible by δ47 even rank.
- rank C_size=0: w=0 and arbitrary z, contradiction B not zero.
- rank C_size=1: choose nonzero u in kernel. w=0 forces B(u)=0; since B nondegenerate binary, polar-orthogonal complement of u is its own line. If D(w) in image C_size, solve z and vary z+tu, area identity forces polar B(z,u)=0 hence z∈ker C_size and D(w)=0. Thus image D intersects image C_size trivially; rank D≤1. On ker D, Q=0 by z=0, so if rankD1, Q=ℓ L for linear ℓ defining ker D and linear L, by polynomial coefficients. Rank≤2, rank2 split and D kills radical. If D=0, Q=0. Case rank C_size2 rank Q2 also radQ=kerD. This verifies new localization without assuming B anisotropic or actual sizes belong to F.

Q7a: when all relative motions preserve orientation, all incidence transport matrices commute with J quarter-turn. Componentwise/global w↦Jw preserves W, Q(Jw)=Q(w) (each term a determinant and det J=1), D(Jw)=J D(w). If D≠0 then rankD2 because real J has no invariant real line. Rank C_size1 impossible; rank C_size2 gives rankQ2 signature(1,1). But J descends to radical quotient by Q invariance, J²=−I. For any nonisotropic v there, v,Jv independent, have same nonzero quadratic value and polar orthogonal: B_Q(Jv,J²v)=B_Q(v,Jv) implies −B_Q(Jv,v)=B_Q(v,Jv). In a two-dimensional real space this contradicts indefinite signature. Thus D=0, Q=0. This argument works over field F or real scalar extension and uses no norm-incompatibility assumption. δ52 then says all recurrent components have common affine center and are finite circular arcs (not full circles). For Q7b, A39 actually tracks boundary endpoint, band attachment sign −det M, boundary holonomy preserving and fixes tracked endpoint. In a common-center circular component the endpoint has positive radius, hence boundary map fixes both endpoint and center and is identity. Capping all boundaries is valid for actual affine representation. For rank-zero preserving infinite H_C, A40 formula now g=1 (torus); rank-zero mixed infinite H_C g=2 (Klein bottle). This is a surface type of material graph, not original physical planar seam graph, and neither capped presentation by itself implies no actual ray.

δ50 uses δ49 in mirror eigenaxes (A3=C), F_rot=Q(h,c,s) totally real for finite ζ, choosing p,q variable over that field, so a negative-h embedding gives nonsquare h||p||²/||q||² and D=0. Identity-linear formal closed walk w/ arbitrary transported vector produces balanced flow, dot telescope v·t=−b·A3 D(w)=0 ⇒ affine holonomy injects into finite H. A simple infinite recurrent ray cannot have finite root orbit. This audit confirms why one need not require the physical triangle-axis K to admit the embedding. Main prior external dependency I6/J3 (kanicoro0 v1.0.0 arbitraryScale, no new build) is used to force at least one infinite ray; do not apply polygon theorem to signed self-crossing paths. All finite H closed in integrated plan; no new finite classification attempted.

For preserving-only G38–40 below, the new exterior arithmetic itself uses only A6/J1 selected straight cancellation, A11/A12, actual group structure G6/G10/G23 and δ44 for degree obstruction. It is compatible with, but not dependent on, Q7's circularity except when interpreting E7 and remaining branch. For mixed G41 use δ51 and δ44, hence inherited finite material/topological prerequisites. No claim of independent new Lean or external theorem validation.

## 2. G38 — actual preserving small-field theorem

### 2.1 Rank-one small space and actual half-turn

For all-preserving relative motions, write h2(z)=ζ z, h3(z)=η z+b. Set
    K0=Q(ζ,η)=Q(H), F0=K0∩R.
Conjugation stabilizes K0 because unit multipliers conjugate to inverses. By earlier K3/G16, remaining infinite H is rank one with finite even torsion and all multipliers algebraic. Thus Q[ζ^±1,η^±1] is a finite-dimensional Q-domain, hence a field equal to K0. The commutator translation (ζ−1)b belongs to V and is nonzero, all affine offsets in K0 b, and U stable under that Q-algebra. Therefore
    U=K0 b, dim_K0 U=1.                             (2.1)
In fact for the following direct arithmetic one could use the larger W=K0 b without algebraicity, but equality U=W uses algebraicity. By J6, -1∈H, because the three T outward-normal orbits balance their negatives and one must be self-negative, with preserving linear transporter necessarily -I. There exists an actual half-turn P∈G with that linear part; all offsets of maps with linear -I form the same coset d_P+V, not necessarily V in the h2-centered frame. We may center P when using G23, since U,V unchanged by origin translation. More generally if τ generates torsion μ_N of H, choose an actual affine map with multiplier τ (finite order rotation about its center); center it to get actual centered lifts of ALL torsion elements. No assertion centered lifts of infinite order elements.

The physical complex field of linear entries after adjoining i is K0(i,h); physical real field K_lin=Q(h,Reζ,Imζ,Reη,Imη). We will prove K0 already contains i and h, so K_lin=F0.

### 2.2 The actual determinant anchor forces i into the SMALL field

If i∈H, trivial. Suppose i∉H. Then S has two distinct unoriented direction orbits. At most one S orbit meets T directions:
- if ω∈H, all three T directions are one orbit;
- if ω∉H, no two T directions are H-equivalent, and if two T directions meet S (whether same or perpendicular direction) their ratio ω^j (j=1,2) belongs to H times i^k; fourth power then ω^j∈H, contradiction.
Thus at least one S orbit unmatched. There are no reversing maps (all-preserving). Apply G23 (R6 §6) in the center of an actual half-turn. Its proof used exact A12 opposite-pair flag multiset with linear ±I, and exact A11 opposite-line support offsets, not finiteness of H. It gives actual square chord D and actual translations
    2D,Z2∈V, |D|²=h, Im(conj(2D) Z2)=4h.
For completeness, opposite square pair in an unmatched orbit has two terminal and two start flags; pair by preserving transporters ±I. If any translation matches, some square edge in V. If both half-turns, subtract paired endpoint sums (same halfturn coset, or centered halfturn frame) to get twice a perpendicular or parallel square edge in V. For each square normal orbit, A11 separately equates outward offsets c+,c- with negatives modulo n·V after actual centered -I alignment. Cross pairing gives a∈n·V; self pairing gives 2a∈n·V. For n=iD/a get actual Z2 with Im(conj D Z2)=2h. This proves the stated doubled anchor, valid for any preserving H with -1 and no i, including infinite.

By (2.1) both vectors are in a single K0-line, so
    Z2/(2D)∈K0,\quad Im(Z2/(2D))=1.
Subtract its complex conjugate and divide by 2 (field operation, not dividing actual V): i∈K0. This is the first key improvement over G11's enlargement by i. We do not conclude i∈H or i∈R where R=Z[ζ^±1,η^±1]. In the alternative i∈H, i∈K0 directly. Thus for all preserving groups
    i∈K0,\quad K0=F0(i).
Every real/imag part of K0 is in F0.

### 2.3 Selected endpoint and support tools, including actual triangle chord

Use A6/J1 finite selected straight material and A11/A12. For any unoriented line-direction orbit, extract each endpoint class z+U by the two aligning rotations ±r, r∈H, into e(rz)+e(−rz) in Z[C/U]. No averaging infinite group; exactly two aligners because -1∈H and rotations fixing an oriented unit vector are identity. Internal contributions cancel by opposite positive boundary traversal. A side of half-edge u in reference direction with aligned midpoint p contributes
    (e(u)−e(−u))(e(p)−e(−p)).
Notation e suppresses the coset. Group ring is a domain because C/U torsion-free additive Q-vector space and each finite support lies in a finitely generated free abelian subgroup. For unmatched S orbit, opposite-pair product
    P=(e(u)−e(−u))(e(v)−e(−v)),\quad u=a t/2,\ v=−iu
times positive centroid sum 2 terms if i∉H, 4 if i∈H. Thus some actual square chord in U (and both perpendicular vectors since we now know i∈K0). This is G11 Lemma S. A11 in U quotient, irrational 2/a, separate side-length orbit counts, additive first moment yields a∈n·U for every S normal n; for single T orbit gives h∈n·U (sum of three outward offsets h). No division in V at this step.

If ω∉H, at least two T sides unmatched, as in §2.2. In fact use ACTUAL A12, not only rationalized coset identities: each unmatched singleton T side has terminal/start flag in same actual orbit with linear ±I. On point cosets modulo V their classes are either equal or paired by the single affine involution x+V↦d_P−x+V coming from P. The two edges connect all three vertices; all three classes in one set of at most two elements, two equal. Hence an ACTUAL T edge vector lies in V. Rotate axes so that edge is horizontal (positive CCW traversal, T above), then
    2∈V,\quad 1∈U,\quad U=K0.                       (2.2)
Origin remains center of h2 if desired; no effect on V. This strengthens G11's rationalized triangle anchor and is independent of matched-square choice. If ω∈H and T orbit unmatched, Lemma T of G11 yields actual edge in U: align three T tangents with r=1,ω,ω², midpoints r o−it/h, group-ring factor (e(t)−e(−t)) times sum of signed midpoint terms. If first factor zero, t∈U; if second zero, additive first moment gives 6it/h∈U since centroid sum zero. Here i/h∈Q(ω)⊂K0, so t∈U. Choose horizontal t=1 and U=K0. We will obtain exact 12 anchor in §4.2.

### 2.4 h, ω and a (when shared) must belong to the small field

First let ω∉H, so (2.2). If at least one square direction orbit unmatched, choose D∈U=K0 with norm² h from square factor. Conjugation stability gives h=D conj D∈F0. Then ω=(-1+ih)/2∈K0. If some S orbit matched as well, its actual unit tangent is H-related to a T tangent t∈{1,ω,ω²}, and both S edge directions now in K0 because i∈K0 and ω∈K0. Since D∈K0 and D/a such a unit direction, a∈K0∩R=F0.

Remaining ω∉H case: all S directions in one matched orbit (i∈H). Use support first moment a∈n·U with n actual T unit normal in the shared orbit (align S by H if needed), U=K0 and n∈K0(ω). Thus a∈K0(ω)∩R. Since i∈K0, K0(ω)=K0(h). If h∉K0, this is a quadratic extension with nontrivial automorphism σ fixing K0 and h→−h. Since a∈K0(h), σ(a) is a complex square root of −h, i.e. ±ia. But σ fixes i; applying σ twice gives −a, impossible. Hence h∈K0, then a∈K0 as well. This avoids an enlarged field where a could have been admitted without the necessary small-field anchor.

Now let ω∈H. Since i already in K0, immediately h∈F0. If T orbit unmatched to S, choose horizontal side and U=K0 by Lemma T above; D∈U via square factor. If T orbit matched and i∉H, other S orbit unmatched gives actual D∈U. Its unit direction is H-related to 1 or i (or to powers of ω) in T-side axes, all in K0. Thus U=D K0=a K0. T single-orbit support moment gives h∈Im U=a F0, hence h/a=a∈F0, so U=K0. Both S directions have edge vectors in K0. If i∈H and all directions matched, G11 tensor applies: in Sym²_K0(C/U), extract second moments of T and S with all aligned rotations ±1 and third/quarter-turns:
    [a]²=h[1]².
If a∉K0, the equation forces both cosets zero (nonzero squares proportional would give scalar λ∈K0 with λ²=h, impossible), hence 1,a∈U contradict rank1. Therefore a∈K0, as required. This last argument does not yet anchor U; next subsection does.

### 2.5 All-aligned group-ring coarsening anchors U even when a∈K0

Assume ω,i∈H, S matched to T and axes with reference T tangent 1. From prior §2.4 a∈K0. We have full finite endpoint equality in Z[E], E=C/U, not merely its quadratic moment:
    (e(1)−e(−1)) Σ_(r∈{1,ω,ω²})
       (e(r o−i/h)−e(−r o+i/h))
    =
    (e(a/2)−e(−a/2))(e(−ia/2)−e(ia/2))
       Σ_(r∈{1,i,−1,−i}) e(r q).
Here o is T centroid, q S centroid after an actual group alignment (affine displacement vanishes modulo U); signs checked by aligning positive tangents. The factors are exactly G11 (10.1) / square factor.

Suppose [1]≠0 in E. AFTER extraction, apply the additive quotient E→E/Q[1] and induced ring map. This quotient is a Q-vector space, so its integral group ring is again a domain. It is NOT claimed to be a quotient on which H acts, and need not preserve K0-linearity. It is applied only to the already valid finite equality. Left side becomes zero because [1] killed. On right the centroid sum remains nonzero (positive integer coefficients), so a or ia maps to zero (since the quotient torsion-free). Hence [a]∈Q[1] or [ia]∈Q[1]. But E is originally a K0-vector space and [a]=a[1], [ia]=ia[1]. Neither a nor ia is rational. Thus either proportionality to [1] over Q would imply [1]=0, contradiction. Therefore 1∈U and U=K0 by rank1.

This argument is a new anchor using full group-ring expression beyond the degree-two tensor. It covers the one case in which G11 had no translation-space anchor even after proving a∈K0. It does NOT imply a∈V or actual T/S endpoint equality for each side separately in this shared orbit.

### 2.6 Unified conclusion and centroid restriction

Across all cases i,ω,h∈K0, U=K0 after choosing one physical T side horizontal. Since all T-side changes are rotations in K0 once ω∈K0, U=K0 in ANY physical T-side horizontal frame. With h2 centered b∈U by (2.1), so actual b∈K0. All actual square chords in K0: either an unmatched S orbit gives D∈U and i∈K0 gives perpendicular, or matched case gives a∈K0 and unit tangents in K0 by H alignment to T and perpendicular. Both relative affine rotations centered as chosen have coefficients in K0. The physical real field
    K_lin=Q(h,Reζ,Imζ,Reη,Imη)=F0
because h∈F0, all coordinates in F0, adjoining i recovers K0 and the real subfield is unique (K_lin real, K_lin(i)=K0).

If ω∉H, A11's exact support identity forces each T outward line to be reversed by an actual half-turn (three singleton T direction orbits, separate T/S weights by irrational side ratio). Its offset belongs to d_P+V⊂K0, since all group offsets lie in K0 in h2-centered frame. Thus each outward support c_j is half the dot product of two K0 vectors (normal n_j and offset), so c_j∈F0. Since n_j·o=c_j−1/h and two independent T normals in F0², the T centroid o has both coordinates in F0. This does not require square directions unmatched. No similar unconditional S centroid conclusion, because exact opposite support lines can be matched by translations without constraining centroid. We claim field for S chord differences, not every S vertex position.

These are direct necessary conditions for every preserving solution, no regularity or circularity hypothesis. They strengthen G11/K3's enlarged L=K0(i,ω) norm condition to equality L=K0 itself and actual offsets/chords in the small field. No claim actual U is a ring of integers, or V=K0.

## 3. G39 — torsion-degree condition and preserving E7 exclusions

Earlier G16: H generated by infinite-order ρ and primitive even-order torsion τ, actual H=〈ρ,τ〉≅Z⊕C_N. Set L0=Q(τ,i,ω)=Q(ξ_lcm(N,12)), B0=L0∩R. G38 gives L0⊂K0, B0⊂F0. B0 totally real contains h, and some real embedding σ of B0 sends h→−h. δ44 requires h sum of two F0-squares (F0=K_lin), so no such embedding extends to real F0. If [F0:B0] odd, use primitive element minimal polynomial (finite number fields, characteristic0), transform by σ; odd-degree real polynomial has a real root, producing a real extension. Contradiction. Therefore [F0:B0] positive even. Since K0=F0(i) and L0=B0(i),
    [K0:L0]=[F0:B0]∈2 Z_{>0}.
Hence
    [K0:Q] ∈ 2 φ(lcm(N,12)) Z_{>0}.                 (3.1)
This is a degree condition on SMALL rotation field, not on its enlargement. For infinite algebraic ρ field generated by ρ and τ, the restriction holds even if ρ's individual field is smaller; do not claim [Q(ρ):Q] itself satisfies (3.1) for arbitrary τ.

### 3.1 E7 preserving group and cosine consequences

Read δ R4 δ20 and δ22 at 7a4425e92067127a8643a79ead60a16546585385:
https://github.com/tara-sooo/math/blob/7a4425e92067127a8643a79ead60a16546585385/research/dudeney-curved/delta/round-04.md .
For preserving E7 rows1/3, exact affine group in center similarity coordinates is generated by R(z)=ζ z and P(z)=1−z with ζ infinite order, linear H=±ζ^Z, V=(1−ζ)Z[ζ,ζ^-1]. In physical coordinates after similarity by complex d≠0 (and translation), V=d(1−ζ)Z[ζ,ζ^-1]. The coordinate normalization is used only for center group; outer side lengths remain physical 2,a in our T axes. Since H has torsion order2, K0=Q(ζ). Write c=Reζ=(ζ+ζ^-1)/2, s=Imζ. Then [Q(ζ):Q(c)]=2 (quadratic equation X²−2cX+1, ζ nonreal, Q(c) real), so F0=Q(c). G38 requires
    h∈Q(c), i∈Q(ζ), s∈Q(c), 1−c²=s²∈Q(c)².       (3.2)
Equivalence i∈Q(ζ) iff s∈Q(c): if i present, s=(ζ−c)/i real in field; if s∈Q(c) nonzero, i=(ζ−c)/s. Moreover (3.1) gives [Q(ζ):Q] divisible by8. Every real embedding of Q(c) sends c to a value in [−1,1] because s belongs to same field and c²+s²=1, in fact strictly inside by injectivity and s≠0. No real embedding of Q(c) can send h negative by δ44. Thus every embedding sending h negative must give nonreal c (not merely real c outside [−1,1]). These constraints also apply to arbitrary preserving group H=±ζ^Z, not only E7.

### 3.2 Explicit excluded algebraic family and δ22 model

Let c=λ a where λ=p/q nonzero rational in lowest terms, q>0, p odd, |λ|a<1. Let ζ=c+i s on the unit circle with s nonzero. Infinite order: trace 2c has nonreal algebraic conjugates because a has minimal polynomial X^4−3 with nonreal roots; any root-of-unity trace has only real conjugates. Q(c)=Q(a), quadratic extension of Q(h) (a²=h, degree4 by Eisenstein). To satisfy (3.2), s²=1−λ²h must be square in Q(a). An element x+y a with x,y∈Q(h) has square in Q(h) only if xy=0 (coefficient 2xy of a must vanish). Thus either
    1−λ² h is square in Q(h), or
    (1−λ² h)/h is square in Q(h).
The rational norm of first quantity is 1−3λ^4>0 (physical |λ|a<1 gives 3λ^4<1). In the second case the norm is (1−3λ^4)/(−3)<0, impossible for a square. In the first case norm must be a rational square, so q^4−3p^4 a square integer (multiply by q^4). Mod16, p odd gives p^4=1; q^4 is 0 or1. The difference is 13 or14 mod16, neither square (squares residues0,1,4,9). Contradiction. Thus i∉Q(ζ) for this whole family, excluding every preserving dissection with H=±ζ^Z.

In particular δ22's exact partial angular system uses ζ+ζ^-1=a, c=a/2 (λ=1/2). It passes h sum of squares in real Q(a) because h=a²; the signed circular-arc matches and infinite simple contact path of δ22 remain valid. But its actual group is row1 H=±ζ^Z, V as above, and i∉Q(ζ), so it CANNOT be completed to a genuine triangle/square three-piece dissection at those relative multipliers, any offsets or scale. This is a direct exclusion of an explicit field-compatible algebraic rotation class, not merely noting its lack of prior complete geometry. It does not contradict the intended partial countermodel to angular-only arguments. Row3 same group likewise excluded for that trace. Other E7 angles may satisfy (3.2); no claim all rational λ or all compatible fields fail. If extra torsion beyond ±1 is present, the larger K0 may contain i and invalidate this particular family argument; stated H scope essential.

## 4. G40 — actual integer anchors for preserving infinite groups

### 4.1 Actual 2 anchor and G23 determinant

From §2.3, when ω∉H actual 2∈V in appropriate physical T-side frame, regardless of S shared direction. If i∉H, G23's doubled square edge and actual determinant always apply by §2.2:
    2D,Z2∈V,\quad |D|²=h,\quad det(2D,Z2)=4h.
We use Z2/(2D) to obtain i in K0, not in actual R. Even after i∈K0, i need not multiply actual V into V when i∉H. Do not claim both perpendicular doubled chords in V in this subcase. If all T directions one orbit and T matched, the above real 2 anchor may be unavailable. We distinguish actual V from U throughout.

### 4.2 Transfer of R9 G36 12 anchor

If ω∈H and T orbit unmatched, choose origin at center of actual rotation with primitive torsion multiplier τ (N even divisible3). Then actual centered rotations ±1,ω,ω² available. Align the three T sides to positive horizontal tangent 1 using r_j=1,ω,ω². With centroid o, terminal/start endpoints Y_j=r_j o−i/h+1, X_j=r_j o−i/h−1. Exact A12 gives permutation π and signs ε_j± such that
    (r_j−ε_j r_π(j)) o+(1+ε_j)+(ε_j−1)i/h∈V.
No reversing aligner; after aligning directions all actual transports ±I with offsets in V in this frame. V stable under R3=Z[ω]. Thus exactly the 48 patterns of G36 R9 §4.2, no finite-global-order assumption. Its actual integer enumeration computed generator step of the eliminated R3 submodule 2,4,6 (hist 36,1,11), lcm12. Therefore actual 12∈V. No new replay of that enumeration this round; prior actual code/output read at R9 pin, formula independent of H order. Even in mixed finite original proof used no other rotation than centered third roots and half-turn for this enumeration. Translation of origin does not alter V. If T orbit matched, A12 cannot isolate its end/start multiset and 12 not asserted.

### 4.3 New quarter-turn unmatched square enumeration

Suppose i∈H and S orbit unmatched to T. Choose center of actual primitive torsion rotation as origin, so ±I,±i actual centered. Write actual reference positive S tangent t, full edge D=a t, centroid q. Align all four S sides to t by rotations r_j=1,i,−1,−i. Terminal/start endpoints:
    Y_j=r_j q−iD/2+D/2,\quad X_j=r_j q−iD/2−D/2.
Exact A12 gives equality of four terminal and four start FLAG orbit multisets; all preserving. Thus permutation π of four indices and signs ε_j±1 satisfy
    d_j q+v_j D∈V,\quad
    d_j=r_j−ε_j r_π(j),\quad
    v_j=1 if ε_j=+1, v_j=−i if ε_j=−1.              (4.1)
These are necessary point equations of actual affine transports with linear ±I, not converse sufficient for actual flag matches. Since i∈H, V is Z[i]-module. For each d_j=0, obtain v_j D∈V. For each j<k, eliminate q to get
    (d_k v_j−d_j v_k) D∈V.
Let J0 be Gaussian ideal generated by these coefficients (possibly some zero). Then J0 D⊂V, actual membership (no division). To compute universal real positive step of J0, represent Gaussian integer as pair (u,v) with usual multiplication, include each generator and its i multiple as Z² columns. For rank2 column lattice, index I=gcd 2×2 determinants and vertical projection gZ where g=gcd second coordinates; horizontal real generator I/g (as proved R9 by integer lattice index, since basis horizontal generator + vector of minimal second coordinate). This is exact finite enumeration of 4! permutations × 2^4 signs.

Actually executed this dependency-free JavaScript during this round (all integers small, no floating evaluation of angles or coordinates):

    const R=[[1,0],[0,1],[-1,0],[0,-1]];
    const mul=(a,b)=>[
      a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
    ];
    const sub=(a,b)=>a.map((x,i)=>x-b[i]);
    const sc=(a,k)=>a.map(x=>x*k);
    const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
    const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
    const lcm=(a,b)=>a/gcd(a,b)*b;
    function perms(xs){
      if(!xs.length)return [[]];
      return xs.flatMap(x=>perms(xs.filter(y=>y!==x))
                                      .map(p=>[x,...p]));
    }
    let hist={},L=1,zero=[];
    for(const p of perms([0,1,2,3]))
      for(let mask=0;mask<16;mask++){
        let e=R.map((_,j)=>(mask>>j&1)?-1:1);
        let d=e.map((s,j)=>sub(R[j],sc(R[p[j]],s)));
        let v=e.map(s=>s===1?[1,0]:[0,-1]);
        let w=[];
        for(let j=0;j<4;j++){
          if(d[j].every(x=>x===0))w.push(v[j]);
          for(let k=j+1;k<4;k++)
            w.push(sub(mul(d[k],v[j]),mul(d[j],v[k])));
        }
        let cols=w.flatMap(x=>[x,mul(R[1],x)]);
        let g=0,I=0;
        for(let j=0;j<cols.length;j++){
          g=gcd(g,cols[j][1]);
          for(let k=j+1;k<cols.length;k++)
            I=gcd(I,det(cols[j],cols[k]));
        }
        if(!g||!I){zero.push({p,e});continue}
        let step=I/g;
        hist[step]=(hist[step]||0)+1;
        L=lcm(L,step);
      }
    console.log(JSON.stringify({hist,L,zero}));

Actual output:
    {"hist":{"1":252,"2":96,"4":36},"L":4,"zero":[]}

All 384 patterns give rank2, total histogram 252+96+36=384. Since horizontal step is 1,2 or4, their common multiple 4 belongs to every eliminated Gaussian ideal J0. Thus
    4D∈V,\quad 4iD∈V.                               (4.2)
The perpendicular membership uses actual i in H, not merely K0. This is stronger than rational-span square chord anchor for the merged square orbit; no claim 4 optimal for the full actual V (eliminated submodule only), or every enumerated pattern realizable. It requires unmatched S orbit and all-preserving; not a statement about shared orbit or reversing stabilizers. It can also apply to a purely formal preserving finite group with actual quarter-turn, but all finite actual solutions already closed.

### 4.4 Exact Laurent-ring anchor in preserving E7

For rows1/3, physical module V=d I, I=(1−ζ)R, R=Z[ζ,ζ^-1], by δ20. Here d nonzero complex physical scale/rotation factor from center similarity, actual shape lengths remain unchanged. Since H=±ζ^Z, neither ω nor i in H, so choose T anchor horizontal as §4.1, actual 2∈V. G23 provides 2D,Z2∈V, det(2D,Z2)=4h. Thus there exist f,g,k∈R with
    2=d(1−ζ) f,\quad 2D=d(1−ζ) g,\quad
    Z2=d(1−ζ) k.
f,g nonzero. Solve without any assumption R is field:
    d=2/((1−ζ) f),\quad D=g/f,\quad Z2=2k/f.
Norm and determinant give
    |g|²=h |f|²,\quad Im(conj g k)=|g|²,
    Im(k/g)=1.                                      (4.3)
These are equations in the field of fractions (K0) with numerator/denominator in the ACTUAL Laurent ring. In particular for fixed ζ possible d belongs to this explicit countable list; not all listed d need satisfy the actual group/geometry constraints. All T centroid coordinates in K0 by §2.6. Can use (4.3) in β's fixed-parameter Hall tests or to try prove integral obstructions when ζ algebraic unit or ring has special residue behavior. We do not assume ζ algebraic integer, R finitely generated as Z-module, any uniform bound on f, or replace R by finite cyclotomic integer ring. This transfer of G36 style actual integer parameters is appropriate for infinite algebraic groups and independent of density. In matched E7 square orbit, a∈K0 by G38, D/a in root-of-unity times actual rotation directions; additional exact unit/norm constraints may follow, but no full exclusion here.

## 5. G41 — mixed infinite noncircular branch: square classes and explicit circular-only angle family

Now mixed signs, preserving rotation ζ=c+i s infinite order. H_+=〈ζ〉, no half-turn (an infinite cyclic unit multiplier cannot have nontrivial root-of-unity power). J6/G12 supplies some LINEAR reflection axis parallel to T side. Choose physical axes along such side, center h2 by translation. Then C∈H, original reversing linear multiplier is a power of ζ (not necessarily 1), so H=<ζ,C>. This is a coordinate choice, not replacing actual generator h3; affine offset b arbitrary. By δ39/45, any actual solution has h∈Q(c), K=Q(h,c,s)=Q(c,s), no real embedding sending h negative. For any infinite mixed noncircular solution use δ51 (actual direction alternative, over real number field) and δ44 (actual projective square vector). No assumptions on anisotropic residual, which was eliminated by δ44. All matrices in K, K(i)=Q(ζ,i,h); h real contained in K.

### 5.1 Four square classes

If there is any noncircular component, D_core≠0 by δ52/A32 (notation D_core distinct from S edge vector D_s below). δ51 states actual square unit normal q either Hhat=<H,J> image of a T unit normal (connected exterior normal graph), or fixed by a reflection of Hhat (disconnected, both normal spaces 1D). In first case q∈K² (unit), a∈K by δ44 or δ51. Thus h square in K, one of four classes.

In second case Hhat linear reflections have complex multipliers i^j ζ^k, since C conjugates rotations to inverses and J quarter-turn. If actual unit q fixed, q²=i^j ζ^k. Let D_s=a J q be actual oriented side vector (complex a i q), so
    D_s²=−h i^j ζ^k,\quad |D_s|²=h.
Reflection eigenline K-defined because matrix entries K, hence q K-projective and δ44 implies D_s∈K(i). Absorb minus into i². Divide D_s by i^r ζ^l of unit modulus in K(i) to reduce exponents j and k modulo2. We obtain z0∈K(i), |z0|²=h,
    z0²=h ρ,\quad ρ∈{1,i,ζ,iζ}.                   (5.1)
No division by actual group translations, just field rotation. Write z0=x+i y, x,y∈K. Then
    x²=h(1+Reρ)/2,\quad y²=h(1−Reρ)/2,\quad
    2xy=h Imρ.
Hence at least one of the four numbers
    h,\quad h/2,\quad h(1+c)/2,\quad h(1−s)/2       (5.2)
must be square in K. All positive physically (ζ infinite ⇒ c,s∈(−1,1)). Conversely for a given representative ρ in (5.1), if its displayed x² is a K-square, choose nonzero x∈K (positive physical root or negative), set y=h Imρ/(2x). Then y²=h(1−Reρ)/2 by |ρ|=1, and z0 gives desired field-valued square chord of norm² h on that reflection direction (for ρ=1, y=0). Rotate back as desired, or use z0 directly. This is exact algebraic characterization of existence of a K-valued chord in the EXCEPTIONAL reflection direction class, not sufficient for actual normal graph constraints (δ51 also requires both components 1D, ratio square, actual incidence conditions). In connected case h square is necessary; not every actual direction coincidence proves connection. If NONE of four quantities square, no noncircular support can occur. Then every recurrent component circular, even in a norm-compatible field; we do NOT infer D_core=0 merely from circularity (mixed circular components may have rank2 Q). This implication complements Q7's at most one noncircular component.

A useful expression in half-angle t=s/(1+c)=tan(θ/2), well-defined since infinite:
    h(1+c)/2=h/(1+t²),\quad
    h(1−s)/2=h(t−1)²/[2(1+t²)].
Thus the four tests equivalent to square membership of h, h/2, h/(1+t²), h/[2(1+t²)] in K=Q(h,t) (t≠1 by infinite). No claim of independent four square classes if their fields have special squares; this is a union test.

### 5.2 Explicit infinite family passing norm/embedding tests but failing all four squares

Let
    h=√3,\quad z=√(h−1)>0,\quad t=λ z,
where λ nonzero EVEN INTEGER (positive or negative, |λ|≥2). Define ζ=(1+i t)/(1−i t)=c+i s with
    c=(1−t²)/(1+t²),\quad s=2t/(1+t²).
Since t²=λ²(h−1), c belongs to Q(h) and h recovered by inverse rational function:
    h=1+(1−c)/(λ²(1+c)).
Thus Q(c)=Q(h). Physical field K=Q(c,s)=Q(h,z), since t recovered from s/(1+c) and z=t/λ. The radicand h−1 is not square in Q(h) because norm N(h−1)=−2, so K is quadratic over Q(h) and quartic over Q. It is a real field and passes δ44's norm condition h=1²+z², no negative-h real embedding because z² would map to −h−1<0. The negative-h real conjugate of c equals (1+λ²(h+1))/(1−λ²(h+1))<−1; hence ζ infinite order (root-of-unity c all real conjugates in [−1,1]) and passes δ45 cosine restriction. This is a legitimate compatible rotation-angle field, NOT a dissection or claim of fractional feasibility. Reversing linear multipliers compatible with J6 are powers of ζ in aligned T-side axes, so physical K unchanged. The following exclusions hold for all offsets and allowed square poses at these angles.

For x∈Q(h) nonzero, x square in K iff x or x/(h−1) square in Q(h): write square root u+v z, u,v∈Q(h), expansion forces 2uv=0. A necessary condition for either to be square is its norm to Q be a nonnegative rational square. Apply to four tests in half-angle form, all in Q(h).
- h, h/2 have norms −3,−3/4 respectively, impossible squares in Q(h).
  Divide by h−1: norms 3/2 and 3/8, positive but not rational squares. Thus neither square in K.
- Let L=1+t²=1−λ²+λ² h, physical positive. Norm N(L)=1−2λ²−2λ⁴=−d with d=2λ⁴+2λ²−1>0.
  Then N(h/L)=3/d and N(h/(2L))=3/(4d).
  Since λ even, d≡7 mod8, 3d≡5 mod8. If 3/d were rational square, 3d=d²(3/d) would be integer square (integer rational square is integer square), impossible mod8. Same for 3/(4d) (multiply by4). Dividing either quantity by h−1 changes norm by factor −1/2, hence negative, impossible square.
Thus all four tests fail for EVERY nonzero even integer λ. No numerical approximation used. For λ=2, for example d=39 and positive norms 1/13,1/52 fail; c=(5−4h)/(4h−3), s=4z/(4h−3). This family passes previous field obstruction but cannot support the unique noncircular component allowed by Q7. Any actual solution with these relative mixed angles would be entirely circular on its recurrent core. We do not claim such a core exists, or δ51 sufficient for a noncircular one when a test passes.

The result is useful for α/δ remaining mixed topological branches: no N1,2 or N3 noncircular representation need be analyzed for these angles. It is a rigorous infinite parameter reduction independent of fractional search. No full mixed circle exclusion obtained.

## 6. Scope and next steps

G38–G40 are exterior algebraic/actual orbit results for preserving groups, applying irrespective of boundary regularity and without applying polygon theorem to selected straight chains. Combined Q7a, remaining preserving case all circular with actual small rotation field containing i,ω,h; exact degree and offset/edge constraints, E7 special field family excluded. We did NOT prove all circular center graphs impossible, nor every E7 algebraic trace excluded. The δ22 angular-only example is correctly separated: it remains an exact partial arc system, but its relative rotation field fails the new necessary condition for actual outer T/S polygons. Additional constraints (actual integer Laurent-ring residues, geometry and Hall, larger center graphs E≥8) remain. The all-shared orbit now has U=K0 but no isolated actual integer anchor in V from this proof.

G41 mixed four square classes use δ44/δ51, not old anisotropic residual. Entire explicit norm-compatible angle family must have only circular components; general mixed noncircular N1,2/N3 still open when some square test passes. No new assertion about a rank-two circular component having D=0. No general all-infinite exclusion or genuine 3-piece construction. Prior finite H theorem δ50 archived; new integer enumeration is for infinite preserving torsion subgroup, not renewed finite-order classification.

Audit next: (i) G23 exact half-turn lemma in infinite scope and ratio Z2/(2D) giving i, not group membership; (ii) actual T coset involution/pigeonhole, shared ω∉H field automorphism of K0(h), all-aligned post-extraction Q[1] quotient domain (not H-invariant quotient before extraction); (iii) degree even over torsion cyclotomic field and rational λ mod16 trace exclusion; (iv) 384-case exact Gaussian enumeration, verify counts and actual centered torsion lifts; (v) mixed square class reduction incl sign from normal-to-tangent J, explicit norm/mod8 family; (vi) try genuine actual Laurent residue/valuation contradiction for E7 preserving remaining angles, or strengthen circular-center geometry. β may use E7 actual parameter formula and field-valued T centroid as additional exact constraints, or mixed t=λz circular-only family; no assertion finite Hall deficit yet. No P6 new audit/implementation, no Hall/semialgebraic search, no new independent topological surface proof or Lean. Exact Gaussian integer enumeration executed, reproducible code/output above; not independently rerun by another reviewer.

Pinned dependencies:
- round-10 synthesis header, δ49–52 and Q6–7, assignment §9.
- δ R9 actual §§3–6 at 702d360d3b9b874a1329d78c265b706e43ae42c0, α R9 A39/A40 at ff963363327d3b112a38b617fbfdee947c66785a; actual central sources read.
- δ R8 δ44–45 at f2bb9b9a874a78986e003cadf5f7901525669499; δ R7 δ39 at 9e98e75f2df2f8af369303699a08709db5fe49fb; prior exact reads.
- γ R3 G10/G11 at 075a85c4efade98cef82cf07e09951c8086b5d22, actual sections read; G6/G16 and G23 prior reports, exact prior R6 proof audit. G36 R9 header, actual branch blob confirmed. A6/J1/A11/A12 and L6 at prior pinned reports.
- δ R4 δ20/22 at 7a4425e92067127a8643a79ead60a16546585385, actual sections read, trace and partial model verified scope.
Standard elementary algebra: finite-support group ring domains, cyclotomic degree, field embedding extension and primitive element, quadratic norms, Gaussian integer lattice index, rational squares mod8/16. All new deductions in this report; no new external literature search or novelty claim, no worktree/dependency copies, no other role/parent/main/old polygonal project or CI changes.
