# β round 08 — complete finite orbit Hall tests and uniform fractional capacity approximations

2026-12-04 JST. Continue existing beta branch under [round-08-synthesis.md](https://github.com/tara-sooo/math/blob/75ee61b19ebaee3e0bd51a7b0f3692ca2632afd5/research/dudeney-curved/round-08-synthesis.md), §9. Exact paper proofs, plus an executed rational-interval certificate for an explicit example. Not Lean-checked.

## 0. Results

**BETA32.** Cross-audit of O6's real-embedding extension and the order-4/6 application of δ38; also O7b's three-return-map lower bound in its binary-residual scope. No gap found in these particular deductions. No-negative-h field cases remain a genuine separate problem; in particular O7b is not an unconditional constraint on those cases.

**BETA33 (main theorem).** For ANY mixed finite preserving rotation order (including 4,6,12), characterize the ENTIRE planar nonnegative fractional partition equations by a countable family of finite, INTEGER-valued, pointwise orbit Hall inequalities. For each finite set of target group elements, count the targets in S and their distinct eligible source neighbors in T. All these inequalities a.e. are necessary AND sufficient. Necessity is elementary; sufficiency is proved by finite bipartite matching, averaging over Følner boxes, and weak-* compactness. Unlike BETA30, no spatial averaging/periodization of the partition equations is retained in the limiting problem. Unlike a real-orbit choice argument, the proof constructs measurable approximations and does not assume existence of a measurable perfect matching.

**BETA34.** Uniform quantitative strengthening: approximate the maximum matched mass of the full planar fractional problem by the integral of finite ordinary bipartite matching numbers. Explicit upper and lower bounds differ by at most 8h/(2N+3) at orders 4 and 6, and 16h/(2N+3) at order 12, using boxes with integer radius N. The same formal group works at EVERY affine parameter value, including parameters where distinct formal elements act by the same actual isometry. This gives uniform approximation, continuity of the exact optimum in all pose/motion parameters, and finite semialgebraic Hall tests with coverage proof. For any compact parameter family on which full fractional feasibility fails everywhere, a single finite stage of the tests excludes the entire family. No assertion that this compact infeasibility premise holds for all remaining groups; no global parameter search or QE executed.

**BETA35 (explicit new family with no negative-h embedding).** An actual mixed order-6 dense-plane example with physical linear field containing a=3^(1/4) (so the previous field embedding obstruction is unavailable), unaligned mirror, all T and S vertices individually admissible, and all three BETA15 forced triangles contained in S and mutually disjoint. On an open disk of radius 1/100, a three-target Hall set has exactly two eligible source neighbors. Every proper subset of that particular three-target Hall set passes its count test. Hence even full fractional feasibility fails, with matched mass at most h−π/30000. Strict margins give a whole explicit translation/pose neighborhood at the fixed mirror and square directions, not just a single numerical point. We do NOT claim full source/target support coverage or all actual line/flag invariants for this example; other tests may reject it as well. All claimed inequalities, corner checks and a Galois test of density are verified by exact rational-interval computation, code in Appendix A. Floating search was only used to locate the example.

**BETA36.** A finite actual graph criterion independent of negative-h: unfold finite linear H into translation steps, and test the rank of translation cycles in each strongly connected recurrent subgraph of polygonally admissible branch domains. Rank at most three, or cycle dimension at most three, excludes the subgraph by A16/A24. Give the explicit cycle reduction and explain why it is distinct from binary-residual visible-return prohibitions. This supplements the previous polynomial-potential hierarchy without assuming that any formal cycle is actually admissible.

BETA33–35 are direct fractional statements, independent of external polygon impossibility, smoothness or finite core. BETA36 relies on the prior actual-ray necessity J3 and finite-H A16/A24 for its application to T/S. No full exclusion of dense order 4 or 6, order 12, or any actual three-piece dissection. The main advance is a convergent, exact, uniform finite reduction of the entire fractional relaxation, including the field-compatible cases.

## 1. Model and notation

T is the closed equilateral triangle of side 2, S the closed square of side a=3^(1/4), h=√3=a². Arbitrary Jordan disks, exact covers with disjoint interiors in both placements. I1 canonical half-boundary weights give the following necessary equations, even with positive-area boundaries:

    f_i≥0, Σ_i f_i=1_T, Σ_i U_(h_i)f_i=1_S a.e.,
    U_g f(x)=f(g^-1 x).                                 (109)

Normalize h1=id, h2=A preserving, h3=B reversing. For main finite-order cases A nonidentity rotation centered at zero; in orthonormal mirror axes A(z)=ζz, B(z)=conj(z)+b, b=u+iv. The finite preserving order is m. H linear dihedral group; actual G=<A,B>, V actual translations. No substitution of closure for V.

We study also the weaker optimization problem of partial nonnegative matching:

    f_i≥0, Σ_i f_i≤1_T, Σ_i U_(h_i)f_i≤1_S a.e.,
    M_* = max Σ_i ∫ f_i.                               (110)

All f_i supported a.e. in T and between 0 and 1. Its feasible set is weak-* compact in L∞(T)^3: closed order constraints tested by nonnegative L1 functions (target tests pulled back by fixed isometries), and bounded. The integral objective is weak-* continuous. Hence the maximum exists. Equal outer areas imply (109) is feasible iff M_*=h, since both deficits in (110) are nonnegative and have integral h−M_*.

For (109), BETA15: each of three T vertices has a unique distinct admissible owner by exact source cover and diameter <2. Radius d0=2−√(2h) forced corner regions; closed homothetic triangles W_i of side d0 necessarily lie in their pieces and their images in S, with interiors disjoint. We use these tests in the example without claiming they alone imply cover.

## BETA32. Cross-audit of O6 and O7b (specified scope)

### 32.1 Physical-to-enlarged real embedding

Use actual physical triangle-side axes. Let ζ=unit multiplier of A, m_ref=unit reversing multiplier (A3 z=m_ref conj z). K=Q(h, real and imaginary parts of ζ,m_ref) is the physical real linear field. In G13 enlarged field L=Q(ξ24,r,s), r²=ζ,s²=m_ref, r,s unit. L contains i,h and all components, so K⊂F_enl=L∩R. L is finite algebraic over K: ζ,m_ref∈K(i), adjoining square roots and ξ24 is algebraic finite. Given a real embedding σ:K→R, extend it to a complex embedding ρ:L→C using roots of successive minimal polynomials. Images of ζ,m_ref have modulus 1 because σ of their real components satisfies the same unit quadratic equations, with ρ(i)=±i. Hence images of r,s also have modulus 1; ξ24 remains a root of unity. Complex conjugation is inverse on each of these unit generators, so ρ commutes with conjugation on them and on every rational field expression in them. Restriction to F_enl is real and agrees with σ on K. Negative-h embeddings therefore correspond in the direction needed by O6 (converse by restriction).

This proves the extension lemma without supposing K algebraic over Q, or that a real embedding fixes the rotation angle. For mixed orders 4 and 6, cosθ is rational (0 or 1/2), hence every real negative-h embedding automatically fixes it. δ38 applies directly; no need for an extra small-field tensor argument in these two cases. In δ38's proof, a K-valued reflection eigenvector supplies a K similarity gauge B0=[v,Jv] (no square-root normalization); the twisted flow matrices then lie over Q(cosθ,sinθ). In the binary residual, rank D=2 and rad Q=ker D descend to that field by row reduction and give a unique binary matrix. The conjugation sinθ→−sinθ is implemented on incidence vectors by the fixed reflection C, changing the sign of ordered determinants, so minus determinant descends to Q(cosθ). Similarity leaves that binary determinant invariant. Equality Δ=(h/4)||q0||²(det N_size)² with Δ>0 gives contradiction if σ fixes cosθ and flips h. This checks the relevant field and sign reasoning at orders4/6; it uses the previously proved finite deformation and binary form identities, not a new derivation of all earlier core lemmas.

The broader O6 deduction invokes G26–28 at their integrated scope; I have independently checked the embedding bridge and direct δ38 applications needed here, NOT exhaustively rederived every G26–28 tensor prefactor. No claim of an independent full O6 proof outside these cases.

### 32.2 O7b lower bound on intrinsic first-return map list

In the anisotropic binary residual, A29/δ40 visible intrinsic first returns are nonidentity rotations or pure reflections; this excludes identity-linear and glide returns only in that residual. Take an open intrinsic recurrent subarc U with closure in a material arc interior, return ignoring phase. A22 syndetic visits yield a finite list of actual first-return words, and returned positions are dense in U. Their group has finite linear image for m4/6. If its pure-translation closure were proper, an orbit in a bounded region would lie in a locally finite union of lines or points (finite cosets of a proper closed subgroup of R², whose connected part has dimension≤1). This cannot contain a nondegenerate nonlocally-straight Jordan subarc in its closure, by the section lemma/Baire. Thus the first-return group must have dense-plane translations.

With at most two distinct maps:
* two pure reflections across intersecting/same axes fix a common point; finite linear image implies finite group. Parallel distinct axes generate translations along their common normal only;
* two rotations, center the first at zero; offsets of all words lie in dR, R=Z[i] or Z[ω], with d the second displacement (ring invariant by the rotation multipliers);
* a rotation and pure reflection, center rotation at zero and choose reflection-linear axes; the latter is C+d, d purely imaginary since pure reflection; conjugation sends d to −d. Again all offsets lie in dR.
Each case has nondense translations, including d=0. One map is no better. Thus at least three actual affine first-return maps are required. This agrees with O7b. Products of first-return maps are not assumed visible; no inference that every translation in their group is an admissible return. No assertion that this lower bound applies when the coefficient-field obstruction already holds, in particular the general remaining no-negative-h class. BETA33–35 avoid this limitation.

## BETA33. Full planar fractional Hall theorem on finite orbits

### 33.1 Finite count tests

The following construction works for any countable group Γ acting on the plane by measure-preserving isometries and containing elements g1,g2,g3 acting as h1,h2,h3, with g1=identity. Initially Γ may be actual G; later an enlarged formal group allows uniform coverage. Write gx for the action; faithfulness not required.

For finite nonempty F⊂Γ (a target-label set), put

    E_F= union_(i=1,2,3) g_i^-1 F.

This is a finite set of SOURCE labels with |E_F|≥|F| because g1=id. For each base point x, construct a finite bipartite graph:
- left vertices k∈E_F with kx∈T;
- right vertices g∈F with gx∈S;
- edges k→g iff g=g_i k for some i (retain an arbitrary separate edge index if necessary).

Let M_F(x) be its maximum ordinary matching cardinality (integer). Membership bits of closed polygons suffice; boundaries are null for each individual pullback, so any half/open convention has same integrals. M_F measurable, constant on the sign cells of finitely many polygon side lines, supported on union_(g∈F) g^-1 S. All graph vertices counted as LABELS; equality of group elements is respected within E_F and F. No identification of distinct labels at a specialized action is required.

For each finite F consider the integer pointwise inequality

    Σ_(g∈F) 1_S(gx) ≤ Σ_(k∈E_F) 1_T(kx)    a.e. x.     (111)

If a full solution (109) exists, (111) follows by summing target densities at gx, reindexing k=g_i^-1 g, and using source sum≤1_T at each kx. This proof only uses the algebraic group law, even if two distinct labels act as the same isometry. In that case both sides count occurrences with multiplicity consistently. For Γ=actual G and a.e. x, distinct labels in fact act to distinct points (countable union of fixed loci of nonidentity isometries null); this is not needed for the proof.

Taking (111) for all subsets of a given finite F implies by ordinary finite Hall matching theorem that all active right vertices of its graph can be matched. Conversely if for every F the full active right list can be matched then (111). Indeed the neighbor set of an active target subset J⊂F is exactly the active source labels in E_J, a subset of E_F. There are countably many finite F, so their a.e. statements can be taken on one common conull set. Thus the collection of (111) is equivalent to

    M_F(x)=Σ_(g∈F) 1_S(gx) a.e., for every finite F.     (112)

No matching on the infinite orbit has been chosen.

### 33.2 Two-sided exact finite mass bounds

Define J_F=∫_plane M_F(x) dx. We prove

    J_F/|E_F| ≤ M_* ≤ J_F/|F|.                         (113)

Upper bound: for any partial fractional solution (110), at fixed a.e. x assign edge k→g_i k the weight f_i(kx) (only edges into F), respecting source and target unit capacities. Total weight equals Σ_(g∈F)Σ_i f_i(g_i^-1 gx). This is a finite bipartite fractional matching, whose weight is at most M_F(x) by integral max-flow/min-cut (unit capacities). Integrate; each composition of isometries preserves area, so LHS integrated is |F| times its matched mass. Taking optimum gives upper bound.

Lower bound: choose at each x a maximum matching by a fixed lexicographic tie-break among finitely many labeled matchings; graph membership bits measurable, hence each indicator m_i(k;x) of the chosen edge k→g_i k is measurable. It is zero if k∉E_F, g_i k∉F or either endpoint unavailable. Define

    f_i^(F)(y)= (1/|E_F|) Σ_(k∈E_F) m_i(k;k^-1 y).    (114)

For each k and its basepoint k^-1 y there is at most one outgoing selected edge, and it can be selected only if y∈T. Thus Σ_i f_i^(F)(y)≤1_T(y). At a target y, reindex g=g_i k; the basepoint in m_i is k^-1 h_i^-1 y=g^-1 y. All incoming terms for a given g share this basepoint; their sum≤1_S(y), and only g∈F can occur. Hence

    Σ_i f_i^(F)(h_i^-1 y) ≤ (|F|/|E_F|)1_S(y) ≤1_S(y).

These densities meet (110) and have total integrated mass J_F/|E_F|, because each term integrates to its corresponding matching indicator. This proves the lower bound. In particular no measurable choice of an infinite matching, measurable fundamental domain for the dense group, or disjointness of physical points for distinct labels is assumed.

Since J_F≤|F|h, the gap of the two computable bounds in (113) is at most

    h(1−|F|/|E_F|).                                   (115)

This bound is uniform over actual isometries and polygon poses for fixed abstract Γ,g_i,F. The densities in (114) are fractional; they need not be characteristic functions or connected Jordan pieces.

### 33.3 Sufficiency by Følner sets

Suppose Γ has finite sets F_N with |E_(F_N)|/|F_N|→1 (a left Følner sequence for these finitely many left multiplications). If all (111) hold, (112) gives J_(F_N)=|F_N|h. Thus M_*≥h|F_N|/|E_(F_N)|→h by (113), and M_*≤h. The compactness and equal-area observation (110) now give (109). Conversely necessity already proved.

For actual mixed finite rotation G the finite-index translation subgroup V is finitely generated abelian (Schreier generators of the kernel of the map to finite H; alternatively finite conjugates of the finitely many generator relations). It is torsion-free as an additive subgroup of R², so free abelian of finite rank. With a basis v_1,...,v_r of V and finitely many affine coset representatives a_L, use F_N={a_L t_(Σ_j k_j v_j): |k_j|≤N}. For left multiplication by h_i^-1, h_i^-1 a_L=a_L' t_w with w one of finitely many fixed integer coefficient vectors. Thus E_(F_N) is between F_N and F_(N+C) with C finite, so is Følner as asserted. Rank zero just gives a finite group and equality of sets. This proves the entire fractional equivalence for all finite H, in particular mixed m=4,6,12 without any hypothesis on field embeddings or dense/discrete closure.

Notice the distinction from BETA17/BETA30: their conditions retain only certain cyclic equations or a periodized averaged equation. The new family (111), taken in full with amenability, characterizes the *unaveraged planar* fractional equations. It remains weaker than the Jordan dissection problem. G7 global measurable Hall is another exact characterization; BETA33 gives discrete finite word count certificates and a quantitative computable approximation.

## BETA34. Parameter-uniform exact hierarchy, explicit rates for 4,6,12

### 34.1 A formal semidirect product valid at every specialization

When parameters vary, relations between actual affine words can appear at exceptional offsets. For a uniform finite test avoid changing the abstract graph as this occurs.

For fixed rotation order m, choose A multiplier ζ primitive, and in mirror axes let R=Z[ζ] (cyclotomic integer subring, finite free Z-module of rank φ(m) with power basis 1,ζ,...,ζ^(φ(m)−1)). Define a formal translation module R⊕R: pair (p,q) acts at parameter u,v as translation by u p+i v q. Linear H acts on pairs: multiplication by ζ on both, conjugation C sends (p,q)→(conj p,−conj q). These are ring-stable Z-linear actions. Form the semidirect product Γ=(R⊕R)⋊H. Its action on the plane at each u,v is well-defined: these formulas exactly give conjugation of the specialized translations. It contains g1=id, g2=(0,A), and g3 with linear part C and translation pair (1,1), acting as C+u+iv. It may be larger than actual G, and at special parameters its action can have kernel. This is harmless: BETA33 applies to *any* such group action containing the three specified moves. In particular the extra elements do not create additional allowed matching edges, which are always the three actual move types. There is no assertion that a formal element outside G is an actual motion word.

Represent Γ elements uniquely as L followed by an intrinsic formal translation (i.e. z↦L(z+u p+i v q)), L∈H. Let F_N contain all L and all p,q with each of their power-basis integer coefficients in [-N,N]. Thus |F_N|=2m(2N+1)^(2φ(m)). Left multiplication by g1^-1 and g2^-1 does not change p,q. Left multiplication by g3^-1 changes L to CL, and changes the intrinsic translation by −L^-1 b, b=u+iv (in formal pairs, components are signed rotation units); hence each changed coefficient has absolute increment at most

    C_m=max absolute power-basis coefficient of ζ^k, 0≤k<m.

This yields F_N⊂E_N=E_(F_N)⊂F_(N+C_m). For m4, basis 1,i, and m6, basis 1,ζ with ζ=e^(iπ/3) or inverse, all root coefficients in {-1,0,1}. For m12, ζ may be chosen e^(iπ/6) (all primitive choices satisfy same cyclotomic relation), ζ^4=ζ²−1, ζ^5=ζ³−ζ, ζ^6=−1. Thus again C_m=1. Formula also works for any other finite m with its finite C_m.

Write P_N=J_(F_N)/|F_N|. From (113)–(115),

    0≤P_N−M_* ≤ h[1−((2N+1)/(2N+1+2C_m))^(2φ(m))].   (116)

At orders4,6 this is ≤8h/(2N+3), and at order12 ≤16h/(2N+3), by 1−(1−t)^d≤dt. These are explicit uniform error rates; they do not assert the actual optimal mass deficit has a uniform positive lower bound over all poses. Since the construction uses formal labels, (116) is valid across affine degeneracies as well as all dense parameter values. It covers arbitrary T/S orientations in the mirror axes, not only totally real directions. For m12 no physical invariant lattice is assumed: the rank-eight formal translation module replaces the physical two-dimensional torus. This is different from BETA28's crystallographic periodization.

Equivalently define the deficiency D_*=h−M_*≥0. Then

    h−P_N ≤ D_* ≤ h−P_N+error_N.

If D_*≥ε>0 and error_N<ε, a finite box matching test has P_N<h and certifies failure. If D_*=0, every P_N=h. If some P_N<h, then D_*>0. This supplies convergence and a finite certificate for every strictly infeasible fractional instance, with a rate in terms of its mass deficit.

### 34.2 Exact polygon computation and parameter coverage

For fixed parameters, M_(F_N) is piecewise constant integer on the arrangement of supporting lines of all g^-1 S (g∈F_N) and k^-1 T (k∈E_N); each bit pattern determines an ordinary finite graph and its integer maximum matching. The arrangement is finite. Its cell boundaries have area zero. Only cells intersecting the finite union of the target polygons can contribute. Compute J_(F_N) by exact areas times integers. This can be done without constructing graph embeddings: enumerate sign cells or Boolean atoms, solve the finite graph matching combinatorially, compute polygon areas by intersection/clipping or inclusion-exclusion. Degenerate boundaries cause no a.e. count.

For algebraic parameters all quantities are algebraic. More generally represent both polygon orientations by unit-circle coordinates, centroid coordinates by real variables, u,v real; every formal isometry matrix is fixed algebraic in mirror axes and its displacement polynomial (linear) in u,v. Thus at each finite N the bit patterns, nonempty open cells and their areas have a finite semialgebraic description in parameters. For an exact Hall failure certificate it suffices to exhibit one sign cell with too many active target labels compared with the corresponding source neighbors of a chosen subset. Existence of such a nonempty open cell is an existential strict polynomial inequality system in x and the parameters, with finite branching over subsets and membership bits. The graph can also be tested by maximum matching. We are not claiming this exponential enumeration is practical at large N. The area expression P_N is semialgebraic by finite case distinctions for convex polygon intersection areas (vertices are original vertices or line intersections, order cases finite; shoelace rational in coordinates). No hidden numerical sign approximation is needed.

Continuity: for fixed N, changing one vertex availability bit changes the maximum matching number by at most one (delete the incident matched edge, or reverse argument). Therefore the pointwise difference between two M_F functions is bounded by the number of changed membership bits. Integrate: each individual preimage polygon indicator varies continuously in L1 with motion/pose (dominated convergence on bounded supports near any given parameter, excluding limiting null boundary). Thus P_N continuous. By the parameter-uniform convergence (116), M_* is continuous on the ENTIRE parameter space, including nonfaithful specializations. This continuity result does not assume continuous variation of any optimal piece density.

For any compact parameter set Kp whose every instance has D_*>0, continuity gives min D_*>0. Choose one N with error_N below that minimum; P_N<h throughout Kp. Alternatively the closed passing sets P_N=h cover full feasibility by intersection over N; with nested box tests, failure on compact Kp is certified by a finite subcollection. This is a rigorous finite reduction with coverage **conditional on proving infeasibility on that compact set**, not an execution of quantifier elimination or proof that all remaining order4/6 or order12 parameters are infeasible. No uniform N is asserted over the entire open complement of the feasible set where D_* may approach zero. Previous BETA29 tubes remain useful independent necessary conditions.

## BETA35. An explicit no-negative-h, unaligned dense order-6 affine family

We now give an actual exact finite Hall certificate using physical triangle-side coordinates. Set h=√3, a=√h, k=√(1−h/4), d0=2−√(2h). Use T vertices

    L=(-1,0), R=(1,0), C=(0,h).

Set rotation and reflection linear matrices

    A0=[[1/2,−h/2],[h/2,1/2]],
    M=[[a/2,k],[k,−a/2]].

M is orthogonal symmetric with determinant −1 because (a/2)²+k²=1. The actual maps are A(x)=A0 x+t, B(x)=M x+b with the rational offsets

    t=(-291,353)/1000,
    b=(-1144,1596)/1000.

These coordinates are NOT centered at A; the center is c=(I−A0)^-1 t=A0 t (check (I−A0)A0=I). Let S center q=(-411,664)/1000, with unit side matrix

    r=59/2000,
    U=(1/(1+r²))*[[1−r²,−2r],[2r,1−r²]].

S={q+U z: |z_1|,|z_2|≤a/2}. All parameters algebraic. K=Q(h,entries A0,M) contains a, so no real embedding of K sends h=a² to −h. This instance is outside O6's negative-h class. M's linear axis cannot make a rational angle with a triangle side: otherwise its entries would be totally real algebraic, whereas a/2 is not (a has degree four with nonreal roots). Since the order6 linear reflection axes differ by π/6, none can align parallel/perpendicular to a T side. Thus this is the unaligned order6 class.

### 35.1 Exact dense-plane property

In A-centered coordinates the reversing offset is z=b+(M−I)c. Its components in mirror eigenaxes, u,v, satisfy

    u²=(z·z+z·Mz)/2, v²=(z·z−z·Mz)/2.

Q(h,k) is totally real: h has conjugates ±h, and 1−(±h)/4>0, so every image of k is real. Hence a is not in Q(h,k), and the quadratic extension adjoining a admits an automorphism fixing h,k and sending a to −a. Under it replace the diagonal M entries a/2,−a/2 by their negatives and use the same t,b,c. The executed rational interval certificate (Appendix A) proves

    u²>0, v²>0, 19<v²/u²<20,
    9/10<σ(v²/u²)<1.

Therefore v²/u² not rational, and v/(h u) not rational either (h²=3). By G6c, actual V has dense closure at order6. Alternatively its exact module contains rotations of a noncommensurable pair of generators, yielding a dense translation line and its nonparallel rotate. No density conclusion based solely on irrational mirror angle is made.

### 35.2 Three-target Hall failure

Take x=(122,121)/1000 and F={id,A,A²}. The sources for these three target labels are exactly

    {A^-1,id,A,A²,B^-1,B^-1 A,B^-1 A²}.

The first four are distinct group elements (A order6), and the last three have reversing linear parts distinct from one another, so no omitted equality. These are actual group elements; no extra formal translations needed for the witness.

Use normalized signed inward slacks of T:
    l_0(y)=y_2,
    l_+(y)=h/2−(h/2)y_1−y_2/2,
    l_−(y)=h/2+(h/2)y_1−y_2/2.
The two square slacks s_j(y)=a/2−|(U^T(y−q))_j| jointly test membership. Each slack is 1-Lipschitz in y. The exact rational intervals in Appendix A prove these strict bounds:

    all S slacks at x,Ax,A²x > 8/100;
    all T slacks at x,Ax > 12/100;
    l_−(A²x)<−8/100;
    l_0(A^-1 x)<−47/100;
    l_−(B^-1 A^j x)<−3/100 for j=0,1,2.

For illustration the actual negative l_− slacks at the three B-preimages are respectively in (-.337,-.336), (-.035,-.034), (-.338,-.337) (decimal intervals illustrative; exact verified bounds above suffice). All assertions hold on the open disk |y−x|<1/100, since each map an isometry and each slack 1-Lipschitz.

On this disk, all three target labels active, and ONLY id,A among the seven source labels active. Graph structure is
    target id can use id source only;
    target A can use id or A source;
    target A² can use A source only.
Hence every single target is individually reachable and every proper two-target subset has two available distinct source neighbors. The three-target Hall count is 3≤2, false. In particular M_F≤2 there, while M_F≤Σ_F 1_S(g y) everywhere. Integrating and using (113),

    M_* ≤ J_F/3 ≤ h − π/(3*10000) < h.                 (117)

This is a strict positive-area full planar fractional obstruction. It is not merely a violation at a corner or point of area zero, and it does not rely on finding a small torus difference or on negative-h embeddings. The particular witness is minimal among subsets of its three target labels, not claimed minimal among all witnesses for this motion.

### 35.3 All corner tests and open family

Assign L to id, R to A, C to B. Appendix A verifies:
- each of the three forced W_i=v_i+(d0/2)(T−v_i), under its assigned map, has all three vertices with both S slacks >6/1000;
- pairwise squared distances of the three assigned image vertices >1/2, and d0<14/100, so the radius-d0 disks around them are disjoint (sqrt(1/2)>2d0);
- each of the four S corners is individually in the interior of at least one of T,AT,BT, with owners A,id,id,B in CCW order starting at q+U(-a/2,-a/2).

Thus the forced triangles fit with strict margins and are mutually disjoint, and all seven individual vertex-availability tests (three source vertices and four target vertices) pass. No assertion about the whole source or target support cover. In particular we do NOT claim the example survives all old tests, the entire A11/A12 identities or δ29 finite material system. Its value is an explicit positive-area Hall failure in a no-negative-h dense family, beyond mere vertex and individual forced-wedge tests.

Keep A0,M,U fixed, and vary the three translation vectors t,b,q by Euclidean norm at most 10^-4 each. The target slack at A^j y changes by at most j*10^-4+10^-4 for j≤2 (compose A, same orthogonal part), T slacks at A^-1 y change by at most 10^-4, and T slacks at B^-1 A^j y by at most (j+1)*10^-4. All strict Hall margins still hold on the same radius-.01 disk (their smallest magnitude before disk enlargement >.03). The forced triangle S margins decrease by at most 2*10^-4; pairwise assigned image vertex distances change by at most 2*10^-4, retaining disjoint disks. The square corner containment slacks are also strict and hence persist in a possibly smaller open neighborhood; they are not needed for (117). The displayed translation box, with no need for a new calculation of its members, is entirely excluded by (117). Its physical linear field is fixed and has no negative-h embedding. Dense offsets occupy all except the commensurable directions in centered mirror axes, by G6c; in particular the central instance is rigorously dense. We do not claim all nearby offsets remain irrational, since rational slope sets are dense in angle. This is an explicit affine parameter region, not just an appeal to existence of some unspecified positive width.

### 35.4 Verification discipline

The candidate was located with local floating sampling/optimization of admissible supports and a three-target finite Hall witness, not a certified search of all poses. Only the exact inequalities in Appendix A are used in the proof. The Appendix was executed successfully using Python standard-library Fraction and integer isqrt; all logical assertions compare exact rational endpoints, including interval square roots (round outwards to denominator 10^12). Floating values printed for readability do not enter assertions. No claim full support coverage (exploratory floating geometry showed small gaps for this candidate), so the witness is not asserted strictly stronger than the full cover test on this particular instance. The theorem BETA33 and uniform approximation BETA34 are stronger general tools and do not rely on this example.

## BETA36. Translation-cycle rank as a finite geometric recurrent-graph test

This section concerns actual Jordan rays rather than fractional matching, and uses finite H. The prior A16/A24 obstruction says a noncircular actual finite-H recurrent ray cannot have its unfolded translation path confined to rank≤3 (including a translate of a module of that rank). Since all actual finite-H rays are noncircular by A15, this gives the following usable certificate in conjunction with BETA20 polygonal overdomains.

Take phase states (i,m_color,L) with i piece label, next contact color and cumulative linear word L∈H, after choosing an initial orientation state. At a genuine ordinary link e with intrinsic isometry x→F_e(x)=M_e x+b_e, update L'=M_e L. In unfolded coordinates y=L^-1 x the update becomes

    y'=y+ L'^-1 b_e.

Thus a finite state graph with fixed translation step d_e=L'^-1 b_e. All y lie in a bounded union of rotated intrinsic T; actual contact overdomains are explicit compact polygons from D_i, optionally remove forced interiors as in BETA20 (then finite polygon unions), and unfold by L^-1. An edge whose possible input set is empty or confined to finite lines cannot recur with a nonflat open branch (A14). Discard such edges. For an actual infinite ray discard finitely used edges; the remaining state graph is strongly connected, every retained edge recurs and all labels recur.

Fix a spanning tree of its connected underlying undirected multigraph. Choose a root and define p_s as the signed sum of edge translations along the unique tree path from root to s (reverse traversal uses negative step). For every edge e:s→t put

    c_e=p_s+d_e−p_t.

Tree edges have c_e=0. Along the actual ray, z_n=y_n−p_(state_n) evolves by c_e; hence all z_n lie in a single translate of the Z-module generated by non-tree c_e. If that module has rank at most three, each state has actual path confined to a translate of that module. Equivalently the unfolded path lies in finitely many cosets of that single rank≤3 module, since finitely many p_s. A16 rules this out: a rank≤3 module in the plane either has proper line span/discrete closure or can be included in a full lattice plus one cyclic vector (choose two real-independent generators when available), and its actual finite-step path cannot have dense nonflat support. The A16 cyclic-residue argument is for precisely such bounded finite-state actual paths; it is not a claim about arbitrary dense subgroup orbit closure. If the rank≤3 module is collinear, the bounded support is on finitely many lines, impossible directly. Equivalently use A24 with actual finite return words, whose translations are differences of the adjusted positions and belong to that module. The recurrent graph must thus have at least four non-tree generators and cycle rank at least four, irrespective of any binary-residual hypothesis.

This is a finite exclusion test for fixed affine parameters and candidate recurrent subgraphs, using exact rational linear dependence of the step coefficients (algebraic data, or known abstract universal relation for generic offsets). A conservative implementation may upper-bound rank by number of nonzero cycle generators instead of computing rational dependence. Enumerate strongly connected all-label recurrent subgraphs of the finite admissibility overgraph, discard those with insufficient rank, then combine BETA31 polynomial tests on the survivors. This supplies a direct rank criterion even in the remaining no-negative-h m4/6 and m12 fields; it is the geometric over-domain version of the spanning-tree reduction in A24, not a new stronger global rank theorem. We have NOT proved that every remaining parameter or graph yields rank≤3, nor run a full graph enumeration. Distinguish this finite orientation graph from δ29's material incidence graph and from O7b's visible intrinsic first-return prohibition, which depends on the binary residual. No implication from a formal cycle's existence to actual path admissibility is used.

## 7. Sources, status and next research

Pinned inputs:
- [Round 8 synthesis](https://github.com/tara-sooo/math/blob/75ee61b19ebaee3e0bd51a7b0f3692ca2632afd5/research/dudeney-curved/round-08-synthesis.md), O1–O7, §9.
- [Own R7](https://github.com/tara-sooo/math/blob/07e3afbe3b03e7b39ca9698d2628b830f000b08d/research/dudeney-curved/beta/round-07.md), existing branch blob e068e9791be23276f5da66805118effc94ca457e verified. BETA28–30 not assumed complete planar transport; BETA31 retained for actual noncircular rays.
- [Own R4](https://github.com/tara-sooo/math/blob/8a70ad2844b59d62a3e6d1ebbfd7b22f13f0d188/research/dudeney-curved/beta/round-04.md) BETA15, BETA17; [own R5](https://github.com/tara-sooo/math/blob/4c4e792c388fbc6ef05d127c6c5b0b0c127f1d9f/research/dudeney-curved/beta/round-05.md) BETA20. G7 fractional Hall as integrated in J5; G6c dense classification in mixed crystallographic orders.
- [Delta R7](https://github.com/tara-sooo/math/blob/9e98e75f2df2f8af369303699a08709db5fe49fb/research/dudeney-curved/delta/round-07.md), actual δ38/39 sections read, relevant discriminant/field bridge audited. [Alpha R7](https://github.com/tara-sooo/math/blob/5da6577cbb75b2b1f0f75a96311f80fa50560b94/research/dudeney-curved/alpha/round-07.md), A27 actual vs formal holonomy, A29 as integrated; [Alpha R6](https://github.com/tara-sooo/math/blob/2b0a57edf9ecb9aacd70ce519efbab422a7cd157/research/dudeney-curved/alpha/round-06.md), A22/A24; [Alpha R4](https://github.com/tara-sooo/math/blob/fe7dab781902060bb5eafc9e2d8073181503f5a4/research/dudeney-curved/alpha/round-04.md), A14–16 as integrated. No new independent proof of whole finite material construction or A16/A24.
- Standard finite bipartite matching/max-flow, elementary virtually abelian Følner boxes, weak-* compactness, cyclotomic power basis, exact rational interval arithmetic. No external literature search or priority claim. No Lean or external polygon theorem build. The external theorem through J3 applies only to BETA36's ray-based exclusion, not the new fractional theorems.

Audit priorities: (i) group-label multiplicities and both directions of (113), especially reindex k→g_i k in (114); (ii) fixed formal semidirect product and uniform Følner count (116); (iii) equivalence (111)–(112), weak-* attainment and compact parameter consequence; (iv) exact witness's dense field conjugation, three-target graph, strict interval checks and perturbations; (v) translation-cycle rank scope vs binary residual. New exact complete fractional characterization should be useful for systematic finite certificates in all finite m, including noncrystallographic m12; whether all candidate affine motions fail even the fractional relaxation remains open. No denominator cutoff, full Jordan characterization, uniform positive deficit over all dense groups, or completed global search is claimed. Main minimum still in {3,4}.

## Appendix A. Executed exact rational interval certificate for BETA35

Reproduce with Python 3 standard library. The assertions use rational intervals, not floating-point comparisons. Square roots are enclosed outwards by floor integer square roots after multiplying by 10^24. This is the actual verification code used (display of endpoints is for inspection only).

```python
from fractions import Fraction as F
from math import isqrt
class I:
    def __init__(self,a,b=None):
        if isinstance(a,I): self.lo,self.hi=a.lo,a.hi
        else: self.lo,self.hi=F(a),F(a if b is None else b)
    def __add__(self,o):
        o=I(o);return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,o):return self+-I(o)
    def __rsub__(self,o):return I(o)+-self
    def __mul__(self,o):
        o=I(o);z=[a*b for a in [self.lo,self.hi] for b in [o.lo,o.hi]];return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=I(o);assert not o.lo<=0<=o.hi;return self*I(1/o.hi,1/o.lo)
    def sqrt(self):
        assert self.lo>=0;D=10**12
        def floor_sqrt(x):return isqrt((x.numerator*D*D)//x.denominator)
        return I(F(floor_sqrt(self.lo),D),F(floor_sqrt(self.hi)+1,D))
    def ab(self):return I(max(0,self.lo,-self.hi),max(abs(self.lo),abs(self.hi)))
    def show(self):return (float(self.lo),float(self.hi))
    def gt(self,x):assert self.lo>F(x),(self.show(),x)
    def lt(self,x):assert self.hi<F(x),(self.show(),x)
def V(x,y):return [I(x),I(y)]
def add(x,y):return [a+b for a,b in zip(x,y)]
def neg(x):return [-a for a in x]
def sub(x,y):return add(x,neg(y))
def sc(s,x):return [a*s for a in x]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),I(0))
def mat(M,x):return [dot(r,x) for r in M]
def tr(M):return list(map(list,zip(*M)))
h=I(3).sqrt();a=h.sqrt();k=(1-h/4).sqrt();d=2-(2*h).sqrt()
A=[[I(F(1,2)),-h/2],[h/2,I(F(1,2))]]
M=[[a/2,k],[k,-a/2]]
r=F(59,2000);R=[[I((1-r*r)/(1+r*r)),I(-2*r/(1+r*r))],[I(2*r/(1+r*r)),I((1-r*r)/(1+r*r))]]
t=V('-0.291','0.353');b=V('-1.144','1.596');q=V('-0.411','0.664');x=V('0.122','0.121')
T=[V(-1,0),V(1,0),V(0,h)]
N=[V(0,-1),V(h/2,F(1,2)),V(-h/2,F(1,2))];C=[I(0),h/2,h/2]
def ts(z):return [c-dot(n,z) for c,n in zip(C,N)]
def ss(z):return [a/2-v.ab() for v in mat(tr(R),sub(z,q))]
def Ap(z):return add(mat(A,z),t)
def Ai(z):return mat(tr(A),sub(z,t))
def Bi(z):return mat(M,sub(z,b))
xs=[x,Ap(x),Ap(Ap(x)),Ai(x)]
for j in range(3):
    for z in ss(xs[j]):z.gt(F(8,100))
for j in [0,1]:
    for z in ts(xs[j]):z.gt(F(12,100))
ts(xs[2])[2].lt(F(-8,100));ts(xs[3])[0].lt(F(-47,100))
for j in range(3):ts(Bi(xs[j]))[2].lt(F(-3,100))
for z in xs:print('T', [r.show() for r in ts(z)], 'S', [r.show() for r in ss(z)])
for j in range(3):print('B^-1 T',[r.show() for r in ts(Bi(xs[j]))])
imgs=[lambda z:z,Ap,lambda z:add(mat(M,z),b)]
Y=[g(v) for g,v in zip(imgs,T)]
for i in range(3):
    for v in T:
        w=add(T[i],sc(d/2,sub(v,T[i])))
        for slack in ss(imgs[i](w)):slack.gt(F(6,1000))
    for j in range(i):dot(sub(Y[i],Y[j]),sub(Y[i],Y[j])).gt(F(1,2))
d.lt(F(14,100)); print('forced triangles: PASS')
for e1,e2,owner in [(-1,-1,1),(1,-1,0),(1,1,0),(-1,1,2)]:
    z=add(q,mat(R,V(e1*a/2,e2*a/2))); pre=[z,Ai(z),Bi(z)][owner]
    for sl in ts(pre):sl.gt(0)
c=mat(A,t)
for sign in [1,-1]:
    MM=[[sign*a/2,k],[k,-sign*a/2]];z=add(b,sub(mat(MM,c),c));r0=dot(z,z);r1=dot(z,mat(MM,z));u2=(r0+r1)/2;v2=(r0-r1)/2;ratio=v2/u2
    u2.gt(0);v2.gt(0)
    if sign==1:ratio.gt(19);ratio.lt(20)
    else:ratio.gt(F(9,10));ratio.lt(1)
    print('conjugate',sign,ratio.show())
print('ALL EXACT RATIONAL INTERVAL ASSERTIONS PASSED')
```

Actual execution exited 0 and printed the final PASS line; ratio display intervals approximately (19.61936707224,19.61936707314) and (0.92442657636,0.92442657637). No exactness claim for printed floating decimal endpoints; the assertions are exact.
