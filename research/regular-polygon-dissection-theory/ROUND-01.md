# Round 01 — Owner-graph Lagrangians, Witt reduction, and orbit Hall capacity

2026-12-12 JST. Independent paper research. Branch: `research/regular-polygon-dissection-theory`, forked from main at `10c4e7ac86a561cc9d2b330f5eb8f54b86959979`. No merge from the source research branches.

## 0. Outcome and scope

The model is exact equal-area dissection by k closed Jordan disks with pairwise disjoint ambient interiors in both placements, arbitrary Euclidean isometries (reflections included), and no rectifiability or null-boundary-area requirement. No general polygonalization, finite synchronized internal refinement, or area additivity of the closed pieces is used.

This round introduces two general mechanisms.

1. **Owner-graph Lagrangian and complementary Witt reduction (OWL).** The full closed owner surface has a metabolic local-coefficient area form. Cutting it at the exterior neighborhood yields an exact Witt identity and a maximal isotropic linear relation between exterior periods and complementary periods. This handles disconnected exterior systems and reversing holonomy without switching to a separate complex calculation. Disk, annulus and Möbius complement contributions all vanish, and arbitrary negative-Euler complements have an explicit defect dimension. The result also describes the entire *formal affine* period image for fixed linear owner matrices.
2. **Finite-visible Galois lift (FVG).** Even when the full actual linear group is infinite or has unknown algebraic/transcendental matrix entries, every real conjugate of the finite-visible exterior area form has the complementary signature budget from OWL. One need not extend the embedding to the actual field of invisible angles. Combined with R3's reflected real side-kernel theorem, this gives a new inertia inequality (GI), stronger than the old rank bound in its saturated t=0 regime. It applies to eleven of the twelve unresolved pairs in C13, subject to the stated complementary-topology hypotheses. For the connected square/octagon W=2 infinite-reflection residual, the exterior real form is in fact hyperbolic over Q(sqrt(2)).
3. **Robust orbit Hall capacity (OHC).** This extends FPROP/MFPROP beyond unit propagation, works for arbitrary Jordan parents and fixed motions, and supplies a finite certificate of nonrealizability with no zero-area seam assumption. Tight Hall sets also propagate forced/forbidden open collars. An exact example demonstrates a strict gap from singleton propagation.

No complete new pair exclusion, exact minimum, or reduction in the cardinality of C13 is claimed in Round 01. The new inequality excludes a general class of saturated *formal profiles*; this round has not established that each such class occurs among the still-live profiles of the twelve pairs. The square/octagon residual is further constrained, not closed. All proofs are paper-level relative to the pinned exterior interface and standard algebraic topology. No Lean run, independent referee review or claim of literature priority.

## 1. Fixed inputs and interface

Immutable source directories (the round files were retrieved at these pins; headings and relevant arguments were selected rather than re-auditing every proof):
- [Bounds R1–R9](https://github.com/tara-sooo/math/tree/cc67fc2ec9411ba628c603bdaa72fcf87f6041da/research/regular-polygon-dissection-bounds). R1 §§1.3–1.4,7.1–7.3 supplies the owner surface, finite exterior, RDIM/RPIECE and local-coefficient area identification. R2 §§2.2–2.4 supplies HD/DFA_ext/GENRANK. R3 §6 supplies REAL, RSKR and RHKR. R8 §7 and R9 §§3,11–13 specify the current octagon residual, CORE-AB, general open-set propagation and final C13 (the intermediate checkpoint in R9 §2 is superseded).
- [Dudeney direct shortening DR1–DR4](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening). DR1 supplies exterior-only returns; DR2 the height extension; DR3 the intrinsic split Hermitian plane; DR4 endpoint incidence and ordered kernel constraints. In particular the split two-dimensional preserving plane is an earlier result, not a discovery of this round.
- [Curved/polygonal equivalence R1](https://github.com/tara-sooo/math/tree/ef369e075b06c29bd6dd6d85f8bf5deb18d1d974/research/curved-polygonal-dissection-equivalence). Unrestricted equality of minima is not established; fixed-motion conversion can fail already with three pieces. We do not use conversion.
- [Construction R1–R3](https://github.com/tara-sooo/math/tree/2f7c7e546cf7ef506cc49b1693ab7b5e91772cb3/research/regular-polygon-dissection-constructions). R2 §4 and R3 §2: FPROP/MFPROP are necessary fixed-motion propagation tests, not exclusions for unspecified motions. R1/R2 have exact construction witnesses, not a new improvement of the upper numbers.

Inherited data: D3 is empty for distinct regular polygons; d(3,4)=4, and

    C13 = {(3,4),(3,5),(3,6),(3,8),(3,9),
           (4,5),(4,6),(4,7),(4,8),(4,10),
           (5,6),(5,10),(6,8)}.

These are inherited paper results (not attributed to Lean). R9 contains EX09={(3,7),(6,7)}. We do not presume that the desired singleton classification is true.

Use the R1 closed owner surface X, with chi(X)=4-2k. The two connected level graphs with their cap disks are joined by the k owner cylinders. Collapse the two level spaces to the two vertices of a graph and use the cylinder height as its edge coordinate. This defines a map

    p:X -> Gamma,  Gamma = two vertices joined by k edges,
    F=pi_1(Gamma), rank F=k-1.

The induced map on fundamental groups is surjective: traverse any cylinder between its levels and connect the chosen crossing points within the connected level graphs. Collapsing a cap has no effect. The individual relative linear owner motions give a representation of F in O(2). Its determinant pulled back to X is the orientation character (the cap and level orientations are fixed by their planar charts and each cylinder gluing records the determinant). This is the owner graph underlying R2 GENRANK and R9 CORE-AB.

Let N be the union of the two exterior caps and all finite exterior bands, embedded as in R1, with possibly two connected components. Write P for the disjoint union of the closed complementary surfaces and C=boundary N=boundary P. These are genuine finite compact surfaces, including uncut owner annuli; only the finite exterior-return interface is required.

The linear local system E on X is the pullback of the rank-two representation on Gamma. On N its holonomies are the actual exterior linear returns. Its determinant line is the orientation line of X. Use the associated oriented determinant pairing, with the same cap signs as in R1 §7.2. On a compact surface Y with boundary define

    H_par(Y;E) = im(H^1(Y,boundary Y;E) -> H^1(Y;E))
               = ker(H^1(Y;E) -> H^1(boundary Y;E)).

For a closed Y take ordinary H^1. On H_par use the symmetric bilinear form obtained by taking a relative lift of the first class, cup product with the second, determinant pairing on the fibers, and evaluation on the relative orientation fundamental class. Both the cup degree and the determinant pairing contribute a minus sign under exchange. The result is symmetric. It is independent of relative lift by the boundary restriction condition. Poincaré–Lefschetz duality makes the induced form nondegenerate: the radical of the relative-to-absolute pairing on the image is precisely removed by quotienting the kernel of that map.

R1 §7.2 identifies the exterior area form with this form on H_par(N;E): the cap quotient is obtained by filling boundary circles, or retaining the punctures with nonidentity rotation; these puncture circles are acyclic. The degree-one relative condition fills identity vertices. The zero-short-edge cocycles on truncated caps are precisely compatible paired vectors modulo coherent endpoint potentials. Triangulating each cap and summing determinants yields its directed double area, with the universal normalization of R1. This identification works over any characteristic-zero real coefficient field containing the visible matrices, by the same finite cellular argument. We use the symmetric form normalized so that its diagonal quadratic expression is the directed double area (a common positive factor would not change any result).

## 2. OWL: a maximal isotropic space from the free owner graph

### 2.1 Closed-surface form

Let K be a real field containing the matrices of a representation of F with determinant character as above. For now it can be the field of the actual representation. Let d=dim_K H^0(X;E), equal to dim H^0(Gamma;E) by surjectivity. Let

    V=H^1(X;E),
    L=p^* H^1(Gamma;E) subset V.

The map p^* is injective in degree one. Indeed H^1 with a flat local system in degree one is crossed homomorphisms of the fundamental group modulo principal crossed homomorphisms. If a crossed homomorphism becomes principal after pullback by a surjection, the original is principal with the same principal vector. This argument does not require X to be aspherical.

For the graph, Euler characteristic gives

    dim L=2(k-2)+d.

For X, local duality and determinant identification give dim H^2(X;E)=d. Its Euler characteristic with a rank-two system is 2 chi(X), hence

    dim V=4k-8+2d=2 dim L.

The form on V is nonsingular by Poincaré duality. The cup product of two graph classes vanishes because H^2(Gamma; det E)=0. Naturality then proves L is totally isotropic. It has half the dimension, hence L=L^perp. In particular the closed form is hyperbolic (metabolic, over K, not merely zero real signature). This uses the *maximal* free rank supplied by the physical owner surface; for a general surface-to-graph map with smaller free rank only isotropy follows.

### 2.2 Cutting theorem with local coefficients

Let

    U=im(delta:H^0(C;E) -> H^1(X;E))

be the Mayer–Vietoris connecting image for X=N union P. Use small collar thickenings for the open cover if needed. Exactness says U is the kernel of restriction to N and P. The cup-product adjointness identity for a boundary connecting homomorphism gives

    <delta a,b>_X = +/- <a,b|_C>_C

with the usual component boundary signs. The right side uses the determinant pairing H^0(C;E) x H^1(C;E) and the circle fundamental classes. One way to see the identity is to extend a representing degree-zero cochain across a collar, take its coboundary, and evaluate its cup product with b on the collar relative fundamental chain. The two sides away from C cancel by the coboundary formula; the remaining evaluation is the restriction to C. Equivalently this is naturality of Poincaré duality for the inclusion of the two-sided circles. Each circle pairing is perfect by local duality (the orientation line restricts trivially on a two-sided boundary circle). Consequently

    U^perp=ker(H^1(X;E) -> H^1(C;E)),   U subset U^perp.

Mayer–Vietoris restriction now induces

    U^perp/U  ~=  H_par(N;E) direct_sum H_par(P;E).     (CUT)

Injectivity is MV exactness. Surjectivity holds because any two parabolic classes have identical (zero) restrictions to C. For the forms, a class in U^perp lifts to H^1(X,C;E), whose two restrictions are relative classes on N and P. Evaluate its product with a second class on the relative fundamental chain split along C. This is exactly the sum of the two parabolic pairings with induced orientation-line signs. Thus CUT is an isometry, not just a dimension formula.

An isotropic reduction of a hyperbolic form is hyperbolic. More precisely

    L_red=((L intersect U^perp)+U)/U

is isotropic in U^perp/U and has half its dimension: rank of the pairing L x U is dim U-dim(U intersect L), since L=L^perp; hence dim L_red=dim L-dim U. In particular

    [Q_N]+[Q_P]=0 in the Witt group W(K).              (OWL)
    sig(Q_N)=-sig(Q_P) at any real realization of K.

Here Q_P is the orthogonal sum over complementary components, and sig means p-minus-q. The conclusion holds also if N is disconnected, X is nonorientable, or E has parallel sections. No complex orientation cover is needed.

### 2.3 Exact affine-period relation, not only a scalar area cancellation

Write A=H_par(N;E), B=H_par(P;E). Identify L_red with its image R in A direct_sum B under CUT. Define

    K_A={a:(a,0) in R}, K_B={b:(0,b) in R}.

These are isotropic. Since R=R^perp, orthogonal to its projection onto A is exactly K_A; likewise for B. Thus the projections are K_A^perp and K_B^perp. The relation induces an anti-isometry

    K_A^perp/K_A  ~=  K_B^perp/K_B.                    (REL)

Indeed choose b with (a,b) in R; the coset of b is independent of choices, and changing a by K_A does not change it. Surjectivity and injectivity follow from the definitions; isotropy of R gives opposite pairings. This is the standard reduction argument written here to retain all kernels.

Interpretation in this problem: translation parts of affine representations with fixed linear owner matrices are precisely crossed homomorphisms of F with coefficients E, up to a global translation. On a boundary circuit, a formal affine word has a fixed point iff its translational crossed-homomorphism restriction to that circle is principal, i.e. zero as a circle cohomology class. In particular a nonidentity rotation automatically has a fixed point; an identity linear word needs zero translation.

On the exterior band graph, choose cap chart origins. The affine return maps are represented by their linear and translational parts. A matched formal endpoint assignment gives a fixed point of each boundary circuit; conversely, choose such a fixed point on every circuit and propagate around the circuit by the return maps. This supplies consistent cap endpoint coordinates, hence compatible directed cap differences and cap closure. Changing choices at identity circuits changes coherent vertex potentials. In local affine charts the cap endpoint coordinates are primitives of the vector cocycle; their differences on a band are the return translation cocycle. This is the Čech/cellular identification with the restriction of the graph crossed homomorphism to N, up to the harmless common convention of sign of translation cocycles. Thus the formal affine period pairs are exactly the restrictions of L intersect U^perp, namely R. This is a statement about linear endpoint feasibility with fixed matrices, not about embedded caps, positive side lengths, interiors or actual pieces. If all complementary parabolic groups vanish, the full feasible exterior period image is a maximal isotropic subspace of the exterior form, not merely a set of vectors satisfying one quadratic equation.

The original HD cancellation for disks, annuli and Möbius bands is recovered from this argument without separate formulas for affine height lifts. For general P the lost area is precisely its parabolic pairing; REL describes the whole linear relation through which it can be lost. This also explains why a two-scale subplane need not split inside a larger split exterior form.

### 2.4 Exact topological defect dimension and a separation criterion

For a connected compact complementary surface P_j with nonempty boundary, let

    d_j=dim H^0(P_j;E),
    b_l=dim H^0(C_l;E) for its boundary circles.

Then

    dim H_par(P_j;E)= -2 chi(P_j)+2 d_j-sum_l b_l.     (PDIM)

Proof: H^2(P_j;E)=0 by duality, so h^1=d_j-2chi. The relative exact sequence shows that the rank of restriction to H^1(boundary P_j;E) is sum b_l-d_j, since H^2(P_j,boundary P_j;E) has dimension d_j and the next absolute H^2 is zero. Subtract. Every boundary holonomy is orientation-preserving, so b_l is 0 or 2. Always d_j<=b_l. For a disk the group is zero; for an annulus the two boundary groups and the global parallel group have the same dimension, giving zero. On a Möbius band the core reverses orientation, its linear matrix is a reflection, d_j=1 and the boundary has identity linear holonomy (b_l=2), giving zero. Thus

    every chi(P_j)>=0 => Q_N hyperbolic over K.        (LOW-TOPO)

For chi<0 the formula gives the exact dimension budget, not an assertion that the form is definite or split. For example a one-holed orientable torus with a nontrivial rotation character has identity boundary linear holonomy, d_j=0, and parabolic dimension zero; with the trivial character it has dimension four. This recovers the distinction behind R3's translation-parallelogram defect. More generally the criterion H_par(P)=0 replaces case-by-case vanishing conditions, and depends only on linear holonomy and topology, not on affine centers.

For arbitrary P, if h_N=dim A and h_P=dim B, OWL gives p_N+p_P=q_N+q_P=(h_N+h_P)/2, and |sig(Q_N)|<=h_P. A subform of the exterior of positive index a and negative index b forces a<=p_N, b<=q_N. REL and PDIM therefore give finite capacity bounds for all k.

A field-separation version: suppose actual cap directions and owner matrices lie in K and the formal collinear side equations are K-linear with two overall real scales X,Y. Suppose A_0,B_0 in K are the positive reference directed double areas, and the actual scale ratio Y/X is not in K. The projection of the linear formal solution space onto (X,Y) must have dimension two (otherwise its nonzero K-defined line would have K-valued ratio). Choose two formal solutions with scale axes and their K-span. Their exterior form is A_0 X^2-B_0 Y^2. By REL its negative is the form on their complementary periods. In particular the complementary form must contain both a positive and a negative direction. If it is zero or semidefinite, the dissection is impossible. At an embedding of K into R sending A_0/B_0 negative, it must contain a two-dimensional definite subspace of the opposite sign. This extends the field-separation perspective to higher-rank complementary defects. The criterion assumes the actual coefficient field or an independently established linear feasibility family; it is not legitimate to replace the invisible owner matrices when testing formal affine endpoint solvability.

## 3. FVG: signature transport without a real embedding of the hidden coefficient field

The preceding field statement can be sharpened for the *exterior quadratic form* even when the actual owner matrices are not defined over a totally real field.

**Theorem (FVG).** Suppose every component of N has finite image of its linear holonomy in its own reference chart. Let K be a real number field containing the visible transport matrices in these charts. For any embedding sigma:K -> R, the conjugated exterior local system is the restriction of a real orthogonal representation of F with the same determinant character, up to orientation-compatible local-system isometry on each component of N. Moreover the dimensions of the parallel groups of every complementary component and boundary circle can be retained. Hence OWL, PDIM and the resulting signature bounds apply to the conjugated exterior form.

Proof. The actual linear image G of F is finitely generated. Its rotation subgroup T is abelian and finitely generated (index at most two). As a subgroup of SO(2), its finite torsion subgroup is cyclic, so T=T_tor direct_sum Z^r. If G is mixed, choose any reflection s; its square is one and it conjugates rotations to their inverses, so G=T semidirect <s>.

Transport the visible loop groups to a common basepoint using actual paths. An orthogonal chart change conjugates rotations either to themselves or their inverses; hence the finite cyclic group T_vis generated by all visible rotations is a subgroup of T_tor, with matrices in K even when the transports between components are unknown. The embedding sigma sends its generator to a rotation of the same order, i.e. its q-th power for q coprime to |T_vis|. The order is unchanged by injectivity of sigma. Extend q to q' coprime to |T_tor| and congruent to q modulo |T_vis|: for primes dividing |T_vis| coprimality already holds, and for the others impose residue 1 modulo each such prime using CRT. Map the torsion generator to its q'-th power and fix a chosen basis of the free summand. This is an automorphism of the abstract rotation group. In the mixed case send s to itself (or to any chosen reflection axis), extending by the inversion action. This defines an injective real orthogonal representation of G and hence a representation of F. It preserves the determinant character. It does not require sigma to extend to the field generated by the original free angles.

For each N component use its original orthogonal chart change from the common frame. Every rotation in its new local holonomy now equals the sigma-conjugated rotation. If the component has a reversing loop, choose one such loop. Its new reflection may have a different axis from the sigma-conjugated one, but any two plane reflections are conjugate by a proper rotation. Apply this additional proper rotation in that component's chart. It leaves all rotations unchanged; every other reflection is the product of a rotation and the chosen reflection. Thus the complete local holonomy representations agree. Flat local systems are isomorphic from their based representations; these isomorphisms preserve the determinant/orientation pairing, since the additional chart changes are proper rotations and the original orientation conventions are retained. This argument applies independently on disconnected components. The conjugated exterior form is isometric to the new restricted form, by the finite cochain construction in §1.

For a subgroup of O(2) its fixed-vector dimension is 2 if trivial, 1 if generated by one reflection, and 0 otherwise (a nonidentity rotation fixes no nonzero vector). The injective group map preserves all three alternatives for every subgroup, in particular the complementary and boundary groups. Apply §2 to the new representation. QED.

For regular polygons the finite-visible hypothesis holds: if N is connected, align one cross return by chart choice. Each visible return sends a directed side tangent to a signed directed side tangent, and its determinant is known, so its orthogonal matrix has entries in a real cyclotomic field. The rotations are roots of unity. If N is disconnected, choose reference directions separately on the two cap polygons; all same-cap returns have rational-angle matrices in those local charts. This argument needs only finite exterior pair data, not rationality of the actual hidden owner matrices.

A useful stronger field variant: whenever there is a homomorphism of the actual linear image into O(2,K) fixing the visible representation up to pairing-preserving K-chart changes, apply OWL directly over K to that replacement. In a connected exterior case with one additional infinite rotation u and G=(T_vis direct_sum <u>) semidirect <s>, s visible, the retraction u -> 1 fixes the visible group and is defined over the visible matrix field. This proves a Witt identity over that field, not only real signatures. It does not imply that the actual affine translation cocycle can be retained after retraction. Such a step would be unjustified and is not used.

## 4. A new side-rank/inertia inequality

### 4.1 Real side-kernel capacity at a conjugate

Use R3 §6 REAL notation exactly: e paired intervals, unsigned incidence M, signed occurrence incidence S; N_x=ker_Q M, N_y=ker_Q S; U=M^(-1)(span_Q{b_1,b_2}). The two rational side demand vectors b_1,b_2 come from the two cap scales. A genuinely irrational scale ratio ensures both demands have rational lifts. For compatible assigned steps d x_e+Jd sigma_occ y_e, x in U and y in N_y, the real exterior form restricts to

    Q(x,y)=A_0 X^2-B_0 Y^2+T(x,y),
    Mx=X b_1+Y b_2,

with rational bilinear T and the actual endpoint orders/signs. Set rho=rank T|_(N_x x N_y), rho'=rank T|_(U x N_y), t=rho'-rho in {0,1,2}. These are rational combinatorial ranks, unchanged at any conjugate. R3's block elimination puts the restriction into rho' hyperbolic real planes, a remaining scale form A_0 X^2-B_0 Y^2 on a rational subspace of dimension 2-t, and a radical. Specifically the invertible mixed block is [[D,C],[C^T,0]], whose inverse has zero top-left block; the scale restriction on the left radical is therefore unchanged.

Suppose a real embedding of the visible field sends A_0/B_0 negative. Then the remaining scale form is definite of dimension 2-t, with sign depending on the embedding. The restriction of the conjugated exterior form has inertia, in some order,

    (rho+2, rho+t).                                   (CONJ-INERTIA)

This is valid for preserving as well as reflecting returns; only real x,y and the signed occurrence incidence have been used. It does not substitute complex scales in an antilinear return.

If all complementary components have chi>=0, FVG and OWL force the conjugated exterior form to be split. In the R2/R3 defect notation

    h_N=4k-8-2 D_def+2d0,
    D_def=L_neg+z_nd,
    d0=dim exterior parallel sections (summed over N components).

Here L_neg is the sum of negative Euler magnitudes and z_nd the number of identity-holonomy nondisk boundary circuits. Thus the following is necessary:

    rho+2 <= h_N/2=2k-4-D_def+d0,
    rho+D_def+6-d0 <= 2k.                             (GI)

Equivalently k>=ceil((rho+D_def+6-d0)/2). Compare old RHKR, rho+ceil(t/2)+D_def<=2k-5+d0. GI is stronger by one unit in the unrounded inequality when t=0 (and equal when t=1 or2). It is strictly stronger as a profile test in the saturated t=0 class, whether or not the rounded k bound increases. In particular at k=4 and d0=0, GI demands rho+D_def<=2, excluding all profiles with rho+D_def=3,t=0 left admissible by RHKR alone. This is a simultaneous structural exclusion, not a claim that any specific remaining matching has this inventory. For negative-Euler complements use the more general capacity

    rho+2 <= max(p_N,q_N) <= (h_N+h_P)/2,

or the exact opposite complement index from OWL if known. FVG preserves h_P by PDIM. No sign statement about a higher-rank complement is assumed.

### 4.2 Exact scope in C13

For a unit-side regular j-gon the double area is A_j=(j/2) cot(pi/j). Let ell=lcm(4,2m,2n). The real part of Q(zeta_ell) contains the reference quantities and visible entries (enlarge the real cyclotomic field for any chart choice if necessary). If gcd(q,ell)=1 and q=1 mod4, the root substitution zeta_ell -> zeta_ell^q fixes i and sends cot(pi/j) to cot(q pi/j). The sign is positive iff 0<q mod j<j/2. Thus a sign mismatch is a certificate of a negative real conjugate of A_m/A_n. In particular the scale ratio is irrational. The following small exact number-theoretic check lists q witnesses (not a matching enumeration):

| Pair | ell | q |
|---|---:|---:|
| (3,4) | 24 | 5 |
| (3,5) | 60 | 13 |
| (3,6) | 12 | none |
| (3,8) | 48 | 13 |
| (3,9) | 36 | 25 |
| (4,5) | 40 | 9 |
| (4,6) | 24 | 5 |
| (4,7) | 56 | 5 |
| (4,8) | 16 | 5 |
| (4,10) | 40 | 9 |
| (5,6) | 60 | 13 |
| (5,10) | 20 | 13 |
| (6,8) | 48 | 13 |

For (3,6), the unit-area ratio is 1/6, so no negative real conjugate exists. An embedding of the real cyclotomic subfield extends to an embedding of a larger real cyclotomic reference field. The table is verified by the displayed residue test; e.g. for (5,10), q=13 gives residues 3 and 3, on opposite sides of the respective half-side counts.

Consequently GI is available for eleven of the twelve unresolved pairs whenever their complementary topology is nonnegative-Euler, with their actual reflected or preserving ordered data. It also applies to Dudeney and infinitely many other pairs; nothing here excludes its known four-piece construction. We have not obtained a global inequality forcing rho+D_def>2 for the actual four-piece residuals. Such an inequality would require more than just the conjugate sign of the area ratio. In particular we must not report eleven pair exclusions from this table.

### 4.3 Specific unresolved square/octagon profile

R8 §7 and R9 §3 leave a connected W=2 disk-plus-annulus profile with reflecting exterior and infinite actual linear group. The visible rotation subgroup has order 4 or 8 and a visible reflection s. R9 proves that G=(T_vis direct_sum <u>) semidirect <s> for an extra infinite-order rotation u, with nonidentity annulus core rotation in 2T_vis. In the aligned reference charts the visible matrices lie in K8=Q(sqrt(2)). The retraction u -> 1 of §3 fixes the visible linear holonomy. Since disk and annulus have zero parabolic groups for every representation, the actual exterior *real* area form is hyperbolic over K8, with real dimension eight (e=7, two cap faces, three circuits of which two nonidentity, and no parallel section).

Thus it must be isometric over K8 to four hyperbolic planes, not just have zero real signature at both embeddings. A full determinant or Witt invariant incompatible with this is an obstruction even when the actual u is algebraically constrained and DFA_ext cannot be applied. This is a genuine new necessary condition in the pinned infinite-reflection residual. It does not force its real two-scale subplane to be split, and the definite two-dimensional conjugate alone fits within four positive (or four negative) dimensions. No calculation of a nonsplit exterior Witt invariant for a specific live profile is supplied here.

## 5. OHC: robust finite Hall certificates for arbitrary Jordan parents

This part is independent of the exterior-return theory. Let S,T be compact Jordan regions (or more generally regular closed parents with nowhere-dense boundaries), and fix isometries f_1,...,f_k. In a realizing partition P_i, P_i=closure(int P_i), and the same holds for f_i(P_i). Each individual boundary is closed nowhere dense, even when it has positive measure.

Let G be the countable group generated by the f_i (one may change placement gauges first). Remove from the plane all G-translates of the parent boundaries, and fixed-point sets of every nonidentity element of G. The remaining invariant dense G-delta set D exists by the Baire theorem: a nonidentity plane isometry fixes at most a line or a point, or nothing. If a dissection exists, also remove all G-translates of all source and target piece boundaries, obtaining another invariant dense G-delta set D*. This is a category argument, not a null-area argument.

For x in D define a locally finite bipartite graph with

    left vertices g in G with g(x) in int S,
    right vertices h in G with h(x) in int T,
    labelled edge g -- f_i g if f_i g is a right vertex.

Distinct group elements act distinctly at x by its trivial stabilizer. Multiple labels for the same pair of vertices are allowed; neighbors count distinct vertices, not labels. For x in D*, a genuine dissection gives a perfect matching: the unique source owner sends each source vertex to its target, and target ownership uniquely determines the inverse. All images remain in the orbit.

**OHC (robust word Hall necessity).** For every x in D and every finite set A of left vertices,

    |{ f_i g : g in A, 1<=i<=k, f_i g(x) in int T }| >= |A|,    (HALL-L)

and symmetrically for finite right sets using inverse motions.

Proof: if a strict deficiency occurs, the finitely many tests g(x) in int S and f_i g(x) in/out of T have strict margins, since x avoids all parent boundary preimages. They persist on an open neighborhood of x. Equalities in the neighbor set are identities of isometries, not coincidences at one point; hence they also persist. Pick x' in that neighborhood and in D*. The same deficiency contradicts its perfect matching. QED.

The criterion can be stated without constructing D: take a finite word set A of distinct isometries, an open parameter cell where their images lie inside S, and where all possible neighbor images have strictly decided parent membership. Count distinct group words as actual isometries. A deficiency is an exact obstruction on that cell. It is important not to count accidental collisions at a point of nontrivial stabilizer as robust word identities. For polygon parents and specified algebraic motions, all membership and equality tests in such a finite certificate are exact algebraic half-plane and matrix/translation tests. For uncertain motion parameters, word *identities* must persist on the claimed parameter family; strict geometric margins alone do not preserve accidental algebraic identities between different words.

Conversely, for a fixed x in D the two finite Hall conditions imply existence of a perfect matching of this countable locally finite orbit graph. To see this, finite Hall on the left gives an injection along edges covering every left vertex by compactness of the product of finite neighbor choices (finite subfamilies use the finite Hall marriage theorem). Do the same on the right; the Cantor–Bernstein construction alternates these injections and gives a bijection using only their edges. The empty or finite cases are included. This is a characterization of the pointwise orbit matching relaxation, not of Jordan dissections. Choosing matchings orbit by orbit need not give measurable, connected or closed pieces. We do not claim a converse to OHC for geometric partitions.

### 5.1 Strict strengthening of MFPROP

Take identical rectangular parents S=T=[0,5] x [0,1]. Fix four translation motions with horizontal displacements -3,-1,1,3. On every generic horizontal orbit there are five interior points at horizontal coordinates r,r+1,r+2,r+3,r+4 (0<r<1). Every allowable displacement is odd. Every even-index source vertex has precisely the two odd-index target neighbors; every odd-index source vertex has the three even-index target neighbors. Every target and source vertex therefore has at least two choices. On the full parent interiors, including the integer vertical slices, the original overlap-availability count is at least two; no nonempty open cell has a forced singleton initially. The R9 §11 open FPROP rules with empty required sets produce no initial forced region (all possibly exceptional boundary points cannot generate a nonempty open singleton). The three even-index source points have only two target neighbors, a strict Hall deficiency on the open cell (0,1)x(0,1). Hence no exact closed-Jordan realization with these four specified motions exists, despite the complete absence of singleton propagation. The parents themselves of course have a one-piece dissection using the identity; this is a fixed-motion negative control, not a claim about their minimum.

### 5.2 Tight Hall propagation and topology

Existing open forbidden sets E_i and required collars U_i from R9 §11 can be incorporated by deleting edges forbidden by these certificates, and restricting the source and target incident choices of a required edge. On any open cell with finite fixed-word membership tests and certified deletions, the same Hall argument applies. A tight set A with |N(A)|=|A| reserves every neighbor in N(A) for A in every matching, so edges from outside A to N(A) are impossible. The reverse tight-set rule is identical. If a residual choice is unique, it is forced. These rules extend unit propagation to arbitrary finite subsets without specifying a full matching.

To turn this into sound open-set certificates for actual closed pieces: if a candidate label is forbidden at all generic points of an open region, its piece interior has empty intersection with the region by density; its closed Jordan piece also has empty intersection because it is the closure of its interior. If a label is forced at all generic points of an open region, closedness puts the whole region in the piece, hence in its interior. Thus tight-set propagation outputs the same kinds of U_i,E_i as R9, including positive-area seams. Iterate any finite number of steps.

There is also a topology-aware terminal criterion: if two nonempty required open regions of one owner lie in distinct connected components of int S minus its certified forbidden open set, no realizing Jordan piece exists, because its interior is connected and avoids that forbidden set. This may exploit barriers not detectable by scalar length equations. Source and target statements agree after applying f_i.

OHC gives a precise fixed-motion counterpart to OWL: the latter describes a linear period relaxation, the former a discrete orbit matching relaxation with tight-set constraints and open connectedness. Both are necessary, neither independently sufficient. The future challenge is to bound the Hall witness complexity uniformly over continuous motion families using exterior anchor data; no such bound is proved in Round 01.

## 6. Consequences, limitations and next mathematical tests

- OWL is a uniform proof of the split-form statement for all nonnegative-Euler complementary topologies, including arbitrary numbers of disks/annuli/Möbius bands and arbitrary owner linear groups. It explains the role of the free owner group, local-coefficient cup product, and the height defects simultaneously. It does not replace the finite exterior supply, angle/Euler resources or the actual endpoint constraints.
- The precise complementary period relation REL can be used with side-kernel ranks: instead of asking only for vanishing area, compute the maximal isotropic relation or its projection and test the scale subspace. For a fixed group representation these are finite cellular linear algebra calculations. They are not a new enumeration of C13.
- FVG removes hidden-angle algebraicity from the signature argument. It cannot be used to transport affine fixed-point equations to a new linear representation. It also does not imply that vanishing real signatures alone makes a form hyperbolic over its original number field. The separate field-retraction criterion is required for the latter statement as used in §4.3.
- GI strengthens the all-k real rank bound in a precise saturation regime and gives a common filter for eleven unresolved pairs. A new numerical lower bound requires proving that *all* profiles for a pair violate a necessary condition; that has not been achieved.
- OHC supplies a strict finite improvement over singleton propagation, with a robust negative control. Fixed-motion or parameter-cell exclusions are not unrestricted lower bounds.
- Most promising next tests: (i) compute the Witt classes of the actual finite-visible exterior systems from their boundary holonomy and topology, without enumerating matching patterns; (ii) derive a lower bound on rho+D_def or the conjugated inertia in terms of side-group and angular resources; (iii) exploit the affine-period relation to constrain the physical owner motions before Hall propagation; (iv) search for counterexamples to a proposed uniform lower bound, including the exact known Dudeney witness and the existing four-piece candidate constructions. For (3,6), whose scale square has no negative conjugate, a different arithmetic obstruction or a genuine construction remains possible.

Final status: the inherited C13 and its twelve unresolved non-Dudeney pairs remain unchanged. The conjecture d(m,n)=4 iff (m,n)=(3,4) is neither proved nor disproved here. The proved results are OWL/CUT/REL/PDIM, FVG/GI, the visible-field Witt requirement in §4.3, and OHC with the finite Hall negative control. Standard ingredients are cellular local-coefficient Mayer–Vietoris, Poincaré–Lefschetz duality, cup-product naturality, elementary Witt reduction, finite Hall marriage, compactness, Cantor–Bernstein and Baire category; the contribution is their combination through the pinned geometric owner interface and the resulting constraints. No claim of new general topology or matching theorems is intended. Existing branches and Context are read-only in this round.
