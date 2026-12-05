# Follow-up 05: reduced proof splice and topological restrictions on the two remaining regimes

Parent independent audit 366cf3ae880c4596725698031eadac21ee931ac0.
Compression pin 7c6333b9a859903d23d6d8aa7310a9a4ff391139; formalization pin 8509c389cb7720d36a5f81702d9fdb00ebf4b394.
Paper derivation; no new finite checker, Lean build, kernel evaluation or literature-priority claim.

## 1. A single remaining exterior sign target

Under the unchanged original Jordan/reflection model, FOLLOWUP-05-MIXED-INFINITE.md excludes mixed signs with infinite-order relative rotation, independently of residual saturation. For the remaining sign patterns we now show:

    In any hypothetical dissection, every refined exterior-return
    word has orientation-preserving linear part.              (P)

This is a useful reduction toward contradiction, not a conclusion that such a dissection exists.

If all original motion determinants agree, every relative group element preserves orientation, so (P) is automatic. If the original signs are mixed, gauge by a majority-sign motion and write the relative linear group using one preserving multiplier lambda and one reversing multiplier mu. By the new theorem lambda has finite order. Align S by a relative word using the positive-length actual T-to-S return. All exterior unit directions are then rational angles in the T frame.

Suppose any actual exterior return word reverses orientation. Its multiplier has the form lambda^j mu; since it takes one rational-angle unit tangent to another up to sign, lambda^j mu is a root of unity. Because lambda is a root of unity, so is mu. Thus the entries of all original relative linear matrices in this aligned frame belong to some finite real cyclotomic field K0 containing sqrt(3). Postcomposing the target by the alignment word also has entries in this field, so the actual congruences after alignment still have their linear parts over K0. Translations are arbitrary.

To conclude the contradiction, use R4 finite residual saturation and R5 finite retained actual arc matching, and the previously established analytic Connected theorem and synchronization of FOLLOWUP-04-SYNCHRONIZED.md. We recall why synchronization removes any need for direction control of internal pass carriers. Every selected straight subsegment and every residual actual arc W is now a whole atom across congruence; every internal atom in a placement has a whole opposite shared twin. The same intrinsic vertex list is used across the two placements. Choose a K0-linear projection ell:R->K0 fixing 1 and killing a=3^(1/4); it exists because a is not totally real algebraic (Eisenstein X^4-3), whereas K0 is. Apply it coordinatewise to P.

For each actual directed atom with endpoints p,q use det(P(p),P(q)). Sum around every owner cycle. Under a congruence A p+b with A over K0, the translation terms telescope on the whole cycle and det(A) is canceled by the reversal of positive Jordan traversal under reflection. Across each placement's internal whole twin the two endpoint determinants cancel exactly. Thus the projected exterior sums agree. The only subdivisions that need telescoping now are the exterior side subdivisions, along K0-directions; all internal pass subdivisions are ALREADY intrinsic matching atoms and are never merged back. The projected T remains a translate of its original shape and has double area 2sqrt(3), while S's edge steps (a times K0 unit vectors) vanish, giving zero. Contradiction.

This proves (P) with all Jordan and reflection hypotheses unchanged. It also eliminates the all-preserving linear subgroup of finite order in the uniform-sign regime, since the same projected determinant proof applies (all relative matrices have rational angles) without any reversing pair. No direction-field propagation to internal run lines or three-event phase readout is needed for this final algebraic step.

## 2. A strictly shorter complete computational splice (not an enumeration-free completion)

The original R3 finite claim proves Half, Anchor, Connected for the old whole-carrier leaves. It is sufficient to retain ONLY its Anchor conclusion to close the new route.

Indeed an old Anchor pair is an actual same-placement pair of exterior leaves with forward positive endpoint order. Its actual affine transport is orientation reversing, by the same-placement orientation formula. Its whole-carrier path contains no internal unmatched overlap: all nonterminal internal matches are whole. Thus for every point in its open starting exterior leaf the same finite C/I itinerary returns to the old partner; after synchronization, its refined subintervals (if any) are paired by that very word. In fact the whole old exterior-to-exterior path meets no through-pass point in the interior of a whole matched carrier; hence no singular exterior starts occur on this path. It is enough that some positive-length refined pair inherits the orientation-reversing transport. This contradicts (P).

A complete alternative paper chain with the earlier finite computational premise is now:

1. R2 actual topology, selected straight skeleton and weighted area for arbitrary positive boundary measure, with the existing <=2 piece exclusion and four-piece upper witness.
2. Residual-free straight first return, actual T/S alignment, boundary annulus surface and new graph-cohomology/endpoint proof of mixed infinite-order exclusion.
3. R4 finite residual theorem and R5 actual retained diagram (if still needed).
4. Analytic Connected and finite pass synchronization (or the older projected determinant with direction propagation, if preferred).
5. Projected endpoint determinant contradiction whenever all relative matrices are rational angles. The synchronization version needs only the exterior line directions. Thus hypothetical exterior returns all preserve.
6. Old finite claim Anchor alone gives a reversing refined exterior return, contradiction.

This genuinely removes Half and the finite-claim Connected conclusion from the endgame and replaces the old simultaneous three-event rational phase proof by the one sign test plus the new mixed-infinite theorem. It retains the old finite claim as a premise; it does not claim a shorter already-evaluated Lean program or a shorter total proof in lines (new topology may be more expensive to formalize). The analytic Connected result still serves as a prerequisite for the finite synchronization path; that is distinct from consuming the finite checker's Connected output.

The remaining enumeration-free target can be unified into ONE statement: in an actual fully synchronized exterior diagram satisfying its true geometric contact constraints, not all exterior return words preserve orientation. A direct proof of this statement, together with §§1–2's noncomputational components, closes the full theorem without the finite checker. Equivalently it is sufficient to eliminate the two remaining algebraic sign families below by any direct invariant. We do not assert that the reduced abstract combinatorial constraints alone already imply this target.

## 3. What the new topology says about the remaining all-preserving exterior regime

All exterior directions are rational after alignment. Let N be the return-band neighborhood, as in the new mixed-infinite proof. Let q:Mhat->Theta be the map defined there. Its induced map on fundamental groups is onto, so independent graph cohomology classes pull back independently. Every cup product of two classes pulled back from the graph is zero because H^2(Theta;F_2)=0. Denote this isotropic two-dimensional subspace of H^1(Mhat;F_2) by V.

### 3.1 Uniform original signs, infinite relative linear rotation subgroup

The linear group generated by two relative rotations is a finitely generated abelian subgroup of the circle. If infinite it has a nonzero free abelian quotient (a finitely generated abelian torsion group would be finite). Take a surjection to Z, then reduce mod two. Every exterior return multiplier is a root of unity, because it transports rational-angle exterior directions. Every such finite-order element maps to zero under the free quotient. Composing the linear representation on Theta with this character gives a nonzero class alpha in V that vanishes on N.

Here Mhat is orientable genus 2; N is orientable since it is an embedded subsurface. Hence e(N) is even and <=4. If e(N)=4 the complement consists of disks (Euler formula (E) in FOLLOWUP-05-MIXED-INFINITE.md), making restriction H^1(Mhat)->H^1(N) injective. This is impossible for alpha. Therefore

    e(N) is 0 or 2,  c=m or m-2.

The old common-center, affine and fourth-root field restrictions still apply to this residual uniform-sign infinite algebraic regime. If N is planar the new rank-and-planar theorem confines all T-S intervals to one T side and makes the other two T sides entirely self-paired. For e(N)=2 this planar localization argument does not apply.

### 3.2 Mixed signs, finite relative rotation with n a multiple of 24

The earlier split-field and divisibility results reduce the mixed finite family to lambda of order n divisible by 12, with irrational reversing multiplier mu in E0(a) outside E0=Q(zeta_n), centered relative translation b and mu conjugate(b) independent over E0, all exterior return words preserving. The latter property also follows directly from (P).

If 24 divides n, both the determinant parity and the rotation exponent parity give independent homomorphisms H->F_2. The second maps lambda to 1 and the chosen reflection multiplier to 0; the defining dihedral relation conjugates lambda to its inverse and n is even. All preserving exterior words have multipliers in the group of twelfth roots of unity (all source and aligned target side directions are multiples of pi/6). Such a multiplier equals lambda^j with j divisible by n/12, an even integer. Hence both homomorphisms vanish on the exterior band's linear transports. As in the proof of FOLLOWUP-05-MIXED-INFINITE.md, their pullbacks via q are independent classes spanning V and both vanish on N.

The earlier mixed-sign all-preserving exterior argument shows N is orientable with Euler genus 0 or 2. Suppose e(N)=2. Formula (E) gives complementary deficit sum 2. The possible non-disk complements, directly from the nonnegative expression 2(b_j-1)+e_j, are:
- one annulus;
- one once-punctured torus;
- one once-punctured Klein bottle;
- two Möbius bands.

All other components are disks. This is a classification by the Euler budget of compact surfaces, not a pairing enumeration.

By relative mod-two duality, the kernel of restriction to N is the image of the first mod-two homology of the complement, as explained in FOLLOWUP-05-MIXED-INFINITE.md §3. The annulus has dimension one, too small to contain two independent duals. In the once-punctured torus the mod-two intersection form on its two-dimensional H_1 is nondegenerate symplectic. In the once-punctured Klein bottle it is nondegenerate with two disjoint one-sided cores of self-intersection one. Two disjoint Möbius bands give the same diagonal form. These descriptions follow by the standard handle/crosscap core curves, using curves in the interiors, so the intersection numbers are the same in the ambient closed surface. In these three dimension-two cases, if their images contain two independent classes they span the image of the whole homology; the intersection form on that image is not identically zero. Hence no two-dimensional totally isotropic subspace can occur. This contradicts V.

Therefore for the whole subfamily 24|n,

    e(N)=0, c=m.

Combining with FOLLOWUP-05-RANK-AND-PLANAR.md, all T-to-S transport is confined to one T side, while the other two T sides are completely self-paired with reversed order. This is a simultaneous geometric and algebraic/topological restriction, not a complete elimination of the subfamily. The parity argument does not eliminate genus one for n divisible by 12 but not by 24: exterior rotations may have odd lambda exponent there. No claim of an extra factor of two dividing n is made.

## 4. Exact remaining regimes and simplified contract

The full enumeration-free proof remains incomplete. The sign/linear cases now left (besides previously excluded common-center/discrete etc.) are:
- uniform signs, infinite linear rotation subgroup with algebraic multipliers, coefficient field containing a, and N of genus at most one;
- mixed signs, finite rotation order n divisible by 12, split-field quadratic extension, genuine glide parameters as in FOLLOWUP-03, all exterior returns preserving, N orientable genus at most one (planar when 24|n).

The entire mixed infinite-order family is excluded by the new residual-free theorem. In the two remaining regimes the synchronized diagram has at most 14 exterior intervals, at most seven length variables, just the seven nonnegative incidence row equations with demands 2 and a, no internal run rows, a T-tip tree component, all other components rank <=1, and a visible unicyclic component. Every T tip is in a single exterior endpoint class. The global return-band genus is <=1, rather than the original bound of two orientable handles. In the planar case exterior mixing and same-placement T pairing are further localized to individual sides as above. These are useful exact reductions; they are not claimed to suffice without additional argument to eliminate every actual all-preserving case.

The refined mixed-area equation of FOLLOWUP-04-SYNCHRONIZED.md remains available for the mixed finite-rotation regime. In this continuation we used cohomology and exact side transports for the successful full regime exclusion, not a purported new contradiction from that mixed-area equation. No uncontrolled positivity of algebraic conjugates is assumed.

## 5. Formalization and status

The new mixed-infinite theorem uses compact-surface mod-two duality and intersection, the elementary graph map, and finite interval counting/transport; it could be formalized separately from the existing finite checker. A combinatorial alternative to a general surface duality library is to triangulate the annuli/caps respecting the narrow bands, use mod-two relative dual cell chains, and show the core of a single complementary Möbius band has self-intersection one. This is a proposed formalization, not typechecked code.

The synchronization and rank result removes the internal run metric variables and all rank>=2 or cyclic-T components from a prospective new exterior-only finite contract; it is not a replacement executable checker yet. The existing Lean common base and every prior proof/verification artifact are unchanged. No new finite search, kernel check or literature priority investigation was performed in this continuation.
