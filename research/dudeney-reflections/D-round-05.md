# D — round 5: exclude the entire half-turn branch by spatial boundary measures

Date: 2026-12-03 JST. Continue research/dudeney-reflections-D from 21f2661d8a717a38bcd8b6093cbbd635fbb7fdaa.
Assignment: [round-05-synthesis.md at 6741d656](https://github.com/tara-sooo/math/blob/6741d656cd8cb8b5cc9268e0d4219824e407a599/research/dudeney-reflections/round-05-synthesis.md).
Main result: **No mixed-determinant common three-piece dissection has relative rotation R=-I, for ANY mirror slope.** Arbitrary affine translations, flat contacts and ordinary bends are included. Paper proof, not Lean-checked, no literature priority claim. General R!=I,-I remains open.

## Dependencies and normalization

Pinned mathematical dependencies, not new axioms:
- [B round 1](https://github.com/tara-sooo/math/blob/79f966fe42acc91be7f24c758d918c9e95c4931f/research/dudeney-reflections/B/round-01-finite-graphs.md), B2 angle-component congruence.
- [F round 1](https://github.com/tara-sooo/math/blob/c1234a36aac1367c8f3e234751876c47e3e0ea09/research/dudeney-reflections/F-round1.md), F1/F2 corner ownership and simple polygon bridge.
- [F round 3](https://github.com/tara-sooo/math/blob/274266c3acd8eb6dd58926305d5ace66a6a92439/research/dudeney-reflections/F-round3.md), F10 coefficient-field obstruction (only existence of sum of two squares needed).
- [F round 4](https://github.com/tara-sooo/math/blob/63af48a684d28c4c6b332dddded2ff400a95c8d2/research/dudeney-reflections/F-round4.md), F12.1 slice atom quotient, F12.2–3 translation branch.
- [C round 4](https://github.com/tara-sooo/math/blob/bb0d22821961c41806197a05593ee24b64f17953/research/dudeney-reflections/C-round-04.md), C18–C22 identity-rotation proof; targeted audit below.
- [Integration slope-a result](https://github.com/tara-sooo/math/blob/dfc39538eb1f823b24de777b2577ee409fd945c5/research/dudeney-reflections/round-05-halfturn-mirror-slope-a.md), specialized example superseded by D25 below.
- [D round 4](https://github.com/tara-sooo/math/blob/21f2661d8a717a38bcd8b6093cbbd635fbb7fdaa/research/dudeney-reflections/D-round-04.md), D15 affine/closure duality, D21 half-turn pure words; [D round 2](https://github.com/tara-sooo/math/blob/36980dd25d17e8d664c4d27e76143ac5c9a3626a/research/dudeney-reflections/D-round-02.md), D5.
Read relevant pinned A16–A18 and B4/E4 scope from integration (A a8c475e84f8b236c3c5444092dbee849413428f4, B 585cecf2c080c21a7316bdaa8c8743a6cf82f63d, E 79e788ad81640781035f6f6a69f9ae7681222831); their enumeration and Lean certificates are not used for the following proof.

Let T have side 2 and area h=sqrt(3); S has side a=3^(1/4), area h. By F1/B1 each of the three pieces contains exactly one distinct T corner, whose entire local corner belongs to that piece. Relative maps normalize to g1=id, g2 preserving with linear part -I, g3 reversing with linear reflection M. First take triangle-oriented axes (one T side horizontal). Write F=Q(h), K=F(entries M), since R=-I is rational. F10 gives h as a sum of two squares in K. In particular K cannot be totally real algebraic; if K=F, contradiction. Changing triangle-oriented basis to another triangle side uses a rotation with entries in F, and does not change K. Translations/choice of origin do not change K. In later parts use orthonormal mirror eigenaxes e+,e- for geometric calculations, without asserting that this unit basis is K-valued.

## D22. Actual corner orbit replaces all three projected coefficient-ratio tests

B2's angle-sum congruence says that in a connected component of the true material corner matching graph, if there are t target triangle corners and s target square corners, then t/3-s/2 is integral. This follows by equality of the sums of all material angles in the component, modulo pi: a noncorner root or flat contributes pi, ordinary/interior nonflat sums contribute 2pi, and a target corner contributes pi/3 or pi/2. Split corners are counted once; flats omitted from material corners make only an integral multiple of pi difference. Thus all three T corners lie in the SAME component. Each material corner correspondence changes its point by some g_i or inverse, and passing from one incidence to another at the same physical vertex changes no point. Consequently all three T corners belong to a single orbit of the relative AFFINE group G=<g2,g3>. Every projected action on an invariant line sends their coordinates to a single projected orbit.

This is stronger than proving all three projected slope atoms must share an orbit by excluding positive integer coefficient ratios. That computation in the specialized slope-a integration proof is unnecessary for actual three-piece geometry. The replacement would NOT be justified on a slice-only relaxed model with no true corner incidences.

Put the center of g2 at the origin, and in the mirror eigenaxes write
    A=g2: (x,y)->(-x,-y),
    B=g3: (x,y)->(x+u,-y+v).
Here u,v are real components of the affine translation, not half-angle parameters. Both are nonzero. Indeed, in either projection if the corresponding component were zero the projected group would have orbits of size at most two (only identity and reflection about 0). The T vertices have three distinct projections on both axes: if two projected coordinates agreed, their edge would be perpendicular to that projection axis, so the mirror direction would be parallel/perpendicular to a T edge and M would have entries in F. This is already excluded by F10. The three T corners cannot all belong to an orbit of size two. Thus BOTH relative reversing maps are genuine glides (B has axial displacement u; A^-1 B has axial displacement -v on the perpendicular axis).

The translation subgroup contains
    B^2=(2u,0), (AB)^2=(0,-2v),
in translation-vector notation. Define the full-rank rectangular lattice Lambda generated by these vectors. It is normal under G, since the linear parts change coordinate signs only. On Q=R²/Lambda, A,B act as commuting involutions: A²=B²=(AB)²=id in the quotient. Their four possible linear parts I,-I,M,-M are distinct, and a nonidentity linear part cannot be a translation. Thus the quotient action is exactly a four-element group with representatives id,A,B,AB. Equivalently Lambda is the full translation subgroup (reduce every word modulo Lambda). The preserving half-turn coset is A plus translations in Lambda. The origin is the actual rotation center, so A acts by inversion on Q.

## D23. Spatial boundary measure and an unmatched-direction lemma

Use the actual finite polygon boundary overlay as in D1/B1. For a regular closed finite polygon P let
    mu(P)=sum_{material boundary segments E} pi_* (ds_E) tensor (delta_n - delta_-n)
be a finite signed measure on Q times the unit circle, where pi:R²->Q is the lattice quotient, ds_E is ordinary length on E, and n its outward unit normal. Equivalently define the coefficient at each unit normal direction as a finite signed spatial measure. Subdivide boundaries at any true elementary interval endpoints; the definition is unchanged by subdivision. Interior common intervals cancel with opposite normals, even with partial sharing, so mu(T)=sum_i mu(P_i), mu(S)=sum_i mu(g_i P_i). Each g_i acts on Q and sends normals by its orthogonal part, so mu(g_i P_i)=g_{i*}mu(P_i). This is exactly D1's additive odd normal measure with the spatial coordinate retained, and does not require the projected pieces to embed on the torus or have disjoint projected interiors.

Average over the four representatives:
    sum_{g in {id,A,B,AB}} g_* mu(T)
      = sum_{g in {id,A,B,AB}} g_* mu(S).                 (D23.1)
Proof: the sum of pushes is invariant under any G-action on the quotient, so applying it to each actual piece gives the same value before and after its placement. No infinite group averaging, convergence, or fundamental domain boundary convention is needed.

A triangle side direction is called matched if its unoriented direction belongs to the orbit of any S side direction under the linear sign-flip group {I,-I,M,-M}. Otherwise call it unmatched. At most ONE T side direction can be matched, and the three T directions lie in pairwise distinct linear orbits. To see this, write T edge line angles alpha_i multiples of pi/3 in triangle-oriented coordinates. A sign-flip word either preserves the line direction or reflects it about the mirror angle phi. If two distinct T line directions were in the same orbit, reflection would require 2phi=alpha_i+alpha_j modulo pi. Then cos(2phi),sin(2phi) lie in F, hence M has entries in F, impossible. None of the T normals is an eigenline of M, by the same field obstruction (parallel or perpendicular axes). If two T sides were matched, their directions after linear transport would be equal or perpendicular, since S has only two line directions. If the relative transport is preserving, the T directions already differ by pi/3 or 2pi/3, impossible. If reflecting, the equality/perpendicularity requires 2phi=alpha_i+alpha_j modulo pi/2. Again M entries belong to F. Hence at least TWO unmatched T sides. This argument uses the four possible linear parts, not unknown square orientation or any incidence path.

For any unmatched T side E=[X,Y], choose its outward normal n. In (D23.1) the coefficient at n from T consists of exactly pi_* ds_E - pi_* ds_{-E}: its own identity and half-turn copies. Other T sides are in different normal orbits; M and -M do not stabilize its normal line. S contributes zero at that direction by unmatchedness. Therefore
    pi_* ds_E = pi_* ds_{-E}.                           (D23.2)

Two consequences, valid even if the side winds around a closed geodesic:
(a) The endpoints obey
    pi(Y)=pi(X) OR pi(Y)=-pi(X).                         (D23.3)
Proof: let tau=(Y-X)/2 be the unit tangent from X to Y. For any smooth periodic test function f on Q, the integral of its directional derivative along E is f(pi(Y))-f(pi(X)), by the one-dimensional fundamental theorem of calculus. On -E with the SAME tangent direction the integral is f(pi(-X))-f(pi(-Y)). Equality of length measures implies equality of these integrals, or
    delta_pi(X)+delta_pi(-X)=delta_pi(Y)+delta_pi(-Y).
Smooth periodic functions separate any finite set of distinct points of Q (use small smooth functions supported in disjoint coordinate disks). Thus their two-element multisets agree, which proves (a), including coincident inversion-fixed points.

(b) The supporting lines satisfy
    2X in Lambda + R (Y-X).                              (D23.4)
Indeed the support of pi_* ds_E equals pi(E) (the entire segment is compact and every neighborhood of each point of E meets it in positive length, including endpoints). The same holds for -E. By equality of measures pi(X) belongs to pi(-E), so X=-X-r(Y-X)+lambda for some r in [0,1], lambda in Lambda. This is (b).
No assumption that E is shorter than a period, that distinct points of a segment remain distinct on the quotient, or that line slopes are irrational. In particular (a) is weaker than forcing the midpoint in a half-lattice, and (b) is essential to handle closed geodesics.

## D24. Two unmatched sides force a unique triangle side vector in the lattice

Since at least two T sides are unmatched, they connect the three T vertices as a tree or the full triangle. By (D23.3), all three vertex classes lie in a single inversion orbit {z,-z} of Q. At least two therefore have equal class.

All three cannot have equal class. If they did, two independent T side vectors E1,E2 would lie in Lambda. Their nonzero projections onto e+ would be integer multiples of 2u, hence have rational ratio. But E1,E2 have coordinates in F² in triangle-oriented axes, are independent, and a nonzero vector E1-r E2 for rational r would be perpendicular to e+. Therefore e- would have an F² line representative, as would e+, so M would have entries in F (reflection in a line spanned by d has matrix 2dd^T/(d^T d)-I). This contradicts F10. This argument works without unit F coordinates for the mirror.

Thus, relabeling vertices X,Y,Z,
    pi(X)=pi(Y)=z,   pi(Z)=-z,    z != -z.
Exactly one T side vector E=Y-X belongs to Lambda. It has both nonzero projections (D22), so write in eigenaxis coordinates
    E=(2u m, 2v n),  m,n nonzero integers.              (D24.1)
The other two T side vectors are not in Lambda. The proof has not assumed a single length graph path, flat-free topology, or a bound on ordinary vertices.

## D25. Exclude both alternatives for the lattice side E (complete half-turn elimination)

### Case 1: E is unmatched.

Apply (D23.4) to X,Y. Write 2X=lambda_0+c E for some lambda_0 in Lambda and real c. Since pi(Z)=-pi(X), Z=-X+lambda_1 with lambda_1 in Lambda. Therefore
    Z-X=(lambda_1-lambda_0)-c E.
Taking determinants with E in Lambda eliminates the real c term:
    det(E,Z-X)=det(E,lambda_1-lambda_0) in 4uv Z.
The determinant is nonzero, of magnitude 2h. Hence uv is a nonzero rational multiple of h (indeed |uv|=h/(2|k|), k nonzero integer). By (D24.1), E_x E_y=4uv mn belongs to h Q.

Use triangle-oriented axes with the side E horizontal. If the angle of e+ relative to that side is phi, E has coordinates (2cos phi,-2sin phi) in the eigenbasis (choose e-=J e+), up to reversing its orientation. Thus
    E_x E_y=-2 sin(2phi),
and sin(2phi) belongs to h Q. Its square is rational, so cos²(2phi)=1-sin²(2phi) is a nonnegative rational number. It follows that cos(2phi) is a square root of a nonnegative rational number (allow sign), and the reflection matrix in triangle-oriented axes has entries in
    Q(h, sqrt(nonnegative rational)).
This field is totally real: each generator satisfies a polynomial whose complex roots are all real, and every embedding maps both generators to real numbers. In particular K, generated by h and the actual matrix entries, is totally real. Equivalently the entries are exactly +/-cos(2phi), sin(2phi), so K is generated by h and that real square root, and its embeddings are real directly. This contradicts F10's sum-of-two-squares condition: the embedding h->-h extends to K and its image is real. No need to show K=F.

### Case 2: E is matched.

An S side line is parallel to the line of E or one of its reflected images. Since the relative linear group merely changes the coordinate signs in the eigenbasis, the unordered magnitudes of its two coordinate projections, together with the quarter-turned S side, are
    r=(a/2)|E_x|,   s=(a/2)|E_y|,
both strictly positive. Thus in either axis projection the square has two side projection lengths r,s, possibly interchanged.

By D22 the three T vertices belong to one orbit on each projected axis. By F12.1, ordinary slope-jump atom orbit sums of the projected area densities agree between T and S; on each axis the T atoms cancel, since the tent's slope-jump coefficients sum to zero. No test of alpha/gamma, beta/gamma or their sum is needed. (All three T projection coordinates are distinct, so no triangle jump in the density itself occurs.) For either axis the square projection density is a convolution of two uniform intervals; its second derivative atoms have coefficients +gamma,-gamma,-gamma,+gamma at z,z+r,z+s,z+r+s, gamma=h/(rs)>0, including multiplicities when r=s. Thus the multiset of the two positive atom orbits equals that of the two negative atom orbits.

The projected affine group is dihedral, with translation period d=|2u| on e+ and d=|2v| on e-, and one reflection z->c-z (c=0 on both axes because A is inversion; the argument even allows general c). For one of the two multiset matchings, after exchanging r,s if necessary,
    z ~ z+r,   z+r+s ~ z+s.
If either relation comes from a preserving translation, r is in d Z. Otherwise both are reversing: 2z+r-c and 2z+r+2s-c lie in d Z, hence 2s lies in d Z. Thus at least one of r,s belongs to d Q (in fact r in d Z or 2s in d Z after relabeling). This proof includes coincident projected middle atoms and fixed reflection points.

Apply this independently to d_x=|2u| and d_y=|2v|. By (D24.1),
    r/d_x=(a/2)|m|,    s/d_y=(a/2)|n|
are irrational. Therefore cancellation on the x-axis requires s/d_x rational, and cancellation on the y-axis requires r/d_y rational. But their product equals
    (s/d_x)(r/d_y)=(a²/4)|mn|=(h/4)|mn|,
which is irrational. Contradiction.

These two cases are exhaustive, proving the theorem for ALL mirror slopes when R=-I. The proof also excludes the specialized slope-a example with no norm computations or nine-way pair comparison. It uses F10's existence-only field obstruction, not C13's stronger actual square side vector descent; no use of D21's pure-cycle rank conditions or J2 stacking, and no cut topology enumeration. Flats and all finite ordinary bends are allowed. In fact the first case does not use projection slice invariants at all; the second uses only the simple four-atom square cancellation and the actual corner orbit.

## D26. General form of the spatial invariant and why it does not automatically settle other rotation orders

For any actual finite polygonal equidecomposition with relative group G, suppose there is a G-invariant discrete translation subgroup Lambda such that the quotient G/Lambda acts by a finite group on R²/Lambda. On that quotient define the spatial odd normal measure as D23. Averaging over the finite group preserves it under any piece placement, so the target averaged measures agree. This works in dimension two even for a rank-one lattice (use compactly supported tests on the resulting cylinder); in D23 full rank was proved from the actual T corner orbit. If a target edge direction has just an identity/half-turn contribution and no corresponding other target contribution, the endpoint multiset condition D23.3 and support-line condition D23.4 follow without any further geometry. For finite even rotation orders other than 2, the translation subgroup generated by conjugates of a glide vector may not be discrete; do not replace it by a rectangular lattice or apply the finite averaging argument without a proof of discreteness or a different quotient construction. The proof of at most one matched T direction is also specific to {I,-I,M,-M} and does not extend verbatim to larger linear groups.

## D27. Targeted C18–C22 audit and shortening of the identity-rotation branch

Read the actual C18–C22 proof at the round-4 pin above and F12. There is an independent shorter replacement for C18: F12.1–2's atomic projection proof gives v=h/m, q in v Z, one nonzero square projection r in h Q and the other s outside Q(h). A K-defined square line would have rational-over-K ratio of its two coordinate projection magnitudes, impossible since r belongs to K and s does not. This excludes ALL K-defined square directions in R=I without the three-dimensional bilinear chart construction. F12 also gives the two opposite-pair length components by D5b, so use F12 as the entry to C19. This replaces C18, not C19–C22: F12.3 only restricts the horizontal rational translation span to either Q(h) or Q+Q s; C20's actual local support argument is still needed to select the latter.

Checked C19's use of independently deformed opposite-pair normal vectors: actual scalar lengths are held fixed when varying the parallelogram closure coordinates, so the two equations AX=-d_H and BY=-d_V allow the determinant test; the determinant h follows only at full closure, not from a deformed support value. Invertibility of A and B!=0, JX=-(h/d_V)B^T, and constancy of all non-S defects follow by varying one length motion at a time along an entire real line. This avoids treating an arbitrary bilinear range in R³ as a subspace. The argument also proves terminal-free branch contributions zero, stronger than D19's pure-cycle-only result. C20's polynomial identity is obtained on an open affine-product neighborhood; coefficient comparison for a varying B1 yields A2=c B2 with B2 constant and nonzero on its entire affine space. Local support identities use actual normals/supports, so no joint-deformation misuse. Its two independent rational covectors determine the horizontal span in Q+Q s.

Checked C21's degree count: each interior nonflat triple/valence-two boundary root contributes one degree-three VD vertex; split square corner counted once with additional degree-three contribution exactly when two cut rays. N3=8-B_T-B_S-s-F. The path between two unsplit S leaves cannot contain a T root without propagating a K-line using quarter-turn angle steps. First divide on such a path must be a T flat, not an S divide with incoming reflex angle. Leaf/cycle-rank count then yields B_T+B_S+F<=3+2j, j<=F_T. If j=0 both S components have fixed length coefficients (flat-free whole opposite sides), contradicting C20; j=1 forces the unique T flat, B_S=1 and convex S junction by F3. C22's branch-only component with three terminal leaves follows from parity and equal-length/opposite-side requirements; the two short flags really are elementary because there is only one flat. The companion traces start from distinct true corners at f and use full edges after leaving the short material side; no transport across a partial share is used. The simple path P cannot be the B-corner component (both traces would end at r), and its zero total weights from two leaves and f exclude r. Consequently r and B corners share Y, or the three T leaves' +12 would have at most -6 available if Y were different. The full Y leaf count forces zero cycle rank, then the integer-angle tree propagates a K side direction, contradiction.

No failed step found in this targeted mathematical audit of C19–C22. This is not a Lean check, nor an independent reconstruction of every earlier dependency. A usable shorter R=I paper route is F12.1–2 + D5b + C19–C22 (skip C18 and D19's separate pure-cycle calculation in that proof). The existing C proof's ultimate scope remains the original geometric model and earlier paper bridge.

## Results and remaining work

- D22 removes specialized half-turn projected atom ratio tests by actual corner-orbit equality, and forces both relative glides.
- D23–D25 completely exclude R=-I for arbitrary M, including the old explicit mirror-slope-a field survivor, all flats/bends, no angle/length-word enumeration.
- D26 gives a general finite affine-quotient invariant and explicit restrictions on its reuse.
- D27 shortens C18–C22 by replacing C18 with F12's atomic projection proof and audits the remaining local/degree/companion steps. C19's stronger terminal-free closure result obviates the separate D19 proof in that route.

Remaining mixed nonidentity rotation orders other than 2, including infinite-order tan(theta/2)=a, are NOT excluded by this result. Same-sign lower bound and literal upstream/Lean bridge remain separate. This is paper mathematics; no new Lean build, exact finite computational enumeration, external literature priority check or public submission. Existing shared synthesis, root CI and other branches untouched.
