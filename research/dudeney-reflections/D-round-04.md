# D — round 4: translation quantization, zero pure-cycle closure and affine duality

Date 2026-12-03 JST. Continue research/dudeney-reflections-D from 86ecb35fb56036570aa88def14c1dc4d942b6cfd.
Assignment: [round-04-synthesis at dace6bc7](https://github.com/tara-sooo/math/blob/dace6bc7dde0e4a58d646078647d4e1ee368990e/research/dudeney-reflections/round-04-synthesis.md).
Paper proofs, not Lean checked. No external priority claim, complete lower bound or physical counterexample.

Dependencies (pinned actual mathematical notes):
- [D round 2](https://github.com/tara-sooo/math/blob/36980dd25d17e8d664c4d27e76143ac5c9a3626a/research/dudeney-reflections/D-round-02.md), D5 normal transport/length graph, D1 from first round.
- [D round 3](https://github.com/tara-sooo/math/blob/86ecb35fb56036570aa88def14c1dc4d942b6cfd/research/dudeney-reflections/D-round-03.md), D9/D12 affine segment return.
- [C round 3](https://github.com/tara-sooo/math/blob/7786ee14dcf4a598bfa995a4220368495cd82260/research/dudeney-reflections/C-round-03.md), C11/C13/C16 joint normal/length deformation and enlarged closure.
- [F round 3](https://github.com/tara-sooo/math/blob/274266c3acd8eb6dd58926305d5ace66a6a92439/research/dudeney-reflections/F-round3.md), F10 actual directed normal/length transport and signed area lemma.
- [E round 3](https://github.com/tara-sooo/math/blob/92717455d68013b14a4f005ca4a526c4baa47738/research/dudeney-reflections/E/round-03.md), E3.1–E3.3 support moments.
- [A round 3](https://github.com/tara-sooo/math/blob/aa5d56fa435b58d9aecb69e3df61191275777413/research/dudeney-reflections/route-a-round-03.md) and [B round 3](https://github.com/tara-sooo/math/blob/59c2ce34b24dcb22da0f38c4427db08d773b4448/research/dudeney-reflections/B/round-03/README.md), integration evidence; their finite/geometric subcase exclusions are not needed below. Use A1 signed full-side paths, B1/B2/B4 actual incidence and corner-component congruence, F2/F3 polygon and cut forest bounds from the first round.

Normalize T side 2, height h=sqrt(3), S side a=sqrt(h). g1=id; mixed signs g2 preserving and g3 reversing. K denotes Q(h,linear entries), or Q(h) when R=I. All statements concern actual common dissections unless explicitly called a relaxation.

## D15. Exact duality of affine word return and enlarged closure columns

This removes duplicate pure-cycle translation-row obligations from the J2 procedure. It is valid for any number of owners and any determinants, not merely R=I.

Consider a pure degree-two cycle of the actual full material length graph. It has 2m intrinsic side vertices, alternating T and S shares. Start at a selected side in T, cross the S share from owner i_k to j_k, then cross the T share to the next selected owner i_(k+1) (k=0,...,m-1). All adjacent owners are distinct, but nonadjacent repetitions are permitted. Write g_i(z)=L_i z+t_i and
    A_k=L_{j_k}^{-1} L_{i_k},
    P_0=I, P_(k+1)=A_k P_k, H=P_m.
The affine word W is the ordered composition of g_{j_k}^{-1} g_{i_k}, with linear part H. The selected normal at step k is P_k n; the intermediate owner-j_k normal is -P_(k+1) n, since it is on the opposite side of the shared S edge. Return to the starting side requires H n=n. Define the enlarged unit-length normal closure maps
    C_i = sum_{k:i_k=i} P_k - sum_{k:j_k=i} P_(k+1),
    V = ker(H-I).
For any v in V the cycle's deformed closure contribution to owner i is C_i v; this is precisely the C16 enlarged range, with actual cyclic order and signs.

The exact affine translation part w of W is
    H^T w = sum_i C_i^T L_i^T t_i.                         (D15.1)
Proof: composition gives
    w = sum_k H P_(k+1)^(-1) L_{j_k}^(-1)(t_{i_k}-t_{j_k}).
Use P_(k+1)^(-1)L_{j_k}^(-1)=P_k^(-1)L_{i_k}^(-1), and orthogonality to identify the two terms with the transposes of P_k and P_(k+1) in C_i. This also proves the identity for any cyclic word without a physical closure premise, provided its C_i are defined by the same ordered transport.

For an actual pure cycle, H fixes a nonzero unit normal, so H=I or H is a reflection. The affine segment return D12 requires:
- H=I: w=0.
- reflection H: projection of w to the +1 axis is zero, equivalently (I+H)w=0.
By (D15.1) these conditions are EXACTLY equivalent to
    sum_i t_i dot L_i C_i v=0 for ALL v in V.             (D15.2)
Indeed H fixes V pointwise. In the rotation-centered mixed R!=I branch t1=t2=0, L3=M, (D15.2) is just t dot M C3 v=0 for every admissible base vector v.

This is a stronger statement than E3.1 applied to a single actual normal. It does not misuse actual supporting-line moments on deformed normals: it follows directly from the actual affine word return. It also shows that J2's pure-cycle translation rows and the enlarged C16 closure rows give the same row space over K. For H=I, B_W=C3^T M. For reflecting H, (I+H)B_W=(I+H)C3^T M (H commutes with its projection). The latter rows are precisely the rows obtained by taking a basis of V, up to nonzero scalar/linear combinations. Thus there is no need to stack BOTH sets as if independent. The actual midpoint/axis constraint and intermediate segment placement remain genuinely additional geometric information. The identity does not apply unchanged to partial shares or row-merged cycles: those need separate support-line, not full segment, analysis.

Corollary in J2's mixed R!=I setup: if t not in K², every enlarged C3(V) is zero, not just its value at the actual normal. If any nonzero range exists its K-defined row forces t in K² by J1/J2. This does not prove that a nonzero range or nonzero word row is necessary.

## D16. Complete exclusion of K-defined square directions when R=I

Assume R=I. D1 forces the mirror line direction parallel to a T side. Rotate/relabel the source so that T has vertices (0,0),(2,0),(1,h), and M=diag(1,-1). This coordinate choice has T normals in K=Q(h). Let g2 be translation by (u,v), g3(x,y)=(x+p,-y+q). No assumption on these translation coordinates is made.

Theorem: the actual square side direction cannot have a representative in K². In particular no length component meets both T and S; the square direction cannot be fixed by reflection holonomy or an adjacent square-side row walk. This eliminates the anchored part of R=I, with arbitrary bends, flats, terminal-free components and unknown translations.

Proof. Use C11/F10's joint signed normal and length deformation on the ORIGINAL physical graph. Their exact edge integration and signed shoelace argument does not require R!=I when ALL THREE face defects vanish; only the shortcut u3=0 requires it. For R=I the two-sided normal closure equalities for any signed scalar solution with vector normals (boundary totals close) are
    u1+u2+u3=0, (M-I)u3=0.
Here u_i are normal defects of the pieces, not the translation variable u. Thus the defect space identifies with R³ by the two horizontal defect coordinates (e.g. u2_x,u3_x) and the single vertical coordinate u2_y. Zero in these three coordinates is equivalent to all face closure. Because all linear normal transports are diagonal +/-I or +/-M, horizontal and vertical normal components never mix.

For a terminal-free length component, choose base vector n=(n_x,n_y) and propagate along a spanning tree. Its admissible normal space is the common fixed space of diagonal sign holonomies, hence either the whole plane or a coordinate axis (zero space impossible for actual component). The scalar length space X is a rational linear space. Its contribution in the three defect coordinates has the exact form
    (n_x A l, n_y B l) in R² x R,  l in X,                (D16.1)
where A:X->R² and B:X->R are linear over K (indeed signed integer incidence sums before basis selection). This statement includes terminal-free components with flats; no bound on their dimension is required.

Unlike an arbitrary bilinear map to R³, the exact range of (D16.1) is a finite union of sets described by K-linear equalities and nonvanishing K-linear forms. If a coordinate of n is forced zero, the image is a linear subspace. Otherwise:
- output (r,0) is possible iff r is in im A, by n_x=1,n_y=0;
- output (0,s) with s!=0 is possible iff B!=0, by n_x=0 and any l with B l!=0;
- output (r,s) with r!=0,s!=0 requires r in im A and a preimage l of r with B l!=0. If B does not vanish on ker A, every r has such a preimage. If B vanishes on ker A, B factors as a K-linear form phi on im A, and the extra condition is phi(r)!=0.
These are necessary and sufficient (choose n_x=1,n_y=s/(B l) in the last case). For K-valued admissible outputs, K-valued l,n can be chosen by Gaussian elimination and avoiding a finite set of hyperplanes. If r!=0, one can select a particular nonzero coordinate of r at the actual solution to use a single linear disequality. This avoids the false general assertion that bilinear images in R³ are linear subspaces.

If a T-to-S length component exists, its actual square unit normal is K-valued by normal transport. If no such component exists but the square direction is K-defined, take a nonzero q0 in K² spanning the actual square normal line, and write the actual unit normal as lambda q0. For every S-bearing component rescale its scalar lengths by lambda, and replace its normals by their propagated vectors from q0 and its quarter-turns. No T-bearing component is affected; all actual edge increments stay the same. Thus the original geometry provides a real signed closed solution with T side b=2, square normal q0, square scalar total s=lambda a (or s=a with unit q0 in the anchored T-S case). All boundary-bearing material normals are now fixed vectors over K.

Set b=2 and leave s variable. Impose all rational scalar length equations on boundary-bearing components. Introduce the three defect coordinates of each terminal-free component as variables. By the range classification choose for each the actual branch of its linear equality/disequality description; impose these and the three total closure equations. This is a finite linear system with finitely many nonvanishing linear forms over K. The actual solution shows consistency over R. Row elimination and avoidance of finitely many proper affine hyperplanes give a K-valued solution (K is infinite); each terminal-free output is realizable by K-valued scalar lengths and normal vectors as just proved. We have ALL face closures, material length balances and normal transports. The C11/F10 exact signed shoelace argument gives
    h = s² ||q0||² = (s q0_x)²+(s q0_y)² in K.
Apply the real embedding h -> -h of Q(h): the right side is a sum of real squares, contradiction. QED.

This is a partial extension of C13 to R=I, not the entire no-extra-slope theorem. A free square direction, with full two-dimensional directed holonomy space, is not eliminated by D16 alone. That is the only R=I direction branch left. Since -I is absent from <I,M>, D5b now applies: exactly two square-bearing row components, pairing opposite square sides and no T rows, regardless of partial shares. Their directed holonomies are trivial; adjacent square sides cannot share a row component. No additional unknown mirror slope is needed.

## D17. Quantization of the relative vertical displacement by one-dimensional slice periodization

In R=I coordinates from D16 let T horizontal cross-section length f_T(y)=2(1-y/h) for 0<y<h and 0 outside [0,h] (endpoint values immaterial). Let f_S be the corresponding horizontal cross-section length of the square. Write f_i for the slice length of piece i. Integration or Fubini plus disjoint interiors gives, almost everywhere,
    f_T(y)=sum_i f_i(y),
    f_S(y)=f_1(y)+f_2(y-v)+f_3(q-y).                      (D17.1)
Horizontal translations u,p disappear from this identity.

Claim:
    v != 0,    h/v in Z\{0},    q/v in Z.                 (D17.2)
This is unconditional within R=I, even if the square direction is anchored (already excluded by D16).

If v=0, apply symmetrization y->q-y to (D17.1): f_T(y)+f_T(q-y)=f_S(y)+f_S(q-y). Triangle side has a single jump of +2 at y=0 before reflection, and reflection yields a jump -2 at q. A non-axis-aligned square slice function is continuous; axis-aligned square slices have jumps +/-a, so any symmetrized jump is an integer multiple of a. Irrationality of a/2 forces q=0, in either case. Then on (0,h) the triangle symmetrized function has derivative -2/h. Axis-aligned square gives piecewise constant slice lengths. In any other orientation, the square's slice function is piecewise linear with slopes 0,+C,-C where
    C=1/(|sin(theta) cos(theta)|)>=2,
theta is the angle of a square side to the horizontal. This follows either by subtracting line intercepts in the cross-section, or by convolution of the two uniform coordinate projections of the square (see D18). Its symmetrized slope is an integer multiple of C, never -2/h (since 0<2/h<2). Contradiction. Thus v!=0.

Let delta=|v| and periodize each slice by sum over y+k delta, k in Z (finite per y because pieces compact). The g2 translation disappears. Then symmetrize the periodized functions by y->q-y. On the circle R/delta Z,
    F_T(y)+F_T(q-y)=F_S(y)+F_S(q-y),                      (D17.3)
where F is the periodization. The triangle periodization's jump +2 at 0 mod delta cannot cancel with square jumps (again multiples of a or zero). Hence q=0 mod delta, i.e. q/v integer. Put h=N delta+r, 0<=r<delta. Away from finitely many breakpoints,
    F_T'(y)=-(2/h)(N+1_{(0,r)}(y mod delta)).
Consequently the derivative of the symmetrized triangle is
    -(2/h)(1_{(0,r)}(y)-1_{(delta-r,delta)}(y))
on the open fundamental interval. If 0<r<delta the indicators differ on an open interval, giving slope +2/h or -2/h. The square side of (D17.3) again has slopes integer multiples of C (or zero), impossible. Thus r=0, proving (D17.2). The argument does not assume that periodization preserves connectivity or that the original cut polygons have bounded bends.

## D18. One square projection lies in the mirror-axis coefficient field, the other does not

Retain R=I. By D16 the square is not axis-aligned or at a rational K-defined slope. Write its two positive vertical projection side lengths as
    P=a|sin(theta)|, Q=a|cos(theta)|, P²+Q²=h,
and its center height c. The horizontal projection side lengths are the same pair in the opposite order. Let delta=h/N, N=|h/v| positive integer, from D17. The periodized symmetrized triangle function is constant (derivative zero and no jumps). So is the square function (D17.3).

For any nonzero integer k, the kth Fourier coefficient of F_S, up to a nonzero real factor, equals
    exp(-2 pi i k c/delta) sin(pi k P/delta) sin(pi k Q/delta).
Proof: integrate exp(-2 pi i k y/delta) over S, using independent side coordinates in [-1/2,1/2] along its two full side vectors. The integral factors into two sinc functions and the center phase. Integrating the periodized slice function over a period gives the same integral; P,Q>0. Symmetrization about q/2 with q=0 mod delta adds the complex conjugate. Thus for every k!=0
    cos(2 pi k c/delta) sin(pi k P/delta) sin(pi k Q/delta)=0.    (D18.1)
If neither P nor Q is an integer multiple of delta, k=1 forces c/delta in 1/4+(1/2)Z. Then k=2 forces at least one of P/delta or Q/delta to be a half-integer. Conversely either one integer projection, or a half-integer projection together with the quarter-center condition, makes (D18.1) hold for every k (even/odd separately). This is an exact necessary test on actual square placement; sufficiency is only for the constant symmetrized periodization, not for a dissection.

Therefore after relabeling P,Q we have
    P=m delta/2 = m h/(2N), m positive integer,
    Q²=h-P².
P is irrational, since it is a nonzero rational multiple of h. Q cannot belong to K=Q(h): if both projections did, the actual square side vector would belong to K², violating D16. Thus Q is irrational and Q±P also lie outside K. In particular every nonzero horizontal coordinate difference between two square corners is irrational: those differences have absolute values among P,Q,P+Q,|P-Q|. This is stronger than the first-round unknown slope condition. It leaves a countable family of possible square slopes, without restricting the number of bends or assuming a finite candidate enumeration. For the integral projection branch m is even; for m odd the center obeys the quarter-center condition unless the other projection is integral (impossible here, since Q outside K).

## D19. Horizontal translations are rationally independent; ALL pure cycles have zero enlarged closure in R=I

Use the affine orbit consequence of B2's VD congruence. Each component of the true-corner matching graph has equality of material-angle sums on its T and S sides. Modulo pi only the target corners contribute, giving m_T/3 - m_S/2 in Z for the counts of target triangle and square corners, including split square corners counted once. All three T corners are therefore in the same component, and every component has an even number of S corners. Along every matching link the actual point is transported by the piece isometry or its inverse; identifying incidences at one physical vertex changes no point. Since g1=id, points in a component belong to the same orbit of the AFFINE group generated by g2,g3. This does not require the converse or equality of different VD components. In particular both (0,0),(1,h) are in one orbit, and some two distinct S corners are in one orbit.

Every word in g2,g3 and inverses acts on the x coordinate by
    x -> x + j u + k p,
where j,k are its signed generator exponent counts. Thus 1 belongs to Z u+Z p from the T corners. If u,p were rationally dependent, their rational span, containing 1, would be Q; hence u,p would both be rational. But an S corner pair in a single orbit has a nonzero irrational horizontal difference by D18, contradiction. Thus u,p are Q-linearly independent. In particular both are nonzero and u!=p, so BOTH relative reversing maps are genuine glides (their axial translation components are p and p-u). The integer representation of a horizontal displacement in Z u+Z p is unique. Its k parity fixes the determinant of every realizing word. This is an affine, not merely normal-direction, restriction.

For any actual pure full length cycle, D12 says its word W fixes the segment midpoint, so j u+k p=0. Independence gives j=k=0, determinant +1 and W=id AFFINE. Every pure cycle involving only two owners is impossible (D9, since all relative maps are nonzero translations or genuine glides). Three-owner pure cycles can still occur in principle, but their closure contribution is identically ZERO, including enlarged normal ranges.

Proof of zero contribution. With notation of D15, all P_k fix the horizontal coordinate (the linear group is {I,M}); so the horizontal coefficient of C_i v is the signed count of occurrences of owner i at selected positions minus intermediate positions, times v_x. These are exactly the exponent counts of the word (since each S crossing is g_j^-1 g_i). The count for owner2 and owner3 is j and k, and the owner1 count is minus their sum. Hence every horizontal defect vanishes for all base vectors. Now H=I and W=id, so D15.1 gives
    sum_i t_i dot L_i C_i z=0 for EVERY z in R².
Two-sided normal cancellation gives sum_i C_i z=0 and (M-I)C3 z=0, even for arbitrary z because H=I. Thus C3 z has zero vertical component. The dual identity then reduces to v (C2 z)_y=0. D17 gives v!=0, so C2 z is zero; sum gives C1 z=0 as well. QED.

This removes all pure-cycle variables from the signed closure test in R=I, not just two-owner ones, and is valid even if the actual normals of a cycle are on a coordinate axis. No ordinary length or angle cycles are asserted absent, and they cannot be dropped for positivity, topology or endpoint/angle constraints. A terminal-free component with branch vertices is not a pure degree-two cycle; such components still need the D16 range analysis or other constraints.

In addition, the vertical word formula in R=I is completely integral after D17: in units of v, g2 acts by y/v -> y/v+1, g3 by y/v -> -y/v+m0 with integer m0=q/v. A word's vertical translation modulo 2 is j+m0 k (signs irrelevant modulo 2). An actual pure word must return y as well as x, so its exact integer vertical translation is zero. All such word tests can be applied without a length cutoff. They do not certify that a word has a physical realization.

## D20. Flat-free R=I: forced cross-pairing of all triangle terminal paths and even height index

Assume additionally F=0 (no flat junctions in either placement). D16 implies no T-to-S length path, so T boundary terminals all pair among themselves. Their number 3+B_T is even; B1/F2 give B_T=3 or4, hence 3 and exactly one root on each triangle side. Since the linear group is {I,M}, a T-to-T path maps outward normal to the negative of the other T normal and must have H=M (D5c). Horizontal terminal sides must pair with each other, forcing the base root at (1,0) by equal lengths. The affine word mapping the left half of the base to the right half has x shift +1, vertical translation 0, and determinant -1.

The two sloping sides can only pair across each other: reflection M sends the left outward normal to the negative of the right outward normal, but cannot send either sloping normal to its own negative. Each has a lower and upper terminal. Two matchings are possible.

If lower pairs with lower and upper with upper, both lower terminals have the same length l in (0,2), both upper length 2-l. Orient both affine words from left to right. Because their linear part M reverses vertical coordinate, the lower-to-lower word has horizontal shift 2-l/2 and the upper-to-upper word shift 1-l/2 (use explicit endpoints (0,0), (l/2,h l/2), (1,h), (2-l/2,h l/2),(2,0)). Their difference is 1; composing one with the inverse of the other produces a preserving word of x shift +1. But the base path gives a reversing word of that same shift, impossible by D19's unique exponent parity.

Thus lower-left must pair with upper-right and upper-left with lower-right. Both words, left to right, have x shift +1 and vertical translation h, with linear part M. For example the lower-left endpoint (0,0) maps to the apex (1,h), and the upper-left apex maps to (2,0). Their horizontal exponent pair (j,k) is the same as for the base path, by independence. The vertical translation modulo 2v is j+m0 k for all three words, by D19. Comparing 0 for the base word with h for the sloping words yields
    h/v is an EVEN nonzero integer.
This removes an entire terminal-matching alternative and half the possible signed height indices without enumerating owner words. No further conclusion for flat-bearing R=I; no use of a geometry-specific bound on word lengths.

## D21. The exceptional R=-I field case: exact parity/diagonal word test

Return to mixed R!=I and specialize to R=-I (includes C10's mirror slope a survivor). Center g2 at origin, choose an orthonormal eigenbasis of M; here g2=-I, g3=M z+t, M=diag(1,-1) in that basis. Denote coordinates of t by t_+,t_-. By D11/E3.3 at least one is nonzero; both reversing relative maps are glides exactly when both are nonzero.

Every affine word has linear part one of I,-I,M,-M. Its translation in the eigenbasis is (d_+ t_+, d_- t_-) for integers d_+,d_-, obtained by adding/subtracting the appropriate coordinates for each g3 or inverse occurrence, since g2 has zero translation. Each d_± modulo 2 is the parity of the number of g3 letters (including inverses), i.e. the determinant parity. Thus in the both-glides case a reversing word cannot be an ordinary reflection: its translation coefficient in its fixed axis is odd and that axis's t coordinate nonzero. No pure cycle can have reversing holonomy. A preserving pure word has H=I by actual normal return and affine displacement zero. Thus d_+=d_-=0. By D15.1, the enlarged C3^T M is this word translation matrix (H=I); its diagonal coefficients vanish. So C3=0 and all closure maps vanish by G2, for every such pure cycle.

This is an exact word-independent exclusion of nonzero pure-cycle closure in the R=-I both-glides branch, not exclusion of the branch itself or of all words. If one t coordinate vanishes, only the corresponding axis can carry a nonzero enlarged range; an actual reflection pair or reflecting word can exist only on that axis. The eigenbasis change is used only for this integer sign argument, not asserted to have unit K-valued entries. All matrix conclusions are invariant under the change of basis. The exceptional R=-I/mirror-slope-a field still requires open-path/angle or physical geometry to exclude. For infinite-order t_half=a, D15 reduces the translation row test to the same enlarged closure operators whose Laurent-polynomial determinant is studied in C16; no independent row rank gain from duplicating them. The midpoint constraint and open-path translations remain available.

## Result and limits

D15 proves exact affine-word/closure duality, replacing two apparently separate pure-cycle row tests by one. D16 excludes the whole anchored R=I branch, using an exact coordinate-separated bilinear range argument instead of assuming a general 3D bilinear image lemma. D17–D19 force v=h/n, q=m0 v, one square projection m h/(2|n|) and the other outside Q(h), rationally independent horizontal translations, both glides, and identically zero enlarged closure from ALL pure cycles in the remaining R=I branch. D20 forces a single sloping-side matching and even n in flat-free R=I. D21 removes all pure-cycle closure in the R=-I both-glides exceptional branch as well.

Remaining: R=I open-length and possible branched terminal-free motions with unanchored opposite square pairs, the even-index flat-free cross-pair family, R!=I exceptional fields/open paths and the general three-piece contradiction. In particular no theorem forces a nonzero pure-cycle column; those columns have now been shown zero in substantial branches. The countable slope restriction is not finite enumeration. No new Lean build, no literature priority check or public submission. Existing shared synthesis, other branches and root CI untouched.
