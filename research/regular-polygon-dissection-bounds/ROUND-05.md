# Round 05 — Completion of the three-piece exclusion: square versus hexagon

Independent paper research, 2026-12-11 JST.

## 0. Statement, dependencies, and status

Let d(m,n) denote the minimum number of closed Jordan disks in an exact dissection between equal-area regular m- and n-gons, with pairwise disjoint ambient interiors and arbitrary Euclidean isometries including reflections. No rectifiability, differentiability, finite-corner, or null-boundary-area hypothesis is imposed.

Fixed inputs, retrieved at the stated commits:
- [R1](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md), blob 85bd240ee4f5c56719d464688692c0a9168596c6.
- [R2](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md), blob e494b9d539bfc89f2e5d83683f76b3b58d9ff57c.
- [R3](https://github.com/tara-sooo/math/blob/8a3a60a6c0c1405c766506129361263c27db3162/research/regular-polygon-dissection-bounds/ROUND-03.md), blob 4ee2b15abeb2a25de31255226a52bb9b4d8a274e.
- [R4](https://github.com/tara-sooo/math/blob/5312e2a3ae663ba4b4cc9fc53d54bd478cddf301/research/regular-polygon-dissection-bounds/ROUND-04.md), blob 88b27672fa2746388534cbbc02e3a4050c40e4ad.
- [DR3, direct Dudeney Round 03](https://github.com/tara-sooo/math/blob/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening/ROUND-03.md), especially the positive-support reduction, KR and isotropic-curve proof in §§2–3.
- For the combined classification, the earlier Dudeney paper theorem d(3,4)>=4 is inherited from the fixed [direct shortening research](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening), not reproved here.

**New paper theorem (SH): d(4,6)>=4.** The proof starts with R4's remaining three-piece configurations (total complementary free rank one). It excludes the disconnected tip-bearing annulus by a physical T-shaped straight-segment obstruction. For connected N it excludes a Mobius complement by free-group abelianization and the real coefficient field; excludes annular complements with reflecting returns by the finite/infinite dihedral alternatives and a split real area plane; and excludes all-preserving returns by an intrinsic Hermitian norm obstruction and a small positive side-support bound.

**Combined paper theorem (CLASS3):** for all integers 3<=m<n, d(m,n)>=4. Thus among regular polygons d(m,n)<=3 holds exactly for m=n (where d(m,m)=1). This follows from SH, the fixed R1/R2/R3/R4 reductions, and the earlier Dudeney paper theorem. It is not a new independent certification of all those inputs. The new SH terminal argument is independent of the earlier Dudeney terminal case inventory.

The principal requested classification is completed at the level of a written mathematical proof with these explicit inherited dependencies. No independent referee audit or Lean kernel verification of SH or CLASS3 has been performed. The finite physical-graph and exterior-band supply, local ledger and HD/AQ/RDIM are used as pinned paper lemmas, not silently replaced by polygonalization.

**The second principal goal, an additional exact minimum, is NOT completed.** New numeric interval d(4,6) in [4,5] (previously [3,5]); d(3,6) in [4,5], d(4,8) in [4,5], d(4,12) in [5,6] remain. No new strict construction upper bound, no new exact nontrivial minimum. See §7 for public construction records, the restricted construction obstruction, and remaining questions. A catalogue diagram and a conjectural OEIS entry are not an independently checked exact construction or an optimality proof.

The branch head was checked to equal the R4 commit before writing. This round adds a new file only. No other research or formalization branch, prior round, or Context state is altered.

## 1. Notation and inherited interface

Use a unit-side regular hexagon H and equal-area square S of side

    a = sqrt(3 sqrt(3)/2),   8/5 < a < sqrt(3) < 2.

In particular a is irrational and a^2 has a negative conjugate in K=Q(sqrt(3)). The circumradius of H is 1. Assume k=3. Each physical level has branch resource R=4. The total refined exterior flat count is W=W_H+W_S=B+K_cut. A true open root is distinct from an added return cut. Polygon tips are counted once even if split. The physical graph, finite exterior-only returns, finite strip neighborhood N, and complementary compact surfaces are exactly those of R1. In particular every endpoint flag circuit is a boundary circuit of a complement, and every such circuit contains a refined exterior vertex.

Write t=3i for the number of H tips in a complement P, v=2s for the number of S tips. ANGLE forces these forms, with i,s in {0,1,2}, sum i=sum s=2. Use p for H resource and q for S resource, w for its flats, chi for its Euler characteristic. R3's ledger becomes

    p = i+(3s+w)/2-chi,
    q = 2i+(s+w)/2-chi,
    w = s mod 2,
    sum p = sum q =4,
    sum chi = 1+W/2,   W in {0,2,4,6}.
    e = (10+W)/2 = 5+W/2.                           (LED)

Here e counts exterior return pairs. The square diameter/arc inequality SQARC gives J_S>=2, B_S>=1, 4+s_split,S<=2 J_S, and if J_S=2 its roots are simple as resource permits, on opposite open sides with no split square tips. R4 §4.1 excludes four consecutive H tips in any single piece because that set cannot fit the equal-area square. Thus in this particular pair the H arc bound is

    6+s_split,H <=3 J_H.                            (HARC)

This is the usual counting of closed exterior arcs between consecutive physical roots, not a count of polygonal material corners. In particular when B_H=0, J_H=s_split,H>=3.

A tip-free disk is impossible (R1); a tip-free complement has an even positive number of flats, at least two (R2 TF). A disk is one endpoint circuit; a nondisk may have several circuits. Every paired endpoint lies in the same actual endpoint circuit as its partner.

R3 and R4 prove that the total complementary free rank is exactly one in any surviving SH three-piece model, and if N is disconnected its unique nondisk must be a tip-bearing mixed annulus. Thus:
- N disconnected: one mixed annulus with tips, every other complement a pure-cap disk.
- N connected: one annulus or one Mobius band, every other complement a disk.

All disk-only and total-rank-two cases are inherited exclusions. No other complementary type is being discarded here.

The total number of tip units i+s is four. If N is connected, alignment using one actual cross return makes the cap tangent directions and all exterior return matrices belong to K=Q(sqrt(3)) (as real 2-by-2 matrices). Indeed use l=lcm(4,6,4)=12 as in R2 DFA_min. The complex field for preserving returns is F=K(i_complex)=Q(zeta_12). We reserve italic i in the ledger for integer tip units; i_complex is the imaginary unit below.

## 2. Disconnected exterior: the last resource profile

In this section no cross return exists. Every endpoint circuit is entirely on one cap, and N has two components. By the inherited reduction there is a single mixed annulus A containing at least one tip. All other complements are disks with exterior vertices in one cap only. Let D be their number; LED gives D=1+W/2. Each disk consumes at least one tip unit and A at least one, so D<=3, hence W<=4. No-cross parity forces both W_H and W_S even. Since B_S>=1, W_S>=2. Thus W is 2 or4.

### 2.1 W=4 is impossible

Here D=3, and the four tip-bearing components each have exactly one tip unit. There are two H half-tip groups (three H tips each) and two S half-tip groups (two S tips each).

If A is an H half-tip group, it has (i,s)=(1,0) and w even. It meets S, so w>=2. Both S disks have odd w>=1. Consequently A has w=2, the H disk w=0, both S disks w=1. Their resources by LED are respectively

    A:(p,q)=(2,3), H disk:(0,1), S disks:(1,0) each.

No H flat is in the H disk; A must have at least one S flat, so no-cross even W_H forces W_H=0. All H roots are split tips in A, with at most two p units. HARC requires at least three. Contradiction.

If A is an S half-tip group, it has (i,s)=(0,1) and odd w>=1. It must have an H flat. The other S disk has odd w>=1 and the two H disks even w>=0. There are only three ways to allocate the two flats in excess of the minimum odd counts:
- A has one, S disk one, H disks together two. Then the H disks consume q=3 in total; only one unit of q is left for square roots, contradiction J_S>=2.
- A has three, S disk one, H disks zero. Then q=2 is available on square-touching components and all of it is in A. Thus exactly two open square roots in A, by SQARC. A has at least two S flats and at least one H flat, hence exactly one H flat. Both H disks have no flats, so W_H=1 violates parity.
- A has one, S disk three, H disks zero. The two H disks use q=2, and A and the S disk each use q=1. Again there must be exactly two open square roots, one in A. But its sole flat is on H, impossible.

This excludes W=4.

### 2.2 W=2 gives a unique profile

Now W_S=2,W_H=0, D=2. Because A meets H and H has no flats, A contains H tips. If i(A)=2, LED gives q(A)=4+(s+w)/2; the budget requires s=w=0, contradicting the fact A meets S. Therefore i(A)=1. The other H half belongs to one pure H disk. The remaining disk is a pure S disk. If s(A)=2 there would be no tips for that disk. If s(A)=0, the annulus has even w and must have an S flat, hence w=2. Then p(A)=2; the H disk w=0,p=0, and no H root can lie in either S disk. All H roots would be split tips, at most two, again contradicting HARC.

Consequently s(A)=1. The annulus and S disk each have odd w, so each has w=1, while the H disk has w=0. Denote the S disk by P_S and H disk by P_H. The complete profile is

       complement      H tips   S tips  H flats  S flats   p   q
       annulus A          3        2       0        1      3   3
       disk P_H           3        0       0        0      0   1
       disk P_S           0        2       0        1      1   0

All H roots are in A. HARC and W_H=0 require at least three split H tips, and p(A)=3 forces exactly three simple split tips, exhausting A's H resource. The other three H tips are unsplit. HARC at equality gives three tips on each of the three closed arcs between roots. In particular the split H tips alternate around H. The only remaining H physical branch resource is p(P_S)=1; it must be at a single internal degree-three branch because P_S has no H exterior vertex.

All square roots likewise lie in A. There is at least one open square root, and A has only one square flat, so B_S=1. SQARC with B_S=1 implies 4+s_split,S<=2(1+s_split,S), hence s_split,S>=2. A contains two square tips and q(A)=3, so exactly two split square tips, one open square root, each simple. This uses all q(A). The other two square tips in P_S are unsplit. P_S's sole square flat F is an added return cut (its q=0). It is the only added exterior cut in the entire diagram.

The square has three closed arcs between physical roots; each has exactly two square tips by SQARC at equality. The arc between its two split tip roots that does not contain the open root is a full square side, so the split tips are adjacent. Each other arc has one split tip and one unsplit tip. The open root is therefore on the side connecting the two unsplit tips, opposite the side connecting the two split tips.

The two refined square flats lie on distinct sides: otherwise there would be three whole square sides, which cannot pair among themselves in no-cross, and cannot pair to proper intervals. All four proper square intervals must pair among themselves. The physical-root side has endpoint classes P_S,A,P_S in that order. Its two intervals cannot pair to each other, since matching their common flat to itself creates a singleton class, and the other bit identifies P_S with A. The two proper intervals therefore pair in parallel to the side containing F. That side has F in P_S; both its tips must be in A in order to match the two class pairs (P_S,A). It is exactly the side connecting the split tips. The two remaining full square sides, opposite each other, pair to each other. Their unsplit tip endpoints are the two square tips in P_S. Their other endpoints are in A. All these assertions use actual endpoint bits/classes, not just side length sums.

In particular the endpoint circuit of P_S has precisely three vertices, the two unsplit square tips U,V and the added square flat F. Its three paired flag links join U to V (the full-side pair of length a) and F to U,V (the two proper pairs, of lengths x,a-x for 0<x<a). There is no extra link, since a degree-two circuit on three vertices with a single component has exactly these three edges. The lengths at F sum to a because its side has no other refined flat.

## 3. A forced T at the unique hexagon internal branch

This is the terminal geometric obstruction for §2.2. The proof uses the actual finite return itineraries, not just the abstract side graph, to force three straight segments in H.

Let O be the unique H internal degree-three branch in P_S. Klocal gives a singular finite path from F to a through state in P_S. There is no other internal resource there, so the terminal through state is an owner at O whose Jordan boundary passes straight through O. Its local interior is a half-disk. There is one such straight-through sector. The other two owner interiors partition the complementary half-disk, and the three owner sectors in the finite physical graph are the three local branches at this point.

We detail the local tracing argument to avoid assuming straightness, tangents or a fixed-length parametrization of arbitrary internal seams.

**Corner tracing in this disk.** Start at either U or V in the square, where exactly one owner contains the full local 90-degree square sector, because the tip is unsplit. Transport both incident straight collars by its congruence to the other placement. If the transported point is an ordinary internal seam point, the local shared Jordan boundary is that of exactly two pieces, and the second owner has the complementary local sector of angle 2pi-theta. Its two straight collars are those of the seam. Switch to that owner and transport again. At a point which is neither a physical branch nor a refined exterior vertex, these steps are unique and reversible. A congruence preserves the unsigned sector angle, even when it reflects. An ordinary seam switch exchanges 90 and 270 degrees.

Each of these two-ray paths reaches an original branch or an exterior vertex in finitely many steps. For this assertion follow either one of the two collars using the finite itinerary of its adjacent regular exterior interval (R1). Until the first original branch or exterior stop, both collars follow the same owner sequence: at an ordinary internal seam the same second owner meets both collars. The endpoint of the transported interval follows that itinerary in the closure of the finitely many carrier occurrences. If the itinerary reaches exterior with no intervening branch, the collar state reaches an exterior vertex. All points followed lie in the same complementary component P_S (they are endpoints of the corresponding return strips or connected to their gap by the point paths). There is no H exterior vertex of P_S, no S physical root or internal branch there. An ordinary point of an exterior side has straight local boundary and cannot be a transported 90/270-degree corner. An unrefined exterior vertex cannot occur, since all tips are marked.

A return to an unsplit S tip without encountering O would have an even number of owner congruence steps, and one fewer internal seam switches, hence an odd number of angle complements. Its sector would be 270 degrees, which is impossible in the square. It cannot reach F either, whose local sector is straight. Thus the first stop is O. The transported sector there is 90 or 270 degrees; it cannot be the straight-through sector, and 270 degrees cannot lie in the remaining half-disk. Hence it is 90 degrees. The two tip paths end in different owner sectors: otherwise reverse the same ordinary collar transports/switches from that sector, which uniquely recover the initial exterior state, giving U=V. The path from F ends in the straight-through sector, as supplied by Klocal. Along this last path both straight collars travel together until the through state, since all intermediate physical matches are ordinary (the only physical branch in P_S is O). Consequently the local three sectors at O have angles 90,90,180. Their separating germs are straight: the through owner's two opposite rays, and the common perpendicular ray of the right-angle sectors. No regularity claim is made about the rest of the seams.

**Trace the lengths, not only the angles.** For each of the three paired flag links of the P_S endpoint circuit, follow the corresponding full regular interval along its actual return word from the indicated endpoint. At every step its closed image is a straight segment of the same length, by continuity of the isometries from the open interval. Up to the first branch/exterior stop its endpoint path is precisely the ordinary collar tracing just described. Therefore each of the two interval flags incident to U or V reaches O on the respective two rays of its right-angle sector, and the two flags at F reach O on the two opposite rays of the through sector. At a branch endpoint the band switch along a ray goes to the unique other owner of that straight seam germ. In reverse the ordinary trace in that owner sector reaches the corresponding exterior state (U,V or F) uniquely. Thus at O the ray between the two right-angle sectors is the flag link U--V; the two rays between those sectors and the through sector are the links U--F and V--F. This identification does not say that a whole exterior return is a direct congruence: it uses the actual itinerary and its unique ordinary continuation on both sides of the first branch.

It follows that H contains a straight perpendicular stem of length a from O and a straight bar through O with the two opposite parts of lengths x and a-x. Indeed each required interval, transported to the H occurrence at O, has that length; it is contained in the relevant owner boundary and hence in H. If the rest of an incident physical seam curves, the transported segment still exists, because the corresponding actual regular return interval is straight at every step of its itinerary. No synchronization of the unused portions of the boundary is needed.

This argument is also a useful local "three-flag T" lemma: a complement disk with no exterior vertices on one level, one simple internal branch with a through state on that level, and on the other level just two unsplit right-angle tips and an added flat, forces the three endpoint-link lengths on the T. The lemma is used only with the exact branch and flag inventory above. It is not a statement that arbitrary corners can always be traced finitely without the exterior-band hypothesis.

**Circumdisk inequality.** Put O=(0,0), the bar endpoints (-x,0),(a-x,0), and stem endpoint (0,a). If a disk of radius 1 contains all three, its center (c,d) must satisfy

    (a/2)^2+d^2 <=1

because the larger of the two horizontal distances from c to the bar endpoints is at least a/2. The stem endpoint also implies d>=a-1>0. Hence

    (a/2)^2+(a-1)^2 <=1,
    (5/4)a^2-2a<=0,
    a<=8/5.

But a=sqrt(3 sqrt(3)/2)>8/5 (square and compare, or use sqrt(3)>128/75). Contradiction. This is a containment obstruction in the unit circumdisk of H. It holds for every split fraction x and every orientation/reflection of the T. In particular we do not need any restriction on a missing reflection axis or on the location of O relative to the center.

This closes the only remaining disconnected-exterior profile, including both-reflection subgroup cases that escaped R2/R3 DFA.

## 4. Connected exterior: eliminate Mobius and reflecting annular returns

The following low-rank group argument avoids assuming an invisible relative generator has a rational angle. We use the rank-two owner free group F_2 obtained by collapsing the two level graphs to the two vertices of the three-owner graph, as in R1 and R2. Its loop image from N is L_0. After a cross alignment all exterior return linear matrices are in the finite orthogonal rational-angle group determined by the directions in K=Q(sqrt(3)); their loop images form a finite subgroup of O(2). The actual F_2 linear image G need not be finite a priori.

### 4.1 One Mobius complement

Let b be a based Mobius core word in F_2, based using its boundary in N. The boundary word is conjugate to b^2 or its inverse. All other complementary boundary words are trivial in F_2 because they bound disks. F_2 is generated by L_0 and b, by van Kampen (attach the Mobius core and its boundary relation, then disk faces).

The boundary-word relation of N in the ordinary integral abelianization of F_2 gives

    2[b] in 2 im(L_0 -> Z^2).

Indeed for orientable N the sum of its boundary classes is zero. For nonorientable N a standard surface presentation expresses the sum of the oriented based boundary classes as twice an integral sum of its reversing generators (up to signs); those generators belong to L_0. Since all disk boundaries map to zero, the sole remaining boundary is ±2[b]. Torsion-freeness of Z^2 implies [b] lies in the image of L_0. Generation then gives

    im(L_0 -> F_2^ab)=Z^2.                            (MB)

Since the Mobius core reverses the orientation character, MB forces a reversing word in L_0, and N has a reflecting return. We used here the determinant character of the owner representation as the orientation character of the actual surface, not an assumption on the signs of the individual owners.

In the mixed-sign regime choose a free basis with one preserving generator r and one reversing generator s (a Nielsen change if both initial generators reverse). Their linear images are a rotation and a reflection. If that rotation is infinite order, the linear image G is infinite dihedral, with its rotation subgroup infinite cyclic; there are no nonidentity finite-order rotations. The finite linear image of L_0 is then contained in {I,R} for one reflection R. This cannot generate the abelianization G^ab=(Z/2)^2. On the other hand MB and surjectivity F_2 -> G imply it must generate G^ab. Contradiction.

Therefore G is finite. Every rotation in G is a root-of-unity rotation, and a reflection from L_0 is visible with matrix in K. These generate a totally real algebraic matrix-entry field: adjoin sines and cosines of the finite rotation angles to K; every reflection is one such rotation times the visible reflection. In the aligned frames all actual relative linear matrices belong to this field. One original owner matrix can be gauged to identity; the other owner matrices are the relative loop matrices. The exterior direction coefficients are still in the same field. Since a^2=3 sqrt(3)/2 has a negative embedding, a cannot belong to any totally real algebraic extension of K. Apply R2 DFA_ext to the disks and Mobius complement, all of nonnegative Euler characteristic. This gives a contradiction.

This proves the complete Mobius exclusion, including the initially conceivable trivial exterior character. In fact MB already excludes an entirely preserving exterior system in the Mobius case.

### 4.2 One annulus and at least one reflecting exterior return

If the original mixed-sign linear group G is finite, exactly the visible-reflection field argument just given applies, with DFA_ext for the annulus. There is no assumption about the order of a missing rotation generator.

If G is infinite, it is infinite dihedral by the two-generator argument. All exterior loop rotations are identity, and all exterior reflections equal a single R in the aligned cap frame. Every annulus boundary circuit has orientation-preserving linear holonomy and hence identity. All disk boundary holonomies are also identity. The real dimension formula R2 DEF-R gives, with z_nd=2, L_neg=0 and d0=1,

    dim_R H_R = 4k-8-2 z_nd+2 d0 = 2.

Here d0=1 because N is connected, cross alignment identifies the two cap frames, and the common fixed-vector space of the exterior transports {I,R} is the reflection axis.

The quotient splits into the parallel and perpendicular eigenspaces of R, because R commutes with every exterior transport (and hence preserves closure and endpoint potentials). The area form vanishes on each eigenspace separately: on either one all vectors in both aligned caps lie along one fixed line, and their determinants vanish. On the other hand rational side separation gives two compatible scalar-length assignments with cap scale pairs (1,0),(0,1). To see this, for the unsigned side matrix M use the actual solution M l=b_H+a b_S and a irrational; rational left-nullspace separation gives both independent row-demand vectors in im_Q M. The direction-weighted assignments close both caps and obey the actual paired vector rules, with signed intervals allowed. Their double areas are respectively 3 sqrt(3) and -2. Thus the area form on the quotient has rank at least two. Each eigenspace must be one-dimensional, and the area has the form kappa X Y with kappa!=0 in their coordinates.

All closure and coherent-potential equations, and the two eigenspace projections, are defined over K, since R is a visible reflection. The actual scalar length assignment has total directed area zero. It must therefore have one quotient component zero. Impose that component's vanishing as a linear condition over K on the scalar-length system (equivalently require the projected vector assignment to be a coherent potential difference). Together with the two side scales and closure this is a K-linear homogeneous system. Its scale projection contains (1,a). Because a notin K, it has dimension two over K, and so contains (1,0),(0,1). But every such formal assignment has one quotient component zero, hence area zero, contradicting either single-cap nonzero area just computed. This uses AQ on the finite exterior quotient, not a formal affine extension to wild interior boundaries.

This closes the connected annular regime with reflecting returns. The argument also shows why simply assuming that every original relative rotation is rational would have missed a genuine infinite-order alternative.

The only remaining connected regime has one annulus and **all exterior returns preserving**, even if one original owner motion reverses orientation. We treat it without any information about the original relative angles.

## 5. Connected preserving annulus: intrinsic norm obstruction

Let e=(10+W)/2. There are e-4 disk complements (Euler sum e-4), and the annulus has two boundary circuits, so c=e-2 actual endpoint classes. All disk holonomies are identity; the two annulus linear holonomies are conjugate (possibly inverse), so either both identity or both nonidentity. Let r be their nonidentity count, 0 or2, and epsilon be 1 if the connected exterior linear character is trivial, otherwise 0. R1 CPIECE gives

    dim_C H = e-2-c+r+2epsilon = r+2epsilon.

If r=0 and epsilon=0 this dimension is zero, contradicting the nonzero one-cap area from rational separation, as in §4.2. If epsilon=1 then r=0. In every surviving case the complex dimension is exactly two.

Use the complex field F=Q(i_complex,sqrt(3)) with its actual complex conjugation, and let M be the unsigned side incidence matrix (10 rows, e columns). One occurrence per cap-side position, loops counted twice. Let b_H,b_S be 1 on their respective six/four full sides and zero on the other. Rational separation supplies u,v with M u=b_H, M v=b_S. Write

    V_Q=M^(-1)(span_Q{b_H,b_S}),   N_Q=ker_Q M,
    Omega(x,y)=sum_sides sum_(p<q)
            (x_(pair p) y_(pair q)-y_(pair p) x_(pair q)),

where side orders are the directed cap orders (H positive, S negative). Assign each occurrence its tangent times its complex coefficient. Since all returns preserve, the compatible partner tangent is the negative transported tangent; common complex coefficients are compatible. The resulting vector assignments close on both caps and map to H. Expanding the ordered determinants within a full side and its chord gives the Hermitian area form

    Q(z)=3 sqrt(3)|X|^2-2|Y|^2+(1/(2 i_complex)) z* Omega z,
    M z=X b_H+Y b_S.

On u,v its matrix is

    G = [[3 sqrt(3), -i_complex D/2],
         [i_complex D/2, -2]],     D=Omega(u,v),
    det G=-6 sqrt(3)-D^2/4 <0.                         (HP_SH)

The nondegenerate plane has already filled the dimension-two quotient. As in DR3 KR, the principal 3-by-3 determinant on u,v,k for k in N_Q is (2 P^2-3 sqrt(3) Q0^2)/4, where P=Omega(u,k), Q0=Omega(v,k). (Only the two squared terms survive because the off-diagonals are purely imaginary.) It vanishes by the dimension bound, and 3 sqrt(3)/2 is irrational. Thus P=Q0=0. The principal matrix on u,k,k' then forces Omega(k,k')=0. Therefore

    Omega(N_Q,V_Q)=0.

In particular D is independent of the scale lifts. This is the rank-free KR proof for these unit demands, not an assumption of full column rank.

We also need that this Hermitian plane is split over F. The finite orientable exterior polygon quotient obtained by gluing the caps along paired intervals has two faces, e edges and c=e-2 vertices, hence is a torus. The flat unitary line comes from the actual exterior rotations. Its coefficient field is F; all monodromies are twelfth roots of unity after cross alignment. In the nontrivial surviving case r=2, place the two nonidentity vertices (and if desired the remaining vertices) inside a disk by taking a neighborhood of an embedded joining tree. In the complementary once-holed torus choose a primitive integral handle slope of zero rotation exponent (if handle exponents have integer representatives p,q not both zero, choose (q/g,-p/g), g=gcd(p,q); otherwise any primitive slope). Such a slope has a nonseparating embedded simple closed representative. Its monodromy is identity, and its connected complement contains the nonidentity vertices. DR3 §3.1's isotropic-curve argument now gives a nonzero isotropic vector over F: transport a constant coefficient along the curve and use its signed crossings with the paired edges. The cap closures hold, crossing steps have zero determinant sum by noninterleaving, and the vector cannot be a coherent potential difference because the complement has nontrivial holonomy and the jump across the curve is nonzero. The hypotheses of that finite exterior-surface lemma are thus satisfied. If the exterior character is trivial (r=0), the same construction on an ordinary torus along a primitive nonseparating curve gives a nonzero class in H^1(torus;F): its jump has nonzero period on a transverse generator. In this trivial case one can equivalently take any nonzero real-coefficient ordinary cocycle, whose determinant area is zero. This explains the separate trivial-character alternative; we do not apply the nonidentity-vertex hypothesis when it fails.

A nonsingular two-dimensional Hermitian plane with a nonzero isotropic vector has negative determinant equal to a norm from its complex coefficient field to the fixed real field: in an isotropic basis its matrix determinant is minus the squared modulus of the off-diagonal entry, and a change of basis multiplies determinant by another norm. Consequently

    6 sqrt(3)+D^2/4 = z conjugate(z),  z in F, z!=0.

Apply the embedding of F fixing i_complex and sending sqrt(3) to -sqrt(3), which commutes with complex conjugation. Positivity of the conjugate norm requires

    D^2/4-6 sqrt(3)>0,
    |D| > sqrt(24 sqrt(3)) > 6.                       (N_SH)

This exact inequality does NOT require an integer D, a pinned original reflection axis, or any of the physical rotations outside N to be in F. The rest of the proof supplies an incompatible bound from the actual ordered side graph.

## 6. Small ordered side-support bound: |D|<=6

The proof in this section uses only independent positive supports and tiny tree/cycle possibilities. Exploratory graph computations helped discover the bounds but no enumeration output is a premise. All possibilities are covered by the stated component size and degree arguments.

### 6.1 Positive support

Take a nonnegative solution to the actual side demands M l=b_H+a b_S of minimum positive support. If its supported columns were dependent, a nonzero kernel vector supported there would have both positive and negative entries (columns have positive total sum). Vary along it until some positive entry becomes zero, preserving nonnegativity and the row sums. This contradicts minimality. Thus the support columns are independent. Remove zero occurrences from the ordered side lists; every side still has positive demand. The resulting support graph has ten vertices, e'<=e edges, and all components are trees or odd unicyclic graphs (including loops). This follows from the left-null equations lambda_s+lambda_t=0 (2 lambda_s=0 at a loop): a connected bipartite component has row rank one less than its vertex count, and a nonbipartite component full row rank. Independence and connectedness give precisely the asserted two kinds. The number of tree components is 10-e'. Every tree has at least two vertices.

Rational separation on the positive support supplies u,v supported there, and their D equals the original D by KR. Pure components contribute zero because only one scale is needed on them. Every leaf in a mixed component is a short (H) side joined to a long (S) side. Indeed a leaf of demand a either exceeds a shorter neighbor or exhausts a same-length neighbor, and a short leaf adjacent to a short side exhausts it; exhaustion would make an isolated equal-side edge, not a mixed component. A long side cannot be adjacent to two short leaves because 2>a. Every mixed tree therefore has at least two short and two long vertices, and the two type counts are even: subtract the row sums on its two bipartition parts and use irrationality of a. Any pure tree is an isolated equal-side edge.

In all estimates below the coefficient vector of a supported edge is (u_e,v_e); its actual length is u_e+a v_e. A side's local contribution to D is the sum of ordered determinants of its incident coefficient vectors, with two occurrences for a loop. A degree-two side with incident vectors h and b-h, where b is its demand vector, has absolute contribution |det(h,b)|. A leaf has zero contribution. These elementary facts suffice.

### 6.2 At most seven supported edges

If e'<=7 there are at least three tree components, using at least six vertices. A mixed tree can have at most six vertices; its type counts are (H,S)=(2,2),(2,4),(4,2). Each has exactly two leaves: with two H vertices there are at most two H leaves, and with two S vertices the distinct-neighbor rule gives at most two leaves. Hence the tree is a path with H endpoints and S adjacent to each endpoint. The possible type orders and edge length sequences are

    H S S H:           1, a-1, 1;
    H S S S S H:       1, a-1, 1, a-1, 1;
    H S H H S H:       1, a-1, 2-a, a-1, 1.

Each interior vertex contributes at most 1 in absolute value, by the coefficient recurrence (edge coefficients alternate by subtracting from the row demand). Thus the respective absolute D bounds are 2,4,4. There can be at most two mixed trees.

If a mixed unicycle is present, it has at most four vertices. We record all relevant shapes, with their direct local determinant bounds:
- Triangle alone: three degree-two rows, coefficient vectors half alternating sums of the rows. For mixed types (two of one, one of the other) two local determinants have magnitude 1/2, the remaining zero, so |D|<=1.
- Triangle with one H leaf attached to an S vertex: subtract the leaf demand (1,0) from that vertex's row, giving residual length a-1. The other two rows must be both H or both S, since otherwise the largest length a equals the sum of the other two, forcing a zero cycle edge. In both viable cases the two edges at the branch have equal coefficient (-1/2,1/2). Its degree-three local contribution has magnitude at most 1 (the two equal vectors have zero mutual determinant, each contributes at most 1/2 against the leaf). The other two vertices contribute at most 1/2 each. Thus |D|<=2.
- Loop with attached tree: if there are two leaves in at most four vertices, they must be H attached to different S neighbors, giving the path H-S-S-H with a loop at one S. After deleting the leaves, the residual demands on the S vertices are equal a-1, so the ordinary edge exhausts both and the loop would have zero length. Impossible. With a single leaf the attached tree is a path starting at H, then S, ending at the loop. (A tree with one non-root leaf has no branching except the loop-root accounting.) There are at most three ordinary edges. Their coefficients start (1,0), (-1,1) when there is a second edge, then either (1,0) or (2,-1) when there is a third edge. Each non-root interior side contributes at most 1. At the loop root let h be the entering edge coefficient; the two loop occurrences have common coefficient (b-h)/2. Their total determinant contribution against h is either zero or ±det(h,b). Its magnitude is at most 2 for the listed incoming coefficients. This gives |D|<=4 for four vertices, <=2 for three, and <=1 for two (the sole two-vertex mixed case H leaf plus S loop).

These are all connected odd unicycles on at most four vertices: the unique odd cycle is a triangle or a loop and any remaining edges form a tree attached to it. If there are no mixed trees, the total number of vertices in mixed unicycles is at most four, so their combined absolute contribution is at most 4 (two two-vertex cases contribute at most 2). If one mixed tree has four vertices, with the two other tree components there are at most two vertices left for mixed unicycles, giving at most 2+1=3; if one mixed tree has six vertices, no vertices remain for unicycles, giving 4. Two mixed trees each have four vertices, leaving exactly one pure tree and giving at most 4. Therefore

    e'<=7 implies |D|<=4.                            (D7)

This excludes all W<=4 by N_SH, and also any rank-deficient side system in W=6. Notice that we have made no assertion that a reduced support still realizes the original endpoint classes.

### 6.3 Eight supported edges: use actual tip classes

By D7 and N_SH, any surviving W=6 model must have e=e'=8. Thus the original actual side columns are independent: no interval was removed, and actual endpoint restrictions now apply to the support itself.

LED gives four disk complements. Since there are only four tip units, each has exactly one, and the annulus has no tips. Hence the two H-tip disks each contain exactly three H tips and no S tip, and the two S-tip disks each contain exactly two S tips and no H tip. In particular

    no cross return can match an H tip to an S tip.  (NT)

An entire short H side paired to an interval on a long S side therefore requires an inner S interval, with neither endpoint a square tip. A long side of degree d>=2 has exactly d-2 such inner intervals. In a mixed component every long vertex is nonleaf, by the leaf rule above.

**There is no mixed tree.** Every leaf is H, and its incident edge must occupy a different inner S interval by NT. If a tree has l leaves, the sum of degree excesses d-2 over all nonleaves is l-2. Yet the inner intervals at the long vertices alone must number at least l. Contradiction. Thus both tree components (there are 10-8=2) are pure isolated edges. At most six vertices remain in mixed unicycles.

**Structure of every mixed unicycle.** In a unicycle the nonleaf degree excess sums to l (the number of leaves). All leaves are H with different long neighbors (2>a), and each needs an inner interval there. Therefore every degree-excess unit is at a long vertex used by a leaf; every such branch has degree exactly three, with one H leaf occupying the middle of its three occurrences. All other nonleaf vertices have degree two. Deleting all leaves leaves a connected 2-regular graph, namely the unique odd cycle. We may thus describe the graph as an odd cycle with at most one short leaf attached at a long vertex, and its leaf occurrence is the middle one. No tree attachments of other shapes survive NT. This is the essential use of the physical endpoint classes, rather than only the unsigned length graph.

We bound |D| for these small cycles, keeping the forced middle order.

**Cycle without leaves.** A mixed cycle of length n_c<=6 is of length three or five. The coefficients of an edge are half alternating sums of the pure row demands. If the cycle has h short and s long vertices, an H vertex has |det(edge,(1,0))|<=s/2 and an S vertex has |det(edge,(0,1))|<=h/2. Thus |D|<=hs, at most 2 for length three and at most 6 for length five.

**Loop with leaf.** The loop vertex is long with one short leaf and two equal loop occurrences. With the leaf in the middle the local determinants even cancel, but the weaker bound |D|<=1 is sufficient.

**Triangle with leaves.** Write X=(1,0), Y=(0,1) for ordinary short/long cycle rows and Z=(-1,1) for a long cycle row after removing its short leaf. The length demand of Z is a-1. Let the incoming cycle edge at a branch have coefficient (u0,v0), the leaf X, and the other edge Z-(u0,v0). Since the leaf is middle, its ordered determinant sum, up to reversal sign, is

    det((u0,v0),X)+det((u0,v0),Z-(u0,v0))
        +det(X,Z-(u0,v0))
      = u0+1-v0.                                    (MID)

If there is one Z, the other two rows are both X or both Y (the mixed X,Y case has a zero edge as above); the two edges at Z are Z/2, MID vanishes, and the other two vertices each contribute at most 1/2, so |D|<=1. If there are two Z, the other row cannot be Y since 2(a-1)<a. For other row X the cycle edges are X/2,X/2,Z-X/2; both branches contribute at most 3/2 by MID and the X vertex contributes zero, so |D|<=3. If there are three Z all cycle edges are Z/2 and MID vanishes. These cases include every triangle with at most three leaves.

**Five-cycle with one leaf.** With at most six vertices in the mixed component, exactly one branch Z is possible. The four other rows are X or Y. The two adjacent cycle edges at Z have actual positive lengths summing to a-1. The odd-cycle half-alternating-sum formula expresses either of their lengths as

    ((a-1)+j(1-a))/2 = (1-j)(a-1)/2

with integer j (two positive and two negative terms among the other four rows). Positivity of both adjacent edges forces -1<j<1, hence j=0. Therefore both coefficients are Z/2 by irrationality of a, and MID is zero. The four other rows have equally many X in the two parity positions of their order from Z around the cycle. If they are all equal, each ordinary vertex contributes at most 1/2, total at most 2. Otherwise there are two X and two Y, one of each in each parity group. Up to reversal their possible ordered words are XXYY, XYYX, YXXY (and their reverses; YYXX is the reverse of XXYY). Starting with Z/2=(-1/2,1/2), successively subtract the incoming coefficient from the row to get the next coefficient. The four absolute determinant contributions are:
    XXYY: 1/2,1/2,1/2,1/2;
    XYYX: 1/2,3/2,3/2,1/2;
    YXXY: 1/2,1/2,1/2,1/2.
For instance after the first X in XYYX the coefficient is (3/2,-1/2), after the next Y it is (-3/2,3/2), and so on. Thus the largest total is 4. These short row words are derived from parity and positivity, not a geometric matching enumeration.

There are no other mixed unicycle types: the odd cycle has length 1,3,5 and the total size is at most six. For any case except a leafless five-cycle, the absolute contribution is at most its number of vertices. If a leafless mixed five-cycle occurs, at most one vertex remains outside it and the two pure trees, so no other mixed component occurs. Its bound is 6. In all cases the combined bound is

    |D|<=6.                                         (D8)

This contradicts N_SH. It closes W=6 with all preserving exterior returns, including all endpoint holonomy possibilities and irrespective of the unseen original reflection coefficient.

Together §§4–6 exclude every connected exterior regime. Together with §3 and the fixed R3/R4 reductions this proves SH.

## 7. Numerical consequences and construction investigation

### 7.1 Complete three-piece classification at the stated paper level

R1 excludes all distinct regular pairs with two pieces and leaves only the small three-piece candidate list described there. The fixed Dudeney paper theorem excludes (3,4); R2 excludes (4,5),(5,6); R4 excludes (3,6). The last candidate (4,6) is excluded by the new SH proof. These dependencies give CLASS3:

    3<=m<n implies d(m,n)>=4.

The diagonal has d(m,m)=1. No classification of four-piece pairs is asserted. The result allows reflection and arbitrary Jordan boundaries, with positive boundary area. It neither assumes general equivalence with polygonal dissection nor adds a requirement of full internal synchronization.

### 7.2 Public source check (2026-12-11 JST)

The following public records were inspected for the requested triangle/hexagon construction search. Evidence types are kept separate.

- N. J. A. Sloane, [OEIS A110000 internal record](https://oeis.org/A110000/internal), record revision header Jul 13 2026: offset 3; initial values 1,4,6,5,8,7,8,7. The title states conjectured minimum and comments permit turning over and require simple bounding curves. Thus the n=6 value 5 is NOT evidence for optimality. The main A110000 page was not directly accessible on one retrieval, but this internal record was accessible.
- Gavin Theobald, [Triangle Dissections](https://www.gavin-theobald.uk/HTML/Triangle.html), section Triangle — Hexagon: five-piece construction attributed to Harry Lindgren; method TT2. The catalogue author states he knows no other five-piece solution. This verifies the catalogue entry, not an independently reconstructed coordinate witness.
- Gavin Theobald, [Hexagon Dissections](https://gavin-theobald.uk/HTML/Hexagon.html), section Square — Hexagon: five-piece first construction attributed to Paul-Jean Busschop; a different translational five-piece construction is also catalogued. Triangle — Hexagon agrees with the triangle page.
- Gavin Theobald, [TT2 Dissections](https://www.gavin-theobald.uk/HTML/TT2-Dissections.html): explains strip overlay with twice the shape area and paired duplicate pieces. This is a construction approach, not a lower-bound theorem.
- Theobald, [Hexagonal Hole Dissections](https://www.gavin-theobald.uk/HTML/HoleHexagon.html), section Triangle — Hexagon (4 pieces), explicitly in the hexagonal-hole catalogue. Not a witness for our two simply connected polygons.
- Theobald, [Hexagon to Multiple Triangles](https://www.gavin-theobald.uk/HTML/HexagonToTriangles.html), section Hexagon — 2 × Triangle (4 pieces), explicitly two triangles rather than one. Not a witness for d(3,6).
- [OEIS A110312](https://oeis.org/A110312), search/index record distinguishes constructive bounds from conjectural entries. Its internal page failed direct retrieval in this round; retain the earlier R1 source ledger for the square-octagon and square-dodecagon upper entries rather than asserting a fresh full recheck. The first-hand Theobald hexagon catalogue above independently confirms the square-hexagon construction count.

No new published exact four-piece ordinary triangle/hexagon witness was identified in those sources. This is a bounded source investigation, not a literature-wide proof of absence. We did not acquire/reconstruct the Lindgren diagram's exact coordinates or certify the five-piece witness independently in this round. Thus the construction upper values used in the intervals below remain the inherited published construction bounds, not freshly certified exact witnesses.

### 7.3 A restricted four-piece construction route that cannot work directly

One natural shortcut would be to use the usual equilateral-triangle tessellation and the usual hexagonal translational tessellation in a single common full-plane group, then take overlap pieces of a fundamental region. The primitive translation lattice of the triangle tessellation of side sqrt(6) is triangular with basis vectors of that length; the hexagon center lattice has nearest-center separation sqrt(3) and triangular basis. Equal areas imply that the former primitive period parallelogram has twice the area of the latter. If these two full tessellations had the triangle primitive lattice as a common translation sublattice (index two in the hexagon lattice), in particular a vector of length sqrt(6) would be a hexagon lattice vector. Its squared length would be 3(p^2+pq+q^2) for integers p,q. This would require

    p^2+pq+q^2=2,

impossible modulo 3, since that form takes only 0 or1 modulo 3. Thus this direct primitive common-lattice overlay is unavailable, regardless of a global rotation/reflection. This rules out that specific proposed simplification, not strip-overlay constructions (TT2 is not the same as a common full-plane lattice), nonstandard tessellations, larger-period overlays, or arbitrary four-piece dissections.

The exact construction search remains incomplete. We have neither an exact four-piece triangle/hexagon construction nor its general impossibility; no numerical near-match is promoted to a witness. In particular SH and CLASS3 do not establish any new exact minimum of 4 or5. The new work was concentrated on the last three-piece exclusion.

### 7.4 Updated sequence intervals

| Pair | Previous lower–upper | New lower–upper | Status |
|---|---|---|---|
| (3,6) | 4–5 | 4–5 | four-piece question open |
| (4,6) | 3–5 | 4–5 | three pieces excluded |
| (4,8) | 4–5 | 4–5 | four-piece question open |
| (4,12) | 5–6 | 5–6 | five-piece question open |

All upper values are construction catalogue bounds inherited from R1. For the earlier A110000 lower table the n=6 row already changed to 4 in R4; there is no additional numerical improvement in that series claimed here. The earlier correction d(3,19)>=7 is retained. For A110312 n=6 the lower bound changes from 3 to 4. Other previously established sequence bounds are unchanged. The new global uniform lower bound 4 for distinct pairs is the classification result, not a substitute for the stronger previously established formulas at larger n. No OEIS edit is made. No new exact nontrivial minimum is claimed.

## 8. Mathematical verification boundary

The new proof uses:
1. the small resource alternatives W=2,4 for disconnected N and the pure disk count;
2. the actual three-flag local corner tracing to the unique through branch, with the exact circumdisk bound a<=8/5;
3. ordinary integral abelianization of a Mobius boundary relation, plus the two-generator finite/infinite dihedral split;
4. the real eigenspace splitting of the exterior area plane and field separation;
5. the rank-two preserving Hermitian form, intrinsic isotropic torus class, and negative-conjugate norm inequality;
6. the explicit positive-support tree/odd-cycle bounds with actual endpoint NT and forced-middle order.

The physical T argument does not count all true corners of a material piece, or require the internal graph to be straight. Its finite endpoint tracing uses precisely the inherited selected-carrier/exterior-return interface and the local added-cut-through-state lemma. The norm proof does not require full column rank, a common field for invisible original rotation matrices, or any finite list of possible original rigid motions. The support calculation treats no reduced support as an actual endpoint diagram; NT is used only after proving all eight actual columns must survive. The only local order calculations are paths or cycles of at most six mixed vertices, derived from component size, positivity, and leaf resources. Exploratory graph calculations confirmed D7's small-support estimates and helped find NT; none of their generated instances or counts is a proof premise.

The complete written proof is at paper level, with the pinned inherited lemmas as explicit inputs. It has not undergone independent adversarial referee review or Lean verification. No independent full replay of all earlier paper proofs is claimed, and no claim about published priority is made. In particular the requested second major goal of a new exact minimum remains unmet. The next concrete minimum gaps are now the three original one-piece intervals plus square/hexagon [4,5]; no candidate catalogue alone settles them.

Only ROUND-05.md is added to the independent research branch, preserving all other artifacts and branches.
