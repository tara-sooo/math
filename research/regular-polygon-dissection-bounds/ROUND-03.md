# Round 03 — Compressed cross returns, low-rank height defects, and a reflected side-kernel obstruction

Independent mathematical research, 2026-12-11 JST.

Fixed inputs:
- [Regular-polygon Round 01](https://github.com/tara-sooo/math/blob/8df2ee86f87b8aafe61d18b28c48362abf310c8b/research/regular-polygon-dissection-bounds/ROUND-01.md), blob 85bd240ee4f5c56719d464688692c0a9168596c6, R1.
- [Regular-polygon Round 02](https://github.com/tara-sooo/math/blob/0b7627efe171387d3a88182441cff7c454a94933/research/regular-polygon-dissection-bounds/ROUND-02.md), blob e494b9d539bfc89f2e5d83683f76b3b58d9ff57c, R2.
- [Dudeney direct shortening Rounds 01–04](https://github.com/tara-sooo/math/tree/9b6065aff58854e13cf928b84afca556cf1d1ceb/research/dudeney-curved/direct-shortening), DR1–DR4. Use their finite height-displacement identity (HD), not the old synchronized internal vertex system.

Both R1/R2 pins were read back. The existing research branch was at the exact R2 commit before this round. No change to those manuscripts, the Dudeney project, the equivalence project, or any Lean/formalization branch.

## 0. Results and status

The following are new paper deductions from the pinned arbitrary-Jordan exterior interface. All unconditional dissection restrictions below allow arbitrary closed Jordan disks, reflections, positive-area boundaries, exact covers, disjoint interiors, and no finite perimeter or finite-turn assumption. They do not require internal residual finiteness, full synchronization, or general polygonalization.

1. **Compressed cross blocks (CB).** A tip-free complement with exactly two refined flats can be suppressed along crossing returns. Every remaining crossing block lies in one full side of each polygon, has equal positive length on the two sides, and has endpoints at polygon tips or exceptional flats. This is a counting compression, not a new synchronized physical dissection.
2. **New unconditional symmetric general lower bound (CG).** Write E=gcd(m,2)+gcd(n,2), G=max(gcd(m,n),E), and let L>1 be the equal-area longer/shorter side-length ratio for distinct polygons. With q=ceil(L)-1 and lambda=1+1/q,
       d(m,n) >= 1+ceil((m+n-2G+(G-E)/lambda)/4).
   In particular the ratio-free formula 1+ceil((2(m+n)-3G-E)/8) always holds. It improves GEN by a quantity linear in G-E when that difference grows. For m>=4 and n=2m it gives 1+ceil((5m-2E)/12). These are actual bounds, not merely conditional diagrams. For example d(12,24)>=6, d(20,40)>=9, d(100,200)>=42, versus R2 GEN+ respectively 5,7,27.
3. **Triangle/hexagon:** all no-cross cases, W=3, and total complementary free rank 2 are excluded. The remaining W=5 model has connected exterior N, exactly three tip disks and precisely ONE tip-free nondisk, an annulus or Mobius band with two or four flats. If W_T=4, a single cross is excluded. This is a substantial reduction but NOT a proof that three pieces are impossible.
4. **Square/hexagon and an infinite equality family:** for square versus regular (4j+2)-gon at the R1 lower equality k=j+2, beta_tot<=2. The entire beta_tot=2 regime must be no-cross, with exactly two mixed annuli, each containing one flat per cap, and all other components pure-cap disks. There are only two resource profiles W=4 or6, specified below. Both cap neighborhoods are nonorientable. For j=1 the two placements each have exactly two simple open boundary roots and two units of internal branch resource. No connected-exterior rank-two regime survives. Rank one and the stated disconnected rank-two cases remain; no full square/hexagon exclusion is asserted.
5. **Rank-two complement HD:** explicit formulas for all four compact connected surfaces with boundary and free rank two. In particular a pair of pants has a semidefinite height defect proportional to the squared distance between two rotation centers. This yields an extended DFA without a common affine fixed point if it is the only potentially nonzero complement defect. A one-holed torus can contribute only an oriented translation parallelogram, and the two nonorientable types have explicit glide terms. These give genuinely stronger conditional low-rank area obstructions.
6. **No-cross DFA with unknown subdivisions:** a reflection on the unaligned cap pins its direction through a totally real extension of the actual matrix field; a preserving unaligned cap can instead use a one-scale skew-radical criterion, allowing its arbitrary real subdivision kernel. These are precise conditional extensions; an arbitrary disconnected-return DFA is not established.
7. **Reflected real side-kernel theorem (RSKR, RHKR):** use ordinary unsigned incidence for real step coefficients and signed incidence for imaginary step coefficients. The mixed ordered pairing's rank is given exactly by artificial endpoint-cycle fixed spaces; its restriction with the two real scales has exact rank 2 rho+t+2 (under the nonsquare scale-ratio hypothesis). Combining with DEF-R gives a reflected defect budget. Vanishing of the mixed pairing implies signed GAP/PAR and excludes reflecting same-side pairs. In the preserving regime the older complex HKR can be stronger; the new theorem genuinely covers reflecting returns without complexifying a reflection as a rotation.
8. **Square versus regular 4j-gon at k=j+2:** uniform W<=8, beta_tot<=2 for even j, <=3 for odd j, and <=2 for every j when W>=6. W=0 consists only of one to three mixed annuli (at most two for even j). These bounds include reflection and disconnected exterior regimes. This advances the common equality theory but does not prove d(4,4j)>=j+3.
9. Recalculate both sequence lower tables from their actual formulas and explicitly correct R2's n=19 triangle row. No new exact minimum, upper construction, or verified improvement to the catalogue upper bounds.

Thus the three-piece candidate list remains {(3,6),(4,6)} (using the inherited Dudeney result); d(4,8) remains in [4,5], d(4,12) in [5,6]. Neither a 3-piece witness nor a 4-piece octagon/5-piece dodecagon witness was found. We do not announce a complete classification.

The proofs are paper proofs, conditional only on the specified earlier geometric interface and the explicit hypotheses where stated. No independent referee review, Lean verification, or new literature-priority claim. The earlier Dudeney terminal route is not re-audited. No large finite matching enumeration is used. Small integer ledger profiles were explored for orientation, but the proofs below are resource/graph arguments, not an exhaustive matching checker.

## 1. Common notation and a compression theorem

Use R1 ANGLE, EULER, Klocal and R2 TF, SCV, TFL. For a complement P let (t,v) be its two tip counts, (p,q) its two resources, w its refined flats, chi its Euler characteristic, and delta=q-p. For k pieces let R=2(k-1). Then

    delta=2t/m-2v/n is an integer,
    2chi=t+v+w-p-q,
    sum p=sum q=R,
    W=sum w=B+K,
    2 sum chi=m+n+W-4(k-1).

Every complement has boundary, and every boundary circuit has a refined exterior vertex. A tip-free complement has chi<=0, w even and w>=2 (R2 TF). Write g0 for the number of tip-bearing components, h for the number of tip-free components. Define

    f=W-2h >=0.                                     (F)

This is the flats in tip-bearing components plus the excess above two in tip-free components. Consequently

    beta_tot=g0+h-sum chi
            =g0-(m+n-4(k-1))/2-f/2.                 (BETA)

The parity of w in a tip group is t+v-delta mod2. In particular f is at least the number of odd-parity tip groups.

For clarity a mixed *component* meets both caps, and a mixed *endpoint class* contains vertices of both caps. A mixed disk has exactly one endpoint class. A nondisk component need not have a mixed class; its separate boundary circuits can belong to different caps.

### 1.1 Compressed cross blocks (CB)

Call a refined flat regular for this compression if it is in a tip-free complement with exactly two flats. Other flats are called exceptional. This terminology is only for this argument, not R1's regular point-return domain.

Normalize the shorter full side to length 1 and the longer to L>1. Let E_L be the number of exceptional flats on the longer polygon. Consider an actual crossing interval pair. If its long occurrence ends at a regular flat, R2 TFL applies: the two flats of that complement lie on opposite caps in the same endpoint circuit; both intervals at each flat cross, and the two long intervals pair to the two short intervals incident at the other flat. This also follows directly from SCV since there is just one vertex on each cap in that circuit.

Merge adjacent crossing intervals along a long full side through regular flats. Stop at any genuine tip or exceptional flat. At each merged join the two partner intervals on the short cap are adjacent at one flat of one short full side. Thus the successive partners form a single contiguous block on one short full side. There is no backtracking, since actual interval pairs are free and distinct; an interval has at most two adjacent intervals along its full side and successive joins use its different endpoints. The length of a compressed crossing block is the sum of the original interval lengths, equal on the two caps, positive, and at most 1.

This construction uses only the finite exterior pairs and their endpoints. We do not claim that the merged block has one original congruence word, or that it gives a new choice of interior return band. Only its two lengths and the order on the full sides are used.

Partition each long side at its exceptional flats. On each resulting open segment, either all occurrences cross or none cross: a change of crossing status at a regular flat is impossible. The crossing segments are precisely the compressed blocks. Each block has two endpoints at genuine tips or exceptional flats, and never contains two long tips, because its length is <=1<L. A fully crossed long side with r exceptional flats needs at least ceil(L) blocks, hence r>=ceil(L)-1.

Set Q=ceil(L)-1>=1 and let C_b count compressed crossing blocks. On a long side not fully crossed, the number of blocks is at most its number of exceptional flats. A fully crossed side contributes at most one more, and the number of such sides is at most floor(E_L/Q). Thus

    C_b <= E_L+floor(E_L/Q).                         (CB)

In particular E_L=0 forces no cross at all. This is stronger than merely bounding individual intervals by the number of flats: arbitrarily many two-flat tip-free components cannot supply a transition between crossing and noncrossing on a long side.

Every mixed disk class requires at least two cross endpoint flags. These flags occur at its physical vertices, none of which is removed by the compression. Each block supplies exactly two end flags; if a block has two ends in one class, both still count there. Therefore the number of mixed disks is <=C_b. Moreover a disk with exactly one long-cap vertex, that vertex a long tip, requires two distinct blocks incident there by SCV. Such blocks are distinct for different long tips, since a block cannot touch two long tips. This stronger form will be used below.

The total number of exceptional flats, on both caps, is <=2f: flats in tip groups contribute their full number to f, and a tip-free component with w>=4 contributes w-2 to f, with w<=2(w-2). If f=0 all flats are regular. If f=1, only one flat is exceptional and it lies in a tip group. If f=2, either two flats lie in tip groups or one tip-free component has w=4 and there are no tip-group flats. These statements use w even and >=2 in tip-free components.

### 1.2 General lower bound from cross capacity

For a pure-cap disk, the angle congruence forces its nonzero tip count on the p-gon to be a multiple of p/gcd(p,2). Thus the total number of pure-cap disks is at most E=gcd(m,2)+gcd(n,2). Tip-free disks do not exist. Since other complements have chi<=0,

    sum chi <= E+C_b <= E+lambda W,
    lambda=1+1/Q,

by CB and E_L<=W. At the same time sum chi<=G=max(gcd(m,n),E) by R1 angle arithmetic. Put A=m+n and K0=k-1. Then

    4K0 >= A-2E-(2lambda-1)W,
    W <= 4K0-A+2G.

Combining, using 2lambda-1>0, gives

    4K0 >= A-2G+(G-E)/lambda.

This proves

    d(m,n) >= 1+ceil((m+n-2G+(G-E)/lambda)/4).       (CG)

No connected-exterior or orientation hypothesis is imposed. For identical polygons the question is trivial and L is not defined here. Because lambda<=2 and G>=E, one may use the simpler integer-only bound

    d(m,n) >= 1+ceil((2(m+n)-3G-E)/8).              (CG0)

For m>=4,n=2m, L^2=2(1+sec(pi/m)) is strictly between 4 and9, so Q=2, lambda=3/2, G=m. Hence

    d(m,2m) >= 1+ceil((5m-2E)/12),
    E=3 for odd m, 4 for even m.

For m=12,20,100 the lower bounds are 6,9,42 respectively (R2 GEN+ gives 5,7,27). As m grows through even integers, this replaces the slope m/4 by 5m/12. It is an improvement for infinitely many pairs, not only triangle and square sequences. This derivation also supplies a useful refinement at any trial k: the necessary inequality sum chi<=E+E_L+floor(E_L/Q), with E_L<=2f, can be evaluated before discarding the actual number of tip-free components.

## 2. Triangle–hexagon: new exclusions

Normalize regular hexagon side to 1, triangle side L=sqrt(6)>2. Assume k=3, so R=4. By R1 each owner contains exactly one unsplit triangle tip, no owner contains two, and there is at least one open-side physical root on each triangle side. Put W_T,W_H for the refined flat counts in the two caps; W_T>=3. ANGLE says t+v is divisible by 3, and at most three tip groups exist. EULER gives W=3 or5, sum chi=(1+W)/2.

### 2.1 No-cross impossible

If W=3, all three flats are triangle physical open roots. A pure triangle disk would have all three triangle tips, w odd, p=(w-1)/2<w; but every flat in that disk is an original triangle root, requiring p>=w. Thus no pure triangle disk exists. If no crosses, all disks are pure-cap, and sumchi=2 requires at least two disks. They must be pure hexagon disks (at least three hexagon tips each). Each needs p>=1 by RES and contains no triangle root. Total p=4 would then leave at most two units for at least three triangle roots, contradiction.

If W=5, sumchi=3 forces all three tip groups disks, with exactly three tips per group; any further component is tip-free of chi=0. With no cross, all three disks pure-cap, so two pure hexagon disks each cost at least one p outside the triangle roots. Again impossible. Therefore N connected in every surviving triangle–hexagon model.

### 2.2 Exclude W=3 by the owner's 60-degree wedge

There are exactly two intervals on each triangle side and all six hexagon sides are whole. Every cross has length 1. No triangle side can have both its intervals crossed because L>2. The number C of crosses is even (six triangle intervals, all other occurrences paired within that cap), hence C=2 by §2.1. The two crossed sides have residual intervals of length L-1. The third triangle side has two unused intervals summing to L. The four unused occurrences pair within the triangle. If the two residuals of length L-1 pair to the two on the third side, their lengths imply 2(L-1)=L, impossible. Hence the two residuals pair together and the third side self-pairs into equal halves. Every triangle tip ray, up to its unique true open root, now has length among 1, L-1, L/2. All three numbers are <sqrt(3) (for L-1 this follows from sqrt(6)<1+sqrt(3)).

The following direct convexity argument uses physical ownership, not formal endpoints.

Each piece is contained in the closed 60-degree wedge at its unique triangle tip. In the hexagon placement its apex is a point of the hexagon, and the wedge still contains the entire piece. If that piece contains two opposite hexagon tips U,V, its apex must be one of U,V: otherwise, in the unit circumdisk, (U-P) dot (V-P)=|P|^2-1<=0, so the subtended angle is at least 90 degrees.

If a piece contains four hexagon tips, it contains an opposite pair. With apex one of those tips, the five directions from that apex to the other hexagon tips are spaced in 30-degree steps. Any three distinct such directions lying in a 60-degree wedge have extremal separation exactly 60 degrees and hence are the wedge's boundary rays. At least one extremal tip is nonadjacent to the apex (the two adjacent-tip directions are 120 degrees apart). Its distance is >=sqrt(3). In the triangle placement this point would lie on the owner's triangle-side ray at that distance. But the owner's only closed part of that full side from its tip ends at the sole open root, at a strictly smaller distance. Beyond that root the exterior is owned by the other tip owner; there is no other physical mark where a third owner could appear. Contradiction.

Thus an owner can contain at most three hexagon tips. Owning two distinct full hexagon sides requires them to be adjacent, otherwise there are four tips. Suppose it owns two adjacent sides with three consecutive tips A,B,C. The angle subtended by the chord AC of length sqrt(3) is at least 60 degrees from any point of the unit circumdisk other than A,C, with equality only on the major circumcircle arc. This is the inscribed-angle theorem and its strict interior version (the 60-degree locus is that arc; the disk interior is on its larger-angle side, and on the chord the angle is 180 degrees). The only points of the hexagon on the circumcircle are its vertices. If the apex is B, the angle is 120 degrees. If the apex is another vertex outside A,B,C, the angle is 60 degrees, both endpoint directions are boundary rays of the wedge, and one of the two distances is >=sqrt(3) (check the three possible remaining vertices by chord separations 1,2,3). This was just excluded. Therefore the apex must be A or C.

In that last case the adjacent whole hexagon side from the apex to B is on a boundary ray of the owner's wedge, since this side is an extreme ray of the hexagon's own 120-degree wedge and the owner's 60-degree sector lies inside it locally. The owner contains the entire segment to B, but cannot contain any further point along its ray because the extension beyond B leaves the convex hexagon. Hence in the triangle placement the corresponding triangle tip ray has length exactly 1. Its entire original interval maps directly to that whole hexagon side, and so is a crossing pair.

Each of the six full hexagon sides is owned by one physical piece (no open root or refined flat on a side). Three owners, each owning at most two full sides, must each own exactly two. Each supplies one distinct cross from its own tip ray, giving C>=3, contrary to C=2. This excludes W=3, independently of the determinant signs.

### 2.3 W=5, exclude beta_tot=2 and one further crossing count

Now all three tip groups are disks, t+v=3 for each; all tip-free complements have chi=0. Thus beta_tot=h. R2's bound gives h<=2.

If h=2, f=W-2h=1. There is one exceptional flat in a tip disk, and the other four flats are in two-flat tip-free complements. CB (Q=2) gives C_b<=1. At most one of the three disks is mixed-cap. At most one is pure hexagon: two would require at least two units of triangle resource outside the three triangle roots, impossible. Therefore one is a pure triangle disk, containing all three triangle tips. Its w is odd, so the sole exceptional flat lies in this disk, on the triangle cap. No cross can have an endpoint there, since the disk is pure-cap. Any compressed crossing block would consequently have two triangle tips as endpoints and cover a complete triangle side, length L>1. Impossible. This contradicts the already proved existence of a cross. Hence beta_tot!=2.

All disks were excluded by R2 DFA_min (sqrt(6) not in Q(sqrt(3))). Thus h=1, beta_tot=1, and the unique nondisk is a tip-free annulus or Mobius band with w=2 or4. The other three components are disks with three tips each. In particular no negative-Euler complement or disconnected exterior survives. We do not silently infer w=2: w=4 remains possible at the ledger level.

For completeness, if W_T=4,W_H=1 then C is odd. C=1 is impossible. Otherwise at most one disk would be mixed, so as above a pure triangle disk must exist. Its w is odd and p=(w-1)/2. It has at most one non-root flat, because globally W_T-B_T<=1, and w-p<=W_T-B_T for this pure triangle disk. Thus (w+1)/2<=1, w=1,p=0, and its sole flat is an added cut. It must be on the unique triangle side with three intervals, since the other two sides each need a true root. No cross touches a triangle tip (all belong to this pure disk). The only possible cross interval is the inner interval of the three-interval side; one of its endpoints is the disk's added cut. This contradicts pure-cap status. Therefore C>=3 in this profile.

If the unique nondisk is an annulus with just two flats, each of its two boundary circuits contains one flat. Such a singleton flat is a reversed self-pair of adjacent intervals on the same side, with half-turn linear holonomy. It cannot be incident to a cross. This gives two exceptional half-turn classes, but there is no need to assume all other returns preserve.

Remaining possibilities: W=5, W_T in {3,4,5}, one tip-free annulus or Mobius with two or four flats and three tip disks, N connected. C is even for W_T=3,5 (positive, and C<=2 for W_T=3); C odd >=3 for W_T=4. These are necessary profiles, not verified realizable diagrams. The remaining one-nondisk group/metric contradictions, including reflection returns, are not solved in this round.

## 3. Square–(4j+2) equality: close the connected rank-two regime

This covers the second residual hexagon problem and an infinite family. Assume n=4j+2, j>=1, square versus regular n-gon at k=j+2, the R1/R2 lower bound for this residue. Normalize short n-side to 1; square side L>1. Put p for n-gon resource and q for square resource, R=2j+2. ANGLE gives

    t=(2j+1)i, v=2s, sum i=sum s=2,
    delta=i-s,
    p=j i+(3s+w)/2-chi,
    q=(j+1)i+(s+w)/2-chi,
    w=s mod2,
    sumchi=1+W/2, W even <=6.

Here i,s are nonnegative integers, not the number of split tips. There are at most four tip groups. Equation BETA gives

    beta_tot=g0-1-f/2 <=2,

since g0=4 forces four pure half-tip groups, including two square half groups with odd w, so f>=2. This proof does not require k=3; W=0 is initially allowed for larger j.

Assume beta_tot=2. Then either (g0,f)=(3,0) or (4,2).

### 3.1 Case (3,0)

All tip groups have w=0. The square tips must be in one group because s is even there; to have three groups requires a pure group of all four square tips, and two pure n-gon half-tip groups. All tip-free components have w=2, so CB gives no cross.

The two pure n-gon groups each consume q>=j, by the displayed formula and chi<=1. They have no square vertices and no square roots. The total remaining q<=2 must support J_S>=2 square physical boundary roots (R1 SQARC). Equality is necessary: the two n-gon groups are disks, there are exactly two square roots, each simple, and every remaining q unit is used at a square root. SQARC makes these roots open, opposite, with no square tip split. The pure square tip group has no flat and therefore no square root; its q=0, so it is a disk.

All nondisks are tip-free, each has w=2 and q=1-chi>=1. At least one must meet both caps for X connected, since N is disconnected and all other components pure. There are exactly two q units to spend. If only one tip-free component, both square roots are its two flats, so it cannot meet the n-cap, impossible. If two, each has q=1, chi=0 and at least one square flat. At least one is mixed; no-cross requires the number of refined square intervals (4+W_S) even. Since the only square flats occur in these components, their counts must be (1,1), not (1,2); (2,2) would not connect. Thus both are mixed annuli (each has vertices on both caps, hence at least two boundary circuits). There are no other components. W=4, W_S=W_n=2.

### 3.2 Case (4,2)

There are four pure half-tip groups: two with n/2 n-tips, two with two square tips. Parity and f=2 force one flat in each square tip group, no flat in either n-tip group, and every tip-free component has w=2.

Any exceptional long flat lies in a square-tip group with exactly one flat. If that flat is on the square cap, the whole group has no n-cap vertex, so a cross cannot touch it. Consequently a compressed crossing block would have to start and end at square tips, impossible since L>1. Again no cross.

As in §3.1 the two n-tip groups are disks, each q=j, and the remaining two q units are exactly the two simple square open roots on opposite sides. The flat of either square-tip group must be on square: if q>0, it must supply a square root; if q=0, q=1-chi implies disk, and a flat on the n-cap would make a mixed disk despite no cross. Thus both square-tip groups have their single flat on square.

Connectivity requires a mixed tip-free component. Each such component has two flats and contains one square flat. If there is only one tip-free component, W_S=2+1=3 odd, impossible without crosses. If there are two, their q>=1 exhausts the remaining budget, so both square-tip groups are disks and both tip-free groups have chi=0. Each has a square root. No-cross parity of W_S requires both mixed, since (1,2) flat distribution is odd and (2,2) cannot connect. Both are annuli. W=6, W_S=4, W_n=2. Zero tip-free components cannot connect X. This proves the stated restriction.

### 3.3 Geometry of both surviving profiles

In either profile, each annulus contains exactly one square flat and one n-flat, and each is a separate singleton endpoint circuit on its own cap (no cross). The two singleton flats on a cap are on distinct full sides: each pairs its two adjacent intervals in reverse order; two adjacent singleton flats would require the shared interval to be in two pairs. In W=4, each split full side is self-paired into equal halves. In W=6, the square has two additional flats in its pure tip disks; they are added cuts (all q outside n-tip disks is consumed by the roots in the annuli).

The n-cap N neighborhood has 2j+2 bands and four boundary circuits (two tip disks and two annulus boundaries). Its chi=1-(2j+2)=-2j-1 is odd, incompatible with orientability and four boundary components. The square-cap neighborhood has either three bands and three boundary circuits (W=4), or four bands and four boundary circuits (W=6). In both cases its chi parity differs from that of an orientable surface with that boundary count. Thus both cap neighborhoods are nonorientable, and each contains a reversing return loop. No uniform-sign original dissection can occur in this beta_tot=2 regime.

For j=1, n=6, both n-tip disks have p=j-1=0. Thus all hexagon roots must be at its two annulus flats (there are no other n-flats); J_H>=2 makes both simple open roots, no hexagon tip split. The two remaining p units on that cap are interior branch resources, and similarly q=2 outside its square roots is interior square resource. This is a common very small physical geometry for the two W profiles.

This completes the rank-two reduction for all j>=1. It does not exclude the two mixed-annulus no-cross diagrams. The remaining beta_tot=1 regime is also not fully excluded; beta_tot=0 is already excluded by R2 DFA_min, since gcd(4,4j+2)=2. For j=1 the original square–hexagon 3-piece problem therefore remains open in this research. No stronger unconditional bound for the entire n=2 mod4 square series is announced.

## 4. Exact height defects for free rank two

This section is a general affine algebra statement with explicit conditions. It is useful whenever the exterior/complement ledger supplies beta_tot<=2, but does not assume a free generator has a prescribed angle without a word proof.

Use the height lift of an orthogonal affine isometry g=(A,t):

    ghat(p,z)=(A p+t, det(A) z+[t,A p]+c_g).

Here [x,y]=det(x,y). In the lift group multiplication the central parameter is

    c_(gh)=c_g+det(A_g)c_h+[t_g,A_g t_h].             (Hprod)

At a fixed point of an orientation-preserving boundary word the height displacement D_g is independent of the chosen fixed point. Conjugation multiplies it by the conjugator's determinant and inverse negates it. In a based complement presentation choose the boundary signs using the orientation local system; the signed boundary sum below is the HD contribution, up to the common choice of orientation of its base chart. This is the same sign convention as R2 DFA_ext. Lifts of words in the owner graph respect all word relations because that graph group is free and a lift of each generator is fixed, with the inverse lift on its inverse.

For chi>=0 the contribution vanishes by R2. A connected surface with boundary and free rank two has chi=-1. There are exactly four types (orientable g=0,b=3 or g=1,b=1; nonorientable genus 1,b=2 or genus2,b=1). We compute each. In the following all boundary affine isometries have fixed points, as supplied by the actual or formal endpoint equations. We do not assume their cores have fixed points.

### 4.1 Pair of pants: semidefinite center-distance defect

Choose based oriented boundary words g1,g2,g3 with g1g2g3=1. All three are orientation-preserving. If one linear part is identity, its fixed point forces that affine map to be identity. The other two are inverses as affine maps; their signed displacements sum to zero, including possible central constants of the identity map because the lift product is identity.

Otherwise write their rotations A_i with angles theta_i, sum theta_i=0 mod2pi. Translate the base coordinates so that g1 fixes 0 and g2 fixes x. Then t1=0, t2=(I-A2)x. If y is the center of g3 (equivalently of g1g2), then

    (I-A1 A2)y=A1(I-A2)x,
    |y|^2= (1-cos theta2)/(1-cos(theta1+theta2)) |x|^2.

All denominators nonzero by assumption. The translation summands in the product g1g2g3 are two opposite vectors and one zero. Hprod hence gives c1+c2+c3=0. At a center z_i the height term is [z_i,A_i z_i], namely sin(theta_i)|z_i|^2. Therefore

    D_1+D_2+D_3 = mu |x|^2,
    mu=sin(theta2)-sin(theta1+theta2)
                   (1-cos theta2)/(1-cos(theta1+theta2))
      =2 sin(theta1/2) sin(theta2/2)/sin((theta1+theta2)/2).   (PANTS)

It is nonzero as a coefficient when all three rotations are nonidentity; its sign depends only on the fixed linear holonomies and the base orientation. This proves semidefiniteness of the total height defect as a function of arbitrary formal translations satisfying the boundary equations, not only when the three centers coincide. Center differences are linear in the translations because the matrices I-A_i are invertible.

### 4.2 One-holed torus: only a translation parallelogram survives

The boundary word is the inverse of a commutator of two orientation-preserving core words a,b. Their linear rotations commute. The affine commutator has identity linear part, and a fixed point by the boundary equation; it is identity. Thus the two affine maps commute. If either is a nonidentity rotation, the other fixes its unique center; the common fixed point makes the height commutator zero (or evaluate both lifts on that fiber). If both linear parts are identity, their translations u,v may be independent, and Hprod gives central commutator

    D_[a,b] = 2[u,v].                               (TORUS)

Up to the boundary sign this is the complete defect. It vanishes if u,v are linearly dependent; it need not vanish in general. In particular no general common-fixed-point claim is made for translation pairs.

### 4.3 One-holed Klein bottle: parallel glide axes

The boundary is the inverse of a^2 b^2 for two reversing core words. Their affine squares are translations; the boundary fixed point forces their sum zero. If the two reflection axes are nonparallel, both translations are zero, and both affine maps are reflections with height square identity. If axes are parallel choose orthonormal coordinates with them horizontal. The two maps can be written

    a(x,y)=(x+u,-y+b0),
    b(x,y)=(x-u,-y+d0),

where the horizontal glides cancel. Their squared translations are (2u,0),(-2u,0). Hprod gives central parameters of the squares -2u b0,+2u d0, respectively. The cross determinant of the opposite translations is zero. Thus

    D_(a^2 b^2)=2u(d0-b0).                           (KLEIN)

It is zero when there are no glides or the axes agree, but can be nonzero. These formulas include a single zero glide (then both zero). They are exact also for formal translations with the fixed linear matrices. No nonparallel glide cancellation is possible.

### 4.4 Projective plane minus two disks: one glide and two rotations

Use presentation a^2 b c=1 with a reversing and b,c the orientation-preserving boundary words. Their linear rotations are inverse. If one rotation is identity then both are identity, and both affine boundary maps are identity by fixed points; a^2 is identity with zero lifted square, and the boundary sum vanishes.

Otherwise choose coordinates centered at b's fixed point and with horizontal axis parallel to a's reflection direction. Write

    a(x,y)=(x+u,-y+b0), b(p)=A p,
    c(p)=A^(-1)(p-y0)+y0,

where y0 is c's center and A has nonzero angle theta mod2pi. The product bc has translation (A-I)y0. Hence (A-I)y0=-(2u,0), and |y0|^2=u^2/sin^2(theta/2). Hprod applied to a^2bc gives c_b+c_c=2u b0. The boundary height sum is

    D_b+D_c=2u b0 - sin(theta)|y0|^2
            =2u(b0-u cot(theta/2)).                 (PROJ2)

This exhibits the remaining indefinite glide/offset term. It need not be zero. If the actual core has zero glide, this can be imposed as the linear formal translation constraint a^2=identity, which gives zero contribution. For the general nonzero-glide case no vanishing or semidefiniteness claim is made.

### 4.5 New DFA consequences

Assume connected/cross-aligned caps, actual fixed linear coefficients and directions in a real field K, and side scale b notin K. All endpoint and fixed-tip equations are linear in translations, signed side intervals and the two scales over K; optional common-fixed-point conditions are linear as in R2. The homogeneous two-scale attainable subspace is defined over K. The actual scales (1,b) force that projection to have dimension two, by K-linear separation (equivalently choose formal solutions with scales (1,0) and (0,1)). In either solution the cap area difference is the signed difference of two whole reference polygon areas, because each full side is collinear, whether its individual intervals are positive or not.

The following exclusions are proved:
- If every complement has chi>=0 except one pair of pants, apply PANTS. The whole directed cap-area difference is a fixed-sign semidefinite form on the formal solution space (or zero when a boundary linear part is identity). But the two separated scale assignments have strictly opposite signs of area difference, contradiction. No common-fixed-point assumption is needed for the pants.
- The same proof permits any number of pants when their coefficients including HD basing signs all have the same weak sign, other contributions zero. We do not assert that signs agree in arbitrary diagrams.
- If the sole chi=-1 complement is a one-holed torus and either core has a nonidentity rotation, its height contribution is automatically zero by §4.2; no added common-fixed-point condition is required.
- If the sole chi=-1 complement is a one-holed Klein bottle with nonparallel linear reflection axes, its contribution is automatically zero. If parallel, the remaining term KLEIN must be handled or constrained by additional actual translation information.
- For PROJ2, the actual zero-glide alternative permits a linear constraint preserving it and the old DFA conclusion. The two remaining indefinite formulas TORUS with independent translations and PROJ2/KLEIN with glide do not imply a general field separation obstruction by themselves.

These are conditional field-separation theorems. They distinguish the problem of knowing the field of the actual linear matrices from the problem of vanishing or sign of the height defect. They do not exclude all rank-two complement dissection models without such a coefficient field. Under beta_tot<=2, any chi=-1 complement is unique; the classification above is exhaustive for that topology. The R2 GENRANK bound on missing matrix generators is retained.

## 5. Two further disconnected-return field criteria

The field issue when N is disconnected is real: the relative direction and unknown subdivision ratios cannot both be inserted into a supposedly linear system without justification. Here are two useful extensions with precise hypotheses.

### 5.1 Reflection pins the unaligned direction in a totally real extension

Suppose actual owner linear matrices in a fixed reference frame belong to a totally real algebraic field K containing the two regular polygons' reference direction coefficients. Suppose the first polygon directions are in K and the other cap has an arbitrary real orientation (choose its reference orientation to agree with its actual handedness). Assume the other cap has at least one reflecting return. No cross is necessary.

A reflection is z -> eta conjugate(z), |eta|=1 in complex notation. The unaligned cap's reference reflection coefficient eta_0, determined by its two known reference directions and the endpoint bit, belongs to K(i) and has modulus one. Its actual coefficient eta belongs to K(i) by the owner word hypothesis. If the unknown orientation is rotation alpha, |alpha|=1, then eta=alpha^2 eta_0. Thus alpha^2=c+i s with c,s in K, c^2+s^2=1.

Adjoin real cos(theta),sin(theta) of alpha=e^(i theta) to K. This is a totally real algebraic extension: at every real embedding of K, c,s remain real and satisfy the unit-circle identity, so (1+c)/2 and (1-c)/2 are nonnegative. The half-angle square roots are real at every extension of the embedding; if cos(theta) is nonzero, sin(theta)=s/(2 cos(theta)), and the zero case is immediate. Therefore both aligned directions now lie in a totally real field, without any restriction on the subdivision fractions. If b^2 has a negative real conjugate, it is outside this extension as a square. Apply DFA_ext (or the zero/sign-defect alternatives in §4) when the stated complement conditions hold. This is a no-cross field criterion that does not linearize unknown directions and subdivision fractions simultaneously.

It requires the actual original linear coefficients in a common totally real field with one cap's directions. Merely knowing rational-angle matrices in their two separate frames does not suffice.

### 5.2 Unaligned preserving cap with a one-scale skew radical

Another variant applies if all returns of the unaligned cap preserve. Assume the same common matrix field K as above (not necessarily totally real for the algebraic construction; for the negative-conjugate conclusion take K totally real algebraic). The first cap directions lie in K. Use its usual real side variables and scale X. Let M_2 be the unsigned incidence of the second cap's side graph (all pairs stay within that cap), b_2 its real reference side-demand vector. Let

    V_2=M_2^(-1)(span_Q b_2).

For regular reference unit sides b_2 is rational. Assume Omega_2|V_2=0, i.e. the ordered skew form vanishes on the entire one-scale side space. This can be checked via R2 SKR and its basepoint formula with just one scale; in particular it holds for independent side columns, but it also allows kernel freedom with arbitrary actual irrational subdivision fractions.

Use complex variables z_e for second-cap step coefficients relative to its fixed reference tangents (two real coordinates in K). A preserving same-cap return commutes with the unknown actual cap rotation, so its actual matrix sends the reference tangent to the negative partner tangent as well. Thus the paired coefficients are equal complex numbers. Impose M_2 z=Y b_2 with a complex scale Y, and impose both endpoint equations of every actual return word with the common fixed linear matrices. This is a real-linear system over K, including vertex origins; the actual z is the unknown rotation times the actual real interval lengths and is a solution.

For all formal solutions the chord polygon on cap two is scaled/rotated by Y, and its within-side determinants vanish because Omega_2|V_2=0 after scalar extension to K(i). The first cap has collinear real steps. If HD has zero total complement displacement for every formal solution (e.g. all chi>=0 or the common-fixed-point conditions included as in R2), then

    A_1 X^2 - A_2 |Y|^2=0

on the attainable real scale space in three coordinates (X,Re Y,Im Y). Its signature is (1,2), so a totally isotropic subspace has dimension at most one: projection onto X is injective. The attainable line is defined over K and the actual X=1 fixes its point. Hence Re Y, Im Y belong to K, and the square of the actual scale is a sum of two squares in K. A negative real conjugate excludes this in a totally real field.

This extends R2's field-rational-subdivision version by replacing fixed fractions with an exact ordered-skew-radical hypothesis. We do not assume that hypothesis for arbitrary no-cross diagrams; when it fails the within-side terms may obstruct the argument. No general unaligned field separation is claimed.

## 6. Reflected real side-kernel theorem

We now develop a real analogue of SKR/HKR, not the complexification of an antilinear return. This is finite algebra on the actual ordered side-pair data.

Use directed cap orders (first positive, second negative) and a pair linear map A with determinant delta in {+1,-1}. At its first occurrence let d be the actual directed unit tangent. The partner tangent is d'=-delta A d, and the endpoint bit is reversed for delta=+1, same order for delta=-1. Write J for the quarter turn. Then A J=delta J A. A step with coefficients x,y means d x+Jd y, and the compatible partner has coefficients x,delta y. Assign to each first occurrence sigma=1 and to its partner sigma=delta. This includes two occurrences on the same side.

Let e be pair count and n_s number of full sides. Define M unsigned incidence (one per occurrence), S signed occurrence incidence (sigma at each occurrence, summed if loop). Let

    N_x=ker_Q M, N_y=ker_Q S,
    d_b=dim ker M^T (number of bipartite side components),
    d_S=dim ker S^T.

Let b_1,b_2 be the rational reference side demands, supported on their respective caps, linearly independent. Assume the positive actual lengths have irrational ratio of the two scales, so rational separation supplies M u=b_1, M v=b_2. Set

    U=M^(-1)(span_Q{b_1,b_2}).
    M x=X b_1+Y b_2 for x in U.

For x in U and y in N_y, give each occurrence the vector d x_e+Jd sigma_occ y_e. It obeys the actual pair linear relations; on each side the imaginary coefficient sum is zero, so its full side chord is the reference chord with scale X or Y. In particular both caps close. Thus this is a subspace of the actual exterior real compatible vector space Z from R1/R2, and its area quadratic form factors through H_R by AQ.

Let A_0,B_0>0 be the reference directed double-area magnitudes. Expanding the ordered determinant sum on each full side (subtract the chord contribution) gives

    Q(x,y)=A_0 X^2-B_0 Y^2+T(x,y),
    T(x,y)=sum_s sum_(i<j)
      (x_(e_i) sigma_j y_(e_j) - sigma_i y_(e_i) x_(e_j)). (REAL)

Here T is a rational bilinear pairing. It is not assumed skew on a single common kernel when signs differ. This formula uses the actual tangent relation; the determinant of two vectors in a tangent frame is the ordinary coefficient determinant. No field assumption on the actual direction rotations is needed for the real rank bound.

### 6.1 RSKR: exact kernel mixed-pairing rank

Close the ordered occurrence list on each full side into an artificial circle by identifying its first and last endpoints. Glue paired endpoints with the ACTUAL bits (reverse for preserving returns, same for reflecting). At a paired-flag switch transport a scalar potential by -delta: minus for preserving, plus for reflecting. Each artificial endpoint cycle is a finite flag circuit; let c_+ count those on which the product of transport signs is +1. Such cycles have one rational potential parameter, the others zero. The artificial circles are auxiliary for the side sum, not additional physical pieces.

Claim: with rho=rank_Q T|_(N_x x N_y),

    rho = e-n_s+d_b-c_++d_S.                         (RSKR)

Proof. For k in N_x, along each side define prefixes a_i=sum_(j<i) k_(e_j), a_(i+1)=a_i+k_(e_i); last returns to zero. The coefficient of y_(e_i) in T from this occurrence is sigma_i(a_i+a_(i+1)). Thus k is in the left radical on N_y iff the vector of pair coefficients lies in im S^T. Equivalently there exist side constants lambda_s such that, setting p_i=a_i-lambda_s/2, the two paired occurrences i,j satisfy

    (p_i+p_(i+1))+delta(p_j+p_(j+1))=0.

Their directed differences are both k_e. For delta=+1 these two equations are exactly p_i=-p_(j+1), p_(i+1)=-p_j. For delta=-1 they are p_i=p_j, p_(i+1)=p_(j+1). These are precisely the artificial endpoint potentials with transport -delta and the actual bits. Conversely such potentials give a common real difference on both occurrences, close on each artificial side, and satisfy the coefficient equation. Hence the left radical is exactly their difference image.

There are c_+ independent potential parameters, and the difference-map kernel consists of constants per side with p_s=-delta p_t at every pair (including loops). These are exactly ker S^T and have dimension d_S. Left radical dimension=c_+-d_S; dim N_x=e-n_s+d_b. Subtract to prove RSKR.

There is also a dual version from imaginary prefixes: transport is -1 at every artificial flag switch, using the same actual endpoint bits, and the difference-map kernel is ker M^T. Its right radical dimension is c_even-d_b, where c_even counts even artificial endpoint cycles. Indeed the imaginary differences on paired occurrences differ by delta; subtracting the side multipliers for im M^T from their prefixes yields the negative transport equations, reversed or same according to delta. Thus rho=e-n_s+d_S-c_even+d_b as well. In particular c_+=c_even, either by equating the two ranks or by the orientation character around an artificial vertex link. The two proofs explicitly keep the sign and bit distinctions. In the all-preserving case S=M and rho=rank Omega|N_x, recovering R2 SKR.

### 6.2 RHKR: exact two-real-scale rank and defect budget

Let rho'=rank T|_(U x N_y) and t=rho'-rho, so t in {0,1,2}. This is an actual mixed scale-pairing rank; it is computable rationally without adding complex scale variables. Equivalently restrict the two scale lifts u,v to the right radical of T|_(N_x x N_y); their pairing rank there is t, by passing to the quotient of N_y^* by the image of N_x.

Let U0 be the left radical of T|_(U x N_y). Its projection onto (X,Y) has dimension 2-t: indeed dim U0=dim U-rho-t, and dim(U0 intersect N_x)=dim N_x-rho. This scale subspace is rational. Choose complements to the radicals so the mixed pairing has an invertible rho'-by-rho' matrix. The corresponding symmetric quadratic block is of the form

    [[A,C],[C^T,0]], C invertible.

Its inverse has zero upper-left block, so eliminating cross terms with U0 preserves the restriction of the scale quadratic form to U0. It has signature (rho',rho') by congruence. The remaining rank is exactly the rank of A_0 X^2-B_0 Y^2 on the projected scale subspace. If A_0/B_0 is not a rational square, every rational one-dimensional scale direction is nonisotropic. Hence that remaining rank is 2-t, and

    rank_R Q|_(U x N_y)=2rho+t+2.                    (RANK-R)

If the nonsquare assumption fails, use the preceding exact rank with the actual restriction instead; only a rational isotropic line can lower it. The inertia is also explicit: add rho' positive and rho' negative directions and then the inertia of the restricted scale form. For t=0 this adds one of each; for t=1 the sign of the nonzero rational scale line; for t=2 no further direction.

Let D_def=L_neg+z_nd be R2's negative-Euler plus trivial-nondisk-boundary defect and d0 the real dimension of globally parallel sections of the actual exterior orthogonal system. R2 DEF-R gives

    dim_R H_R=4k-8-2D_def+2d0.

Together with RANK-R this proves the reflected lower-bound obstruction

    rho+ceil(t/2)+D_def <= 2k-5+d0.                 (RHKR)

Equivalently k>=ceil((rho+ceil(t/2)+D_def+5-d0)/2). We use the inequality form to avoid rounding ambiguity. This is valid with reflecting returns, including disconnected N and the parallel-section correction. It gives a necessary condition for actual dissections, not just artificial cycles. If all returns preserve, R2 complex HKR may be strictly stronger, since REAL uses only real scales and zero imaginary side sums, not every compatible complex scale assignment. We do not equate those two bounds.

### 6.3 Signed GAP, parallel-pair order, reflecting same-side exclusion

If rho=t=0, T(U,N_y)=0. Consider a signed circuit kernel vector y with opposite imaginary occurrence coefficients at its two chosen positions on each visited side. A circuit can be assigned such coefficients exactly when its signed propagation closes (a simple circuit uses alternating coefficients with the extra factor delta across an edge, so product of -delta around it must be +1). For one side the contribution to T(x,y), up to the sign of its first chosen imaginary coefficient, is

    x_e+x_f+2 sum_(strictly between chosen occurrences) x_occ.

This follows from the same prefix identity, now applied to the two opposite nonzero imaginary coefficients; outside occurrences cancel. Therefore the signed sum of these positive gap quantities vanishes for the actual positive lengths and for all x in U.

For two parallel pairs between distinct sides with the same delta, take imaginary coefficients +1,-1 on the first side and delta,-delta on the second. Positivity and vanishing imply equal intervening total lengths, with opposite orders for delta=+1 and same orders for delta=-1. In particular adjacency is preserved. Pairs with different delta are not silently assumed to give this two-edge kernel.

For a reflecting same-side pair, its signed-incidence column is zero, so y supported on that pair is in N_y. Its two occurrences have opposite imaginary coefficients on a single side. The gap contribution for actual lengths has nonzero magnitude 2 times its length plus twice the intervening length, strictly positive. Thus such a pair is IMPOSSIBLE when T(U,N_y)=0. This excludes an entire local pattern even with reflecting returns; ordinary unsigned KR would not detect that signed loop vector.

For example at k=3 with d0=0 and D_def=1, RHKR forces rho=t=0, so these signed order obstructions apply throughout that model. For k=4, d0=0,D_def=2 gives rho+ceil(t/2)<=1, while defect 3 forces full mixed-pairing vanishing. Defect larger than 3 is impossible already from the two real scales. These are complementary restrictions to R2's complex DEF-HKR (which can give full complex KR already at defect 2). They are not a claim that all reflecting four-piece diagrams with defect 2 have KR.

In the connected triangle/hexagon system a T–T return exists since the triangle perimeter 3 sqrt(6)>6 exceeds the hexagon perimeter. Its linear part cannot be identity: a preserving identity would require opposite directed triangle tangents, which never occur; a reflection is not identity. Therefore d0<=1 there. In a surviving one-Mobius model, D_def=1; if d0=0 the signed order/reflecting-loop restriction applies. In a one-annulus model with nonidentity boundary holonomy d0=0 automatically. The remaining small diagrams are not all excluded by these restrictions. In the connected square/hexagon rank-one regime the same RHKR tests apply with its actual d0 and defect. This states the genuine scope of the new algebra, rather than treating reflected returns as if the old complex NORM were available.

## 7. Square–regular 4j-gon at k=j+2: uniform bounded-exception theory

Assume j>=2, k=j+2, R=2j+2, normalize the n=4j-gon side to 1, square side L=sqrt(j cot(pi/(4j)))>1. Let t=j i, v=v' with i-v' even, sum i=sum v'=4. Put r=(i+v')/2 for a tip group. Direct solution of ANGLE/EULER yields

    sum r=4, r>=1,
    delta=i-r,
    p=((j-2)i+3r+w)/2-chi,
    q=(j i+r+w)/2-chi,
    w=j i+r mod2,
    W in {0,2,4,6,8},
    sumchi=W/2,
    e=2j+2+W/2,
    beta_tot=g0-f/2.                                (4J)

The n-cap side symbol p is a resource here, not number of sides. The e formula is half the total refined exterior interval count (4j+4+W). It is not uniformly bounded in j, but the exceptional flats are. These formulas use no restriction on reflections or connectedness.

### 7.1 Even j

Then w=r mod2. If o is the number of odd r's, f>=o, and by the integer partitions of 4, g0-o/2<=2. Hence beta_tot<=2 for EVERY even j at this equality. This is the general OCTB, not merely the octagon.

### 7.2 Odd j: beta_tot<=3, and <=2 at W>=6

Here w=i-r mod2. Initially beta_tot<=4. If beta_tot=4, g0=4,f=0; all groups have r=1 and w even, so all are mixed proportional types (i,v')=(1,1). CB gives no cross. Since all four tip groups meet both caps, all have chi<=0, and tip-free groups also do; sumchi=W/2 forces W=0 and every tip group annular (two caps require at least two boundary circuits). There are no other components. But the square neighborhood now has just two bands on a disk, hence at most three boundary circuits. Four mixed annuli would require at least four, contradiction. Therefore beta_tot<=3.

Suppose beta_tot=3 and W>=6. If g0=3,f=0, the r partition is (2,1,1). The small groups must be mixed (1,1) by w even, and the remaining group (2,2) is mixed too. CB gives no cross and sumchi<=0, contrary to W>=6.

Otherwise g0=4,f=2, all r=1. There are three types:

    M: (i,v')=(1,1), even w;
    U: (2,0), odd w;
    V: (0,2), odd w.

Counts of U and V agree. At most one of each can occur, since f=2. For odd j>=3, L>3 (at j=3 its square is 3(2+sqrt(3))>9, and unit-side area strictly increases), so Q=ceil L-1>=3.

If all four groups are M, f=2 either lies entirely in one tip group (w=2), or entirely in one tip-free group (w=4, others w=2). In the former, at most two exceptional long flats and C_b<=2. Since W>=6 implies at least three tip disks, at least two of these M disks have w=0; each has a unique square tip and requires two distinct compressed crosses, so C_b>=4. In the latter, at most four exceptional long flats and C_b<=5; all tip groups w=0, at least three disks require six blocks. Both contradictions.

If one U and one V occur, each has w=1 and both M groups have w=0; all tip-free groups w=2. At most two exceptional square flats, so C_b<=2. With four disks (W=8) both M need four blocks, impossible. With at least three disks (W=6), either both M are disks, same contradiction, or one M and U,V are disks. The M disk forces two blocks at its unique square tip, on two different full square sides. Neither block spans an entire long side, so their other ends must be at two distinct exceptional square flats. Thus the U and V flats are both square flats. But V then has no n-cap vertex at all, so its flat cannot be a crossing endpoint. Contradiction.

This proves beta_tot<=2 also for odd j when W=6 or8. At W=2,4 the possible beta_tot=3 has not been eliminated.

### 7.3 W=0 for all j

There is no cross. SQARC implies all four square tips split (B_S=0, hence J_S=s_S=4). In particular q>=v' on any complement. By the parity w=0, a pure square tip group must contain all four square tips (r=2), and any remaining pure n-group contains all n tips. This follows for even j from r even and for odd j from i-r even. If such a pure square group exists, q=1-chi>=4 requires chi<=-3, while the only other tip group has chi<=1; there is no tip-free group (TF). This contradicts sumchi=0. A pure n-group would consume all n tips and force the same pure square group. Thus every group is mixed in tips and meets both cap components of N.

All have chi<=0, sumchi=0 makes each an annulus. They each use at least one square boundary circuit, so g0<=3 (square disk+2 bands). Even j has at most two by §7.1. The square neighborhood is either one-holed (g0=1), has two boundary components and is nonorientable (g0=2), or is an orientable pair of pants (g0=3). The latter two facts follow from chi=-1, the parity formula for orientable surfaces, and the compact-surface classification. In the g0=1 case the prior R2 unaligned field obstruction when one cap return subgroup preserves is retained. No claim of complete W=0 elimination is made for the mixed-axis regimes, nor of uniform elimination for W>0.

### 7.4 Consequences for the octagon and dodecagon

For j=2 and j=3 the proposed equalities k=4 and5 respectively now have:
- W<=8, with exact formula (4J) and the block bound CB;
- beta_tot<=2 for octagon, <=3 for dodecagon, improving to <=2 for the latter at W>=6;
- all-disk exclusion by R2 DFA_min;
- low-rank height defects of §4 and signed rank budget RHKR where their respective hypotheses hold;
- no-cross W=0 structure from §7.3.

The coefficient-field test sqrt(2(1+sqrt(2))) not in the octagon's real cyclotomic direction field, and the dodecagon scale (3+sqrt(3))/sqrt(2) not in Q(sqrt(3)), are inherited from R1/R2. We do not automatically enlarge the minimal field without testing the scale again. In particular a negative conjugate test is not available for the dodecagon ratio merely because it was available for the octagon.

No proof eliminating all these equality diagrams, and no exact new construction, has been obtained. The upper/lower intervals remain [4,5] and [5,6]. The formula d(4,4j)>=j+3 is still a research goal, not a theorem.

## 8. Corrected bounds and sequence status

All upper values below are inherited construction catalogue upper bounds from fixed R1 §8.1, not newly verified constructions or newly confirmed OEIS minima. A dash means no upper value in that fixed table; we have not performed a fresh public sequence search in this round. A110000 and A110312 data are not proofs of exact optimality.

For the lower columns take the maximum of the R1/R2 displayed GEN, GEN+, TRI, TRI4, TRI+, SQUARE, SQ+, small-pair exclusions and this round's conservative integer CG0. This is a reproducible set of formula bounds, not claimed to optimize every DIAM/RES/cross-profile inequality. Integer ceiling arithmetic gives:

| n | triangle lower | triangle catalogue upper | square lower | square catalogue upper |
|---:|---:|---:|---:|---:|
| 5 | 4 | 6 | 4 | 6 |
| 6 | 3 | 5 | 3 | 5 |
| 7 | 4 | 8 | 4 | 7 |
| 8 | 4 | 7 | 4 | 5 |
| 9 | 4 | 8 | 5 | 9 |
| 10 | 4 | 7 | 4 | 7 |
| 11 | 5 | 11 | 5 | 10 |
| 12 | 4 | 8 | 5 | 6 |
| 13 | 6 | 12 | 6 | 11 |
| 14 | 5 | 11 | 5 | 9 |
| 15 | 6 | — | 6 | 11 |
| 16 | 6 | 12 | 6 | 10 |
| 17 | 7 | — | 7 | 12 |
| 18 | 6 | 12 | 6 | 10 |
| 19 | 7 | — | 7 | 13 |
| 20 | 7 | 13 | 7 | 11 |

**Correction to R2 §11:** both the prior and new triangle lower entries at n=19 were printed as 6. The correct value from R1 TRI is 1+ceil((19+2)/4)=7; R2 TRI+ also gives 2+ceil(19/4)=7. This is a correction of the table, not a newly strengthened bound at that index. Preserve R2 unchanged. The identical-polygon entries are d(3,3)=d(4,4)=1. The inherited Dudeney paper route and its upper witness give d(3,4)=d(4,3)=4; this round did not independently reprove that route. No other new exact minimum is asserted.

The main unconditional numerical improvement CG/CG0 applies to general pairs with G>E, especially m,2m and large common divisors. The specific two sequence formula columns do not improve beyond the corrected R2 values in the displayed range. The substantial progress for the two hexagon entries and octagon/dodecagon equality questions is structural, not a claimed new number.

## 9. Verification and residual tasks

We checked the integer resource profiles for (3,6),(6,4) by exploratory small integer partition generation and then derived the non-enumerative proofs in §§2–3. The sequence lower table was recalculated with integer gcd/ceiling/residue formulas, not copied from R2. The rank identities were derived by prefix coefficients and symmetric block elimination; the rank-two affine expressions by Hprod and explicit translations. No geometric matching enumeration or numerical witness is a proof premise. The earlier geometric interface is the fixed paper input, not independently certified in this round. No kernel build or independent referee audit.

The remaining three-piece problems are now:
- triangle–hexagon: connected N, W=5, one tip-free annulus or Mobius (2 or4 flats), three tip disks, with the cross restrictions of §2;
- square–hexagon: beta=1, or beta=2 only in the two specific no-cross mixed-annulus profiles of §3. In those two profiles both cap neighborhoods are nonorientable; this genuinely prevents simply applying the all-preserving Hermitian argument.

The rank-two complement formulas identify exactly which area sources remain when a separating matrix field is known; an unrestricted coefficient-field theorem for missing core generators or unknown reflection axes has not been proved. The reflected rank budget gives explicit mixed pairings and order constraints, but no universal rank lower bound excluding all surviving diagrams. The general 4j equality has bounded exceptional data and complementary ranks, yet neither the octagon nor dodecagon minimum is newly determined.

These limitations are mathematical, not an administrative next-step substitute. This manuscript contains the proved common obstructions, explicit deductions, and remaining structures. It adds only ROUND-03.md to the independent branch; no Context writeback was requested.
