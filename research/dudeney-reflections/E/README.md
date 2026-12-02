# E — independent foundation, round 1 (2026-12-03 JST)

Base: ce1a6553c7e75635cebe9fc40a7b1fe8ba72c2f2, research/dudeney-reflections. This is a mathematical proof note and an uncompiled Lean draft, not a proof of the three-piece impossibility or a kernel-checked theorem.

## 1. Source and toolchain fidelity

- Plan: https://github.com/tara-sooo/math/blob/ce1a6553c7e75635cebe9fc40a7b1fe8ba72c2f2/research/dudeney-reflections/README.md
- Upstream main head read via GitHub API on 2026-12-03: 11eaca86d6e9411c2ae76e2736bdfbec0ec63572. Intended source https://github.com/lefttosolve2/open-math-agents/blob/11eaca86d6e9411c2ae76e2736bdfbec0ec63572/statements/oeis-a110312.lean . Fetching the file and LICENSE at that SHA repeatedly returned HTTP 429; public web fallback also inaccessible. Thus HEAD pinned but target/license not independently read at that pin; no upstream source copied. Target model below uses the base plan's stated definitions, pending literal fidelity check.
- Actual math lean-toolchain: leanprover/lean4:v4.33.1; lakefile.toml requires mathlib rev v4.33.1. lake-manifest.json absent (404), so exact mathlib resolved commit not established. No lean/lake/elan in execution environment; no build or axiom check performed. FoundationDraft.lean is independent of upstream, not wired into default targets. In an existing configured checkout run: lake env lean research/dudeney-reflections/E/FoundationDraft.lean. Do not duplicate dependencies.
- Primary construction: Demaine, Kamata, Uehara, Dudeney's Dissection Is Optimal, ITCS 2026, Fig. 1 p.47:2 and Thm.1 (only no-flip), CC-BY 4.0, inspected publisher HTML and PDF figure 2026-12-03: https://doi.org/10.4230/LIPIcs.ITCS.2026.47 ; https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.47/LIPIcs.ITCS.2026.47.pdf . Our coordinate derivation is independent; no novelty/priority claim about the known dissection or literature.

## 2. Area and lower bound: minimal assumptions

Let T,S be a side-2 equilateral triangle and a square of positive side s. Suppose T is a finite union of pieces P_i, and S is a union of their isometric images, with pairwise disjoint interiors in each arrangement. For the area step it suffices that each P_i is a finite union of closed triangles (including possible degenerate triangles). The boundary of a finite union of closed sets is contained in the union of the individual boundaries: a point outside all boundaries is either interior to at least one set, or exterior to all sets with an open common neighborhood. Triangle boundaries lie in three segments, of plane Lebesgue measure zero; a degenerate triangle itself lies in a line. Hence each piece boundary is null; pairwise intersections are contained in the union of the two boundaries because interiors are disjoint and pieces closed. Finite measure additivity up to null intersections gives area(T)=sum area(P_i)=sum area(g_i(P_i))=area(S), since Euclidean isometries preserve plane Lebesgue measure (affine orthogonal transformation, determinant absolute value one). Thus s²=√3, D²=2√3, D⁴=12<16 and D<2. This argument needs no connectivity, regular closedness, convexity of pieces, simple boundaries, vertex bound, or orientation. In Lean, use the measure-preserving Euclidean isometry API or affine orthogonal change of variables; do not assume general metric isometries preserve an arbitrary measure.

General metric packing lemma: for finite index types I,J, points v_i with dist(v_i,v_l)>D for i≠l, sets P_j covering all v_i, and dist(x,y)≤D for x,y∈P_j, choose an owner f(i). f is injective: equal owners imply distance≤D. Therefore |I|≤|J|. Applied with I=Fin 3 and J=Fin k, all k<3 excluded, even k=0, for arbitrary reflections. The diameter bound follows merely from each isometric image being a subset of S. This isolates a small topology-free reusable Lean lemma (draft supplied).

If k=3, f is bijective; each piece contains exactly one triangle corner, and no corner is shared, since every piece already contains its own distinct corner. Stronger local conclusion: if v is a corner and x∈T with dist(x,v)<2-D, then every piece containing x must own v, since for another corner w, dist(x,w)≥2-dist(x,v)>D. Therefore T∩ball(v,2-D) is contained in its owner and disjoint from every other piece. No closedness or local finiteness needed for this last step once area/diameter have been established. Radius is approximately 0.13879 for side 2; equality at the radius is not claimed. This gives a uniform exclusion zone even for unbounded zigzags. For each owner also P_i⊆closedBall(v_i,D). More generally, the cover argument applies to any finite separated subset, not only vertices.

## 3. Four-piece witness: exact construction, reduced to convex fans

Set h=√3, a=√h, q=(3-√(4h-3))/4. Then
h²=3, 4q²-6q+3=h, 1/4<q<5/16, 3/2<h<7/4.
The lower q bound follows √(4h-3)<2; upper follows √(4h-3)>7/4 (h>97/64, immediate from h²=3).
Start with L0=(0,0), R0=(2,0), T0=(1,h), M0=(1,0), F0=(1+q,h(1-q)), X0=(L0+T0)/2, Y0=F0+(R0-T0)/2. Here M0 is base midpoint and F0,Y0 lie on the right side, separated by half its length. This is the cut topology of Fig.1.

Use a *common* coordinate similarity U(x,y)=(q(x-1)+h(1-q)y, -h(1-q)(x-1)+qy).
The squared length multiplier is q²+h²(1-q)²=h, so U scales length by a. In U-coordinates define
d=(3-4q)/2, e=h-d,
L=(-q,h(1-q)), R=-L, M=(0,0), T=2X-L,
F=(h,0), X=(d,h/2), Y=F-X=(e,-h/2),
P=(d,0), Q=(e,0).
These are exactly the images of L0,R0,M0,T0,F0,X0,Y0, with P,Q feet of perpendiculars from X,Y to MF. The relation F=(1-q)T+qR holds by the defining polynomial; Y=(1/2-q)T+(1/2+q)R. Both are on the right side, with F between T and Y, Y between F and R.

From 1/4<q<5/16, 7/8<d<1; since 3/2<h<7/4, 0<e<d<h. Also e>q because e-q=h-3/2+q>0. Thus P,Q are strict interior points of MF and X,Y are strict interior points of LT,FR, respectively.

Write conv for convex hull; four pieces are
A=conv(L,M,P,X),
B=conv(X,P,F,T),
C=conv(Q,Y,F),
D=conv(M,R,Y,Q).

Source partition proof: M is on LR and F on TR, so segment MF splits LRT into quadrilateral L M F T and triangle M R F. Within the convex quadrilateral, XP splits it into A and B; within triangle MRF, YQ splits it into C and D. These are chords with endpoints on different sides, strict interior to those sides; the elementary convex chord lemma follows by clipping by the two closed halfplanes of the chord line, with intersection confined to the chord. This establishes union equality and disjoint interiors, not merely area matching. Nondegeneracy of all pieces follows because each lies on a side of an interior chord with strict points on both sides.

Rearrange by four isometries in U-coordinates:
g_A(z)=z, g_B(z)=2X-z, g_C(z)=z-2Y, g_D(z)=-z.
Each has determinant +1. The common similarity is only a coordinate change: conjugating these maps by U gives isometries in the original physical plane, no piece rescaling.

Define J=(-e,0), H=(-e,h/2), O=(-e,h), N=(d,h), K=(d-e,h).
Then
A'=conv(L,M,P,X),
B'=conv(X,N,K,L),
C'=conv(O,H,K),
D'=conv(M,L,H,J).

The identities follow by substitution using e+d=h. In particular g_B(T)=L, g_D(R)=L, g_B(F)=g_C(F)=K, g_C(Y)=g_D(Y)=H, g_C(Q)=O, g_D(Q)=J. The target rectangle [-e,d]×[0,h] is a square since d+e=h. P,N,O,J are its corners, M,X,K,H lie strictly on its four respective sides. L is strictly inside: -e<-q<d and 0<h(1-q)<h. The last nontrivial relation is
L=H+(1-2q)(K-H).
Indeed K-H=X, H=X-F; substitution with F=(1-q)T+qR, T=2X-L, R=-L gives the identity (or reduce the defining polynomial). Since 0<1-2q<1, L is strictly between H and K.

Now the square is the fan from interior point L to cyclic boundary points J,M,P,X,N,K,O,H. For any convex polygon and interior point, such a fan covers the polygon with pairwise disjoint triangle interiors: each ray from the point has a unique outer endpoint on a boundary segment (possibly shared endpoint of adjacent segments), giving exactly the corresponding fan sector. Each consecutive pair of fan triangles forms one of A', B', D'; the remaining two triangles LKO and LOH form C' because L lies on HK. Explicit grouping:
A': LMP, LPX;
B': LXN, LNK;
C': LKO, LOH;
D': LHJ, LJM.
Disjointness of the interiors of the four groups follows from the fan, including seams internal to groups: an open intersection would contain a point outside the finitely many fan edges, contradicting the triangle interior disjointness. This completes the square union and disjointness proof. No generic polygon overlay, intersection search, or arbitrary cut-graph reconstruction is required.

All four source pieces are compact convex polygons with nonempty interior. They are finite unions of closed triangles by diagonal triangulation, regular closed (move any boundary point toward an interior point), with connected interior (convex) and connected complement. For the latter, choose an interior point c and a large circle enclosing the piece and any two exterior points. Extend each exterior point radially to the circle; the exterior portion of each ray stays outside by convexity; connect along the circle. Hence path connected. The witness satisfies the stated piece requirements. The physical square side is h/a=a, since U scales length by a. Composing with one common rigid motion identifies this square with an axis-aligned square. The side-2 normalization is transported to the upstream regular triangle by a similarity (apply common scaling to both targets and conjugate maps); literal upstream definitions still need checking at pinned SHA.

The accompanying exact_checks.py checks polynomial identities and signed area by rational Gröbner reduction; it is a regression test, not the proof of coverage or a trusted Lean oracle. Tested in the execution environment; the mathematical proof above uses explicit convex splits/fan, not solver output.

## 4. Remaining Lean obligations and dependency reduction

- Read exact upstream statement/license, check triangle normalization including square definition, piece-validity transport and infimum type. No imported source until license known.
- Formalize measure additivity and isometry invariance once. Then the general metric packing lemma yields k≥3 and the local ball exclusion, with no polygon topology bridge.
- Formalize convex chord split and convex fan for these finite configurations (or direct barycentric inequalities). Use convex-polygon validity lemma once; no need for a general arrangement/Boolean geometry library. Coordinate relation checks reduce to h²=3 and 4q²-6q+3=h; use exact ring/nlinarith, no numerical assumptions.
- Final a(3)=4 follows from four-piece feasibility and absence of k≤3, using Nat infimum of nonempty feasible set (must match literal upstream). Remaining unknown is the arbitrary-reflection three-piece case, plus formalization. Neither the no-flip paper theorem nor an unverified graph certificate is assumed as an axiom. Do not claim novel literature result or submit to Left to Solve.
